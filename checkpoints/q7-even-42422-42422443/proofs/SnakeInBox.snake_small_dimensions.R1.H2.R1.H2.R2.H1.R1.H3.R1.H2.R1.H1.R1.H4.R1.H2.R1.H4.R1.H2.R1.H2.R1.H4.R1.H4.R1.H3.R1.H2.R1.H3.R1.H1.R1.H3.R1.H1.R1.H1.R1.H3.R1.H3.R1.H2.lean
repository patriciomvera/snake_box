import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s25367 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117660831105070) (lf 90117) (lf 90117)) (node (lf 92487031301390908245950482) (lf 837755300114546716) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14564376776) (lf 801715503818375176) (lf 14564376776) (lf 14564376776)) (node (lf 2056439) (lf 945853783786258482) (lf 2056439) (lf 2056439))) (node (node (lf 2885787659) (lf 1135024766928781398) (lf 2885787659) (lf 2885787659)) (node (lf 66524279136281) (lf 819754093865517108) (lf 66524279136281) (lf 66524279136281)) (node (lf 1013431976714764448) (lf 76971183144972) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440943) (lf 972888583340376132) (lf 3440943) (lf 3440943))) (node (node (lf 98966046916740) (lf 98964099989520) (lf 98966046916740) (lf 98966046916740)) (node (lf 127007486189767) (lf 1008908579166224442) (lf 127007486189767) (lf 127007486189767)) (node (lf 1639378441600868452) (lf 7748542319452104507412) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3490145)) (node (node (lf 778267) (lf 900818886352863256) (lf 778267) (lf 778267)) (node (lf 131405532684431) (lf 9298167939321234718810) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880279) (lf 14496170020) (lf 16577880279) (lf 16577880279)) (lf 119852807774224))) (node (node (node (lf 1335443) (lf 98963563241524) (lf 1335443) (lf 1335443)) (node (lf 31339638579237) (lf 1134992876326518812) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003407855819) (lf 118756383096840) (lf 138003407855819) (lf 138003407855819)) (node (lf 3195139) (lf 882806687403638840) (lf 3195139) (lf 3195139))) (node (node (lf 1206980094371930116) (lf 138551552344176) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 138001260109979) (lf 927840486801653812) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892547) (lf 801722100888141844) (lf 1892547) (lf 1892547)) (node (lf 3277117) (lf 1098997069488488516) (lf 3277117) (lf 3277117))) (node (node (lf 84626873552489231146975240) (lf 981894675969933328) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 119310502125765) (lf 9298140907827865796680) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407344877774) (lf 1098997066267262996) (lf 131407344877774) (lf 131407344877774)) (lf 3506545)) (node (node (lf 6509830169) (lf 109956800512024) (lf 6509830169) (lf 6509830169)) (node (lf 12396716473473078771784) (lf 778276) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8255135803) (lf 93469628776486) (lf 8255135803) (lf 8255135803)) (lf 13086605336))) (node (node (node (lf 13221568645) (lf 927848738104918074) (lf 13221568645) (lf 13221568645)) (node (lf 64325524299813) (lf 98961684070446) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725987057693) (lf 9002956938666584981512) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293461) (lf 14497022008) (lf 3293461) (lf 3293461))) (node (node (lf 10035172900632860393480) (lf 85764994203664) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 516151) (lf 1008905280631341108) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 9002758786880050085908) (lf 16443547845) (lf 16443547845)) (node (lf 3195211) (lf 13556645962) (lf 3195211) (lf 3195211))) (node (node (lf 12550627475) (lf 138546787287056) (lf 12550627475) (lf 12550627475)) (node (lf 12175328519691862294538) (lf 8265123242996786741326) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662515) (lf 882803388063301668) (lf 16443662515) (lf 16443662515)) (lf 3375485)) (node (node (lf 127005875298439) (lf 981902372551442456) (lf 127005875298439) (lf 127005875298439)) (node (lf 8929206034056095482002) (lf 1098987168514752575) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329235005) (lf 134151559610406) (lf 68727329235005) (lf 68727329235005)) (lf 10939662360))) (node (node (node (lf 1122313) (lf 981897981551394894) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855638) (lf 1135020364117164078) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794719) (lf 76969840771084) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 118761349333052) (lf 3490079) (lf 3490079))) (node (node (lf 14161436819) (lf 5637521424) (lf 14161436819) (lf 14161436819)) (node (lf 11953940565910847266882) (lf 100063075008566) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040960235) (lf 81369229656084) (lf 16040960235) (lf 16040960235)) (node (lf 3539287) (lf 1098999263142838352) (lf 3539287) (lf 3539287))) (node (node (lf 86322065875085) (lf 927827290380009496) (lf 86322065875085) (lf 86322065875085)) (node (lf 129757137682628) (lf 123152819290196) (lf 129757137682628) (lf 129757137682628)) (node (lf 112434676543674628493180980) (lf 5369200676) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 89620666875920)) (node (node (lf 10994736881380117200906) (lf 963856087935991836) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12618104422856248672326) (lf 630578717038575624) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1139548161054703836) (lf 14496907306) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 963877533110681628)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939727918) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 133602945179827) (lf 8043681221830785957916) (lf 133602945179827) (lf 133602945179827)) (node (lf 67626072694859) (lf 9127100424) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153058960071049438) (lf 972892980178993202) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 13624254603) (lf 119859854573658) (lf 13624254603) (lf 13624254603)) (node (lf 8120639513) (lf 8264979113515059462196) (lf 8120639513) (lf 8120639513)) (node (lf 876645) (lf 8117450174931155845132) (lf 876645) (lf 876645)) (node (lf 3227955) (lf 945863679390908484) (lf 3227955) (lf 3227955))) (node (node (lf 1677910035) (lf 963870381587218448) (lf 1677910035) (lf 1677910035)) (node (lf 127008023109831) (lf 8265069196502723313736) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941733) (lf 945837291111841812) (lf 1941733) (lf 1941733)) (lf 3309923)) (node (node (lf 1319067) (lf 981883680853491736) (lf 1319067) (lf 1319067)) (node (lf 1071978770998018190) (lf 1135030259722092640) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577650871) (lf 134148203872292) (lf 16577650871) (lf 16577650871)) (lf 10939662352))) (node (node (node (lf 872488965) (lf 900827140072210486) (lf 872488965) (lf 872488965)) (node (lf 33538661834773) (lf 963856090218020892) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029675162) (lf 7748515291257270468616) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 107764488110136) (lf 3318163) (lf 3318163))) (node (node (lf 1155205) (lf 98959536357392) (lf 1155205) (lf 1155205)) (node (lf 137451504287898) (lf 1008905279020630068) (lf 137451504287898) (lf 137451504287898)) (node (lf 1990819) (lf 891794094777729044) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 134153572876356) (lf 3547567) (lf 3547567))) (node (node (lf 10330428900450345598984) (lf 1135017065582231568) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 118760746303684) (lf 109959216758856) (lf 118760746303684) (lf 118760746303684)) (node (lf 1657395039200723052) (lf 882796790993436708) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3309941)) (node (node (lf 1843361) (lf 109959216431128) (lf 1843361) (lf 1843361)) (node (lf 63228026200147) (lf 11946156082) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980598971) (lf 882796790993616934) (lf 16980598971) (lf 16980598971)) (lf 100066497314840))) (node (node (node (lf 882786900221427845) (lf 1008908582051905594) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 93091568025198314593222676) (lf 100063611633710) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101305051) (lf 9003001974662858768392) (lf 15101305051) (lf 15101305051)) (node (lf 3424537) (lf 891820483057057852) (lf 3424537) (lf 3424537))) (node (node (lf 1204243) (lf 900805692213133328) (lf 1204243) (lf 1204243)) (node (lf 2105505) (lf 1135006070466347060) (lf 2105505) (lf 2105505)) (node (lf 16040911047) (lf 801722102901522452) (lf 16040911047) (lf 16040911047)) (node (lf 3490127) (lf 9002956974950468698186) (lf 3490127) (lf 3490127))) (node (node (lf 14698373275) (lf 119854284357648) (lf 14698373275) (lf 14698373275)) (node (lf 13893197963) (lf 1008919574282502222) (lf 13893197963) (lf 13893197963)) (node (lf 16846315699) (lf 11945787428) (lf 16846315699) (lf 16846315699)) (lf 3506557)) (node (node (lf 1035927981061849222) (lf 1008926169741606936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 64327135158341) (lf 778320) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792889672121417788) (lf 972878685990748202) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 138549404860440))) (node (node (node (lf 1677795333) (lf 117660831105108) (lf 1677795333) (lf 1677795333)) (node (lf 135802102669491) (lf 8053751854) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843423) (lf 76971182948364) (lf 1843423) (lf 1843423)) (node (lf 3260709) (lf 1769532) (lf 3260709) (lf 3260709))) (node (node (lf 46731190542357) (lf 7516569616) (lf 46731190542357) (lf 46731190542357)) (node (lf 11953940565910645915652) (lf 8265123229802647207990) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943819) (lf 7305793440084505690132) (lf 16040943819) (lf 16040943819)) (node (lf 3473755) (lf 1098997070428012626) (lf 3473755) (lf 3473755))) (node (node (lf 121506840682637) (lf 85769960259608) (lf 121506840682637) (lf 121506840682637)) (node (lf 1062970471896088716) (lf 138546787516500) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1135041812513980596) (lf 134148203708452) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 98959536447504)) (node (node (lf 1400973) (lf 7600869292068403839004) (lf 1400973) (lf 1400973)) (node (lf 119311441748119) (lf 76974940848136) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056879) (lf 9002839868166017318962) (lf 1056879) (lf 1056879)) (lf 1008913529384468508)))) (node (node (node (node (lf 1335429) (lf 900827139937992756) (lf 1335429) (lf 1335429)) (node (lf 133603213598867) (lf 8265069172313467502620) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357961242) (lf 7231889363602151653384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034801) (lf 120958225186866) (lf 8658034801) (lf 8658034801))) (node (node (lf 13624369291) (lf 123158389456992) (lf 13624369291) (lf 13624369291)) (node (lf 33539064487979) (lf 8265042163909842763828) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 972888579582279692) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359031) (lf 972892981386952772) (lf 3359031) (lf 3359031))) (node (node (lf 5838659603) (lf 100063611633680) (lf 5838659603) (lf 5838659603)) (node (lf 8486466154191170060422) (lf 981894675970031688) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211047) (lf 1062930883168305172) (lf 7584211047) (lf 7584211047)) (lf 3260781)) (node (node (lf 1269903) (lf 1135006070465789976) (lf 1269903) (lf 1269903)) (node (lf 44535523123217) (lf 891787499385962504) (lf 44535523123217) (lf 44535523123217)) (node (lf 13872528070710259515448) (lf 1098993765584617508) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 13087211536))) (node (node (node (lf 1409392645) (lf 981891933365026870) (lf 1409392645) (lf 1409392645)) (node (lf 64324987412501) (lf 9298140883638609985564) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555817045) (lf 108860778528776) (lf 53332555817045) (lf 53332555817045)) (node (lf 3293453) (lf 118759604486200) (lf 3293453) (lf 3293453))) (node (node (lf 3154255887) (lf 113254932348944) (lf 3154255887) (lf 3154255887)) (node (lf 68723570860085) (lf 8265105214304626065460) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852630117) (lf 118757188206612) (lf 7852630117) (lf 7852630117)) (node (lf 3260741) (lf 945864778902536262) (lf 3260741) (lf 3260741))) (node (node (lf 3959660571) (lf 113257214492688) (lf 3959660571) (lf 3959660571)) (node (lf 118760746303624) (lf 981897974504915022) (lf 118760746303624) (lf 118760746303624)) (node (lf 1657395039200706640) (lf 1098969576328445988) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 3408249)) (node (node (lf 417827) (lf 113257214492696) (lf 417827) (lf 417827)) (node (lf 102158438020456222074355730) (lf 134148203733052) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846250171) (lf 107763280150566) (lf 16846250171) (lf 16846250171)) (lf 13086916632))) (node (node (node (lf 10134560903) (lf 107214866939962) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025301) (lf 1008916274136809518) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832853149) (lf 666609714691473420) (lf 14832853149) (lf 14832853149)) (node (lf 3375389) (lf 13153894460) (lf 3375389) (lf 3375389))) (node (node (lf 10134659219) (lf 1008892084880637968) (lf 10134659219) (lf 10134659219)) (node (lf 581699) (lf 8265042165009354391606) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 828743699323617300) (lf 15503777959) (lf 15503777959)) (node (lf 3293523) (lf 118761349333072) (lf 3293523) (lf 3293523))) (node (node (lf 33537050976269) (lf 123153356161040) (lf 33537050976269) (lf 33537050976269)) (node (lf 15906463941) (lf 981902372551442516) (lf 15906463941) (lf 15906463941)) (node (lf 68727597867123) (lf 101160438923300) (lf 68727597867123) (lf 68727597867123)) (lf 3408255)) (node (node (lf 3825524745) (lf 123153356161048) (lf 3825524745) (lf 3825524745)) (node (lf 51132995510293) (lf 1098993765584617535) (lf 51132995510293) (lf 51132995510293)) (node (lf 139105067180253) (lf 882798990822244394) (lf 139105067180253) (lf 139105067180253)) (lf 878300893853155356))) (node (node (node (lf 4899151881) (lf 123158389325908) (lf 4899151881) (lf 4899151881)) (node (lf 1107986675685277846) (lf 1135024762163740718) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1843297) (lf 91268860657676) (lf 1843297) (lf 1843297)) (node (lf 3424553) (lf 15838576700) (lf 3424553) (lf 3424553))) (node (node (lf 83418980840616371656237074) (lf 837768490630152208) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1026930679425286276) (lf 1135007169977909302) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15772246187) (lf 972885281584218132) (lf 15772246187) (lf 15772246187)) (node (lf 3244381) (lf 14765719644) (lf 3244381) (lf 3244381))) (node (node (lf 990879889489084556) (lf 113254932529176) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 61028331806795) (lf 9298140915524447191126) (lf 61028331806795) (lf 61028331806795)) (node (lf 138554908639412) (lf 13153894436) (lf 138554908639412) (lf 138554908639412)) (lf 100060054863888)) (node (node (lf 15839084684) (lf 8264952078723155656732) (lf 15839084684) (lf 15839084684)) (node (lf 8191327264458147414166) (lf 7231790284410349322248) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007711) (lf 1098976173398392882) (lf 1007711) (lf 1007711)) (lf 107212853674012)))) (node (node (node (node (lf 1335431) (lf 1008905283517022260) (lf 1335431) (lf 1335431)) (node (lf 8929061900174174208146) (lf 981870486714220572) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510733439131) (lf 97865662087176) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105597) (lf 118759604322360) (lf 2105597) (lf 2105597))) (node (node (lf 15944059559947) (lf 1135030264486920288) (lf 15944059559947) (lf 15944059559947)) (node (lf 94905178124558541550665754) (lf 927840484922605620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 990910674673303564) (lf 1876163) (lf 1876163)) (node (lf 3522871) (lf 9002956971651933814852) (lf 3522871) (lf 3522871))) (node (node (lf 12282159239) (lf 981886979388424208) (lf 12282159239) (lf 12282159239)) (node (lf 40136939708425) (lf 1135017065582329928) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927727) (lf 115458653700116) (lf 7449927727) (lf 7449927727)) (lf 3375473)) (node (node (lf 2214830105) (lf 100063074762776) (lf 2214830105) (lf 2214830105)) (node (lf 62128917192777) (lf 9396019212) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056315) (lf 14764703780) (lf 2056315) (lf 2056315)) (lf 107212852920344))) (node (node (node (lf 4630683653) (lf 107214598438966) (lf 4630683653) (lf 4630683653)) (node (lf 31339638464533) (lf 85769960947740) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398294557) (lf 9127460872) (lf 51133398294557) (lf 51133398294557)) (node (lf 3457297) (lf 972892980581646392) (lf 3457297) (lf 3457297))) (node (node (lf 13892706443) (lf 123151744958480) (lf 13892706443) (lf 13892706443)) (node (lf 1423205656064114740) (lf 8265123228703135580212) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 7852564517) (lf 7231871355800711905300) (lf 7852564517) (lf 7852564517)) (node (lf 3211591) (lf 14497136710) (lf 3211591) (lf 3211591))) (node (node (lf 10537361555) (lf 119852807913488) (lf 10537361555) (lf 10537361555)) (node (lf 50033081278475) (lf 8043744299713359953998) (lf 50033081278475) (lf 50033081278475)) (node (lf 7718199347) (lf 990885382684229668) (lf 7718199347) (lf 7718199347)) (lf 3506553)) (node (node (lf 6778429477) (lf 123151745450008) (lf 6778429477) (lf 6778429477)) (node (lf 1089990970954113218) (lf 13154115652) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727732084845) (lf 9002956955159259398182) (lf 68727732084845) (lf 68727732084845)) (lf 119859854393368))) (node (node (node (lf 13355835527) (lf 981894683016511560) (lf 13355835527) (lf 13355835527)) (node (lf 134152566751380) (lf 113255335444526) (lf 134152566751380) (lf 134152566751380)) (node (lf 139103322218653) (lf 9002677717688710758412) (lf 139103322218653) (lf 139103322218653)) (node (lf 3522845) (lf 14496170044) (lf 3522845) (lf 3522845))) (node (node (lf 12013723795) (lf 98959536537616) (lf 12013723795) (lf 12013723795)) (node (lf 1630403) (lf 8265069186607118663734) (lf 1630403) (lf 1630403)) (node (lf 8255283307) (lf 972878684514353172) (lf 8255283307) (lf 8255283307)) (node (lf 3359063) (lf 1769552) (lf 3359063) (lf 3359063))) (node (node (lf 85835946946058649289785356) (lf 138546787581968) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15906611397) (lf 1008926169741606996) (lf 15906611397) (lf 15906611397)) (node (lf 66528306045013) (lf 1098979471933243428) (lf 66528306045013) (lf 66528306045013)) (lf 3539327)) (node (node (lf 162731479318536) (lf 810733698323693596) (lf 162731479318536) (lf 162731479318536)) (node (lf 12544200348022960848916) (lf 14764728412) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664527069) (lf 118758664962090) (lf 139104664527069) (lf 139104664527069)) (lf 927848736091652124))) (node (node (node (lf 109960357789828) (lf 981902379597906006) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339772813337) (lf 123153356161070) (lf 31339772813337) (lf 31339772813337)) (node (lf 106390194929471084095471648) (lf 828739301277106188) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3244331) (lf 108864805060676) (lf 3244331) (lf 3244331))) (node (node (lf 99516339626117) (lf 963869282075574288) (lf 99516339626117) (lf 99516339626117)) (node (lf 98531217785703672605851654) (lf 1008908577555513402) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930661) (lf 7748524305053594992660) (lf 68727060930661) (lf 68727060930661)) (node (lf 3375457) (lf 1099008065946943596) (lf 3375457) (lf 3375457))) (node (node (lf 270359) (lf 123151745138712) (lf 270359) (lf 270359)) (node (lf 100949364644900102929432590) (lf 117655798153302) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147479) (lf 111056043720740) (lf 8121147479) (lf 8121147479)) (lf 113262784528400)) (node (node (lf 11142328850567594819598) (lf 819740899725983772) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123709622509769) (lf 8117233999950018412552) (lf 123709622509769) (lf 123709622509769)) (node (lf 2105595) (lf 972885283597484082) (lf 2105595) (lf 2105595)) (lf 102265520603182))))) (node (node (node (node (node (lf 155653) (lf 119859854393390) (lf 155653) (lf 155653)) (node (lf 92487031319405306755432466) (lf 837755300651417628) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15034163400) (lf 882780298319003656) (lf 15034163400) (lf 15034163400)) (node (lf 2056431) (lf 118759201833010) (lf 2056431) (lf 2056431))) (node (node (lf 5033271307) (lf 1008926174237950042) (lf 5033271307) (lf 5033271307)) (node (lf 3825639449) (lf 8264961099116549947444) (lf 3825639449) (lf 3825639449)) (node (lf 9445746397716005191840) (lf 9395732492) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3457327) (lf 8117477227315245695044) (lf 3457327) (lf 3457327))) (node (node (lf 810733704834072708) (lf 1135006070465789968) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 113812943986823) (lf 9298167921729048674362) (lf 113812943986823) (lf 113812943986823)) (node (lf 16980484331) (lf 972888580119150612) (lf 16980484331) (lf 16980484331)) (lf 3514795)) (node (node (lf 188431) (lf 927840484519739416) (lf 188431) (lf 188431)) (node (lf 1071978770998051014) (lf 119854821408858) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880247) (lf 120952453726244) (lf 16577880247) (lf 16577880247)) (lf 119859854393360))) (node (node (node (lf 1597587) (lf 1135006073083625524) (lf 1597587) (lf 1597587)) (node (lf 31339638579221) (lf 8043744272225569259548) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003407855771) (lf 990866690986704904) (lf 138003407855771) (lf 138003407855771)) (node (lf 3219847) (lf 7748515317645549535288) (lf 3219847) (lf 3219847))) (node (node (lf 10537246859) (lf 138551552344184) (lf 10537246859) (lf 10537246859)) (node (lf 138001260044443) (lf 9298086853637220974644) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990891) (lf 828743699055018004) (lf 1990891) (lf 1990891)) (node (lf 3309885) (lf 120959433146436) (lf 3309885) (lf 3309885))) (node (node (lf 10330320810210796666888) (lf 1008916274136809488) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 110514274869385) (lf 1008916275210747976) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856946257) (lf 9003001981259928535060) (lf 62129856946257) (lf 62129856946257)) (lf 3539313)) (node (node (lf 6509830161) (lf 981894675969933336) (lf 6509830161) (lf 6509830161)) (node (lf 12396644407632502259728) (lf 801731999512805414) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16980599027) (lf 7231925408891845099558) (lf 16980599027) (lf 16980599027)) (lf 98959536447512))) (node (node (node (lf 10000375941) (lf 107214866645050) (lf 10000375941) (lf 10000375941)) (node (lf 64325524299797) (lf 1008905279020367918) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718556701) (lf 14496628744) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326229) (lf 1098997068683182136) (lf 3326229) (lf 3326229))) (node (node (lf 10035389081661512728588) (lf 810733698323546128) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 516143) (lf 9298167918430513791028) (lf 516143) (lf 516143)) (node (lf 134156258156740) (lf 93468420816916) (lf 134156258156740) (lf 134156258156740)) (node (lf 3244363) (lf 1098989367538090058) (lf 3244363) (lf 3244363))) (node (node (lf 14698111123) (lf 981902372551442448) (lf 14698111123) (lf 14698111123)) (node (lf 99740291233317385788735498) (lf 981897976518230094) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880275) (lf 97861903990820) (lf 16577880275) (lf 16577880275)) (lf 3391869)) (node (node (lf 100066766635142) (lf 1008923970718318616) (lf 100066766635142) (lf 100066766635142)) (node (lf 51132995625029) (lf 13556768842) (lf 51132995625029) (lf 51132995625029)) (node (lf 68726792364093) (lf 7231925411090868355114) (lf 68726792364093) (lf 68726792364093)) (lf 7516741656))) (node (node (node (lf 13745036271623) (lf 1008919579315667022) (lf 13745036271623) (lf 13745036271623)) (node (lf 93696104730989123407757334) (lf 117653516222510) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778331) (lf 882782497342259212) (lf 778331) (lf 778331)) (node (lf 3522847) (lf 14093533244) (lf 3522847) (lf 3522847))) (node (node (lf 7748434236364146507923) (lf 117653515911184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11953868501719538221060) (lf 1135007169977679926) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16846266603) (lf 118757188403220) (lf 16846266603) (lf 16846266603)) (node (lf 3359067) (lf 15838576720) (lf 3359067) (lf 3359067))) (node (node (lf 121506572230805) (lf 85767544340504) (lf 121506572230805) (lf 121506572230805)) (node (lf 120959836651660) (lf 123153356161108) (lf 120959836651660) (lf 120959836651660)) (node (lf 139104664576181) (lf 14496006180) (lf 139104664576181) (lf 139104664576181)) (lf 107212852920336)) (node (node (lf 12550758539) (lf 1008892084880785436) (lf 12550758539) (lf 12550758539)) (node (lf 12618104422856248672278) (lf 630578718649188360) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153060609204256988) (lf 1098997067743658026) (lf 1153060609204256988) (lf 1153060609204256988)) (lf 981874339434151964)))) (node (node (node (node (lf 1106053) (lf 13087211566) (lf 1106053) (lf 1106053)) (node (lf 133603213615283) (lf 8265042150715703230492) (lf 133603213615283) (lf 133603213615283)) (node (lf 50033349713947) (lf 1098953083654012936) (lf 50033349713947) (lf 50033349713947)) (node (lf 8658067577) (lf 115460666966066) (lf 8658067577) (lf 8658067577))) (node (node (lf 11476787339) (lf 119859854639194) (lf 11476787339) (lf 11476787339)) (node (lf 12416639157) (lf 837768494254080052) (lf 12416639157) (lf 12416639157)) (node (lf 942181) (lf 107761535320076) (lf 942181) (lf 942181)) (node (lf 3277107) (lf 118760409792580) (lf 3277107) (lf 3277107))) (node (node (lf 1677910023) (lf 981884780365135888) (lf 1677910023) (lf 1677910023)) (node (lf 118211393151111) (lf 927851481917931592) (lf 118211393151111) (lf 118211393151111)) (node (lf 2072813) (lf 118757188567060) (lf 2072813) (lf 2072813)) (lf 3342691)) (node (node (lf 1319063) (lf 1008905279020367896) (lf 1319063) (lf 1319063)) (node (lf 8781650092016033906830) (lf 1135030259722158176) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1112522164304265398) (lf 118761349333028) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 7516741648))) (node (node (node (lf 1409359877) (lf 927848737836482614) (lf 1409359877) (lf 1409359877)) (node (lf 64325524299827) (lf 8265123215508996046876) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029609626) (lf 107761266884616) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178765) (lf 9002893914660080746552) (lf 3178765) (lf 3178765))) (node (node (lf 1286285) (lf 100059182202896) (lf 1286285) (lf 1286285)) (node (lf 137451504222362) (lf 98963563380788) (lf 137451504222362) (lf 137451504222362)) (node (lf 1597603) (lf 909808493555646484) (lf 1597603) (lf 1597603)) (node (lf 3178821) (lf 9003074065242245660740) (lf 3178821) (lf 3178821))) (node (node (lf 10330428900450345582600) (lf 113255335444496) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 972888033719779464) (lf 1135017065582559304) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1657386792662171728) (lf 91264834125860) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3342709)) (node (node (lf 303139) (lf 1135017065582231576) (lf 303139) (lf 303139)) (node (lf 50033618214931) (lf 107758515421244) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315739) (lf 11140562982) (lf 16846315739) (lf 16846315739)) (lf 107214597963800))) (node (node (node (lf 4764803079) (lf 1008913531397734458) (lf 4764803079) (lf 4764803079)) (node (lf 101716973740181) (lf 1135007169977434158) (lf 101716973740181) (lf 101716973740181)) (node (lf 139103322218715) (lf 129751499767816) (lf 139103322218715) (lf 139103322218715)) (node (lf 3473689) (lf 909834881834975292) (lf 3473689) (lf 3473689))) (node (node (lf 3422724115) (lf 927827290380009488) (lf 3422724115) (lf 3422724115)) (node (lf 17181376672) (lf 837769591886659638) (lf 17181376672) (lf 17181376672)) (node (lf 16040911015) (lf 972875385979420692) (lf 16040911015) (lf 16040911015)) (node (lf 3211601) (lf 14497169482) (lf 3211601) (lf 3211601))) (node (node (lf 8043618171440365453450) (lf 119854821228560) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15772377291) (lf 9298167932724164952142) (lf 15772377291) (lf 15772377291)) (node (lf 16309182643) (lf 1098976173398310948) (lf 16309182643) (lf 16309182643)) (lf 3539325)) (node (node (lf 1035927981061849222) (lf 119854284357656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734814781461) (lf 118761349439570) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852675792886373586534460) (lf 101166478721066) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 138551552344088))) (node (node (node (lf 1677860873) (lf 119857706909780) (lf 1677860873) (lf 1677860873)) (node (lf 101717107859607) (lf 138546787287086) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827035) (lf 118756651335692) (lf 1827035) (lf 1827035)) (node (lf 3309861) (lf 134154915053628) (lf 3309861) (lf 3309861))) (node (node (lf 46732801155093) (lf 8053440528) (lf 46732801155093) (lf 46732801155093)) (node (lf 15369576645) (lf 1008906379606097974) (lf 15369576645) (lf 15369576645)) (node (lf 16040943787) (lf 7453367392674450538516) (lf 16040943787) (lf 16040943787)) (node (lf 3490139) (lf 9003002015344788996178) (lf 3490139) (lf 3490139))) (node (node (lf 121506572181645) (lf 98959536537624) (lf 121506572181645) (lf 121506572181645)) (node (lf 129757137633420) (lf 138546787582036) (lf 129757137633420) (lf 129757137633420)) (node (lf 138554908754100) (lf 945863679390810148) (lf 138554908754100) (lf 138554908754100)) (lf 98966985670672)) (node (node (lf 1941675) (lf 810733700471226396) (lf 1941675) (lf 1941675)) (node (lf 135804250415303) (lf 666607514057605128) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056863) (lf 97861904072754) (lf 1056863) (lf 1056863)) (lf 89620667564060)))) (node (node (node (node (lf 1597573) (lf 107214463991860) (lf 1597573) (lf 1597573)) (node (lf 6863008549520194945170) (lf 927827292662120476) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357895706) (lf 93467615510536) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034785) (lf 9003001997752602951730) (lf 8658034785) (lf 8658034785))) (node (node (lf 13624500363) (lf 123156242038880) (lf 13624500363) (lf 13624500363)) (node (lf 67624059232307) (lf 900818889037381684) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892581) (lf 990868890010124300) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 8117513256112264724548) (lf 3424567) (lf 3424567))) (node (node (lf 5838921751) (lf 1135007169977434128) (lf 5838921751) (lf 5838921751)) (node (lf 8486466157489704943750) (lf 1008916274136907848) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 1098959680724140052) (lf 7584211023) (lf 7584211023)) (lf 3309933)) (node (node (lf 1826971) (lf 900819985864507416) (lf 1826971) (lf 1826971)) (node (lf 62128917192783) (lf 945830694914506760) (lf 62128917192783) (lf 62128917192783)) (node (lf 1693419988264583224) (lf 120960775323684) (lf 1693419988264583224) (lf 1693419988264583224)) (lf 138549404860432))) (node (node (node (lf 2483134469) (lf 1008906383028650038) (lf 2483134469) (lf 2483134469)) (node (lf 33538930286629) (lf 1008892085954936860) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725987057755) (lf 972888579313844232) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326221) (lf 990893079265935416) (lf 3326221) (lf 3326221))) (node (node (lf 5301739535) (lf 5637341200) (lf 5301739535) (lf 5301739535)) (node (lf 68723570860061) (lf 963869283820683316) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 990873288056274964) (lf 7315693637) (lf 7315693637)) (node (lf 3293509) (lf 13288210502) (lf 3293509) (lf 3293509))) (node (node (lf 6107144219) (lf 113257751363600) (lf 6107144219) (lf 6107144219)) (node (lf 118760746287240) (lf 1008919572671791182) (lf 118760746287240) (lf 118760746287240)) (node (lf 1990771) (lf 93462515236900) (lf 1990771) (lf 1990771)) (lf 3424633)) (node (node (lf 1368227) (lf 1135020364117164056) (lf 1368227) (lf 1368227)) (node (lf 133605361377491) (lf 134148203995196) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846119099) (lf 9002893904764476096550) (lf 16846119099) (lf 16846119099)) (lf 117658683621400))) (node (node (node (lf 11208302727) (lf 1135014320964337722) (lf 11208302727) (lf 11208302727)) (node (lf 101167217918100) (lf 109958679560238) (lf 101167217918100) (lf 101167217918100)) (node (lf 139103053766813) (lf 7231790286609372577804) (lf 139103053766813) (lf 139103053766813)) (node (lf 3391773) (lf 1098986069003108412) (lf 3391773) (lf 3391773))) (node (node (lf 10403094675) (lf 85769423388688) (lf 10403094675) (lf 10403094675)) (node (lf 614467) (lf 900819988549009462) (lf 614467) (lf 614467)) (node (lf 1108016365720617126) (lf 7231952420594004721684) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391829) (lf 990907372917112912) (lf 3391829) (lf 3391829))) (node (node (lf 51129237020685) (lf 1135030259721961488) (lf 51129237020685) (lf 51129237020685)) (node (lf 13624713357) (lf 1008923970718318676) (lf 13624713357) (lf 13624713357)) (node (lf 66528306159701) (lf 118759604289572) (lf 66528306159701) (lf 66528306159701)) (lf 3441023)) (node (node (lf 3825508361) (lf 1135030259721961496) (lf 3825508361) (lf 3825508361)) (node (lf 64327672045589) (lf 1769567) (lf 64327672045589) (lf 64327672045589)) (node (lf 141304224719085) (lf 972885283060613162) (lf 141304224719085) (lf 141304224719085)) (lf 819744752848519196))) (node (node (node (lf 9195012228) (lf 13087146068) (lf 9195012228) (lf 9195012228)) (node (lf 1107986675685179542) (lf 1008926169741606958) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12987084341976450695248) (lf 972870987395973132) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3457321) (lf 16375513148) (lf 3457321) (lf 3457321))) (node (node (lf 83418980840616371454885892) (lf 900818886352863248) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1630279) (lf 8265042167208377647162) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 8117450179329202356244) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293533) (lf 1098999269853921372) (lf 3293533) (lf 3293533))) (node (node (lf 990878240020267148) (lf 5637521432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 61028331806791) (lf 1008923971792142422) (lf 61028331806791) (lf 61028331806791)) (node (lf 2023543) (lf 1062957271447273508) (lf 2023543) (lf 2023543)) (lf 107214597963792)) (node (node (lf 11142112669538808283150) (lf 810733702350274588) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9076798002144061571222) (lf 666607517010395144) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974959) (lf 7453367409167124955186) (lf 974959) (lf 974959)) (lf 1135014318951071772)))) (node (node (node (node (lf 1597575) (lf 1008913530995081268) (lf 1597575) (lf 1597575)) (node (lf 8929061901273685835922) (lf 1008892084881096732) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139083) (lf 9002812823478508863496) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105569) (lf 990893079265771576) (lf 2105569) (lf 2105569))) (node (node (lf 1206973497100812292) (lf 10939727984) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 94905178124558541550600218) (lf 7896134304032744914996) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 14496661516) (lf 1876131) (lf 1876131)) (node (lf 3359035) (lf 990910678431400004) (lf 3359035) (lf 3359035))) (node (node (lf 14429642887) (lf 1008908577555300368) (lf 14429642887) (lf 14429642887)) (node (lf 44535120453641) (lf 8265123239698251857992) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449731119) (lf 9002956945263654748180) (lf 7449731119) (lf 7449731119)) (lf 3441009)) (node (node (lf 2214830097) (lf 1135007169977434136) (lf 2214830097) (lf 2214830097)) (node (lf 53331750363153) (lf 945837291984273428) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389615707) (lf 15838576676) (lf 8389615707) (lf 8389615707)) (lf 3087294488))) (node (node (node (lf 4630814725) (lf 107214598504502) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864357) (lf 1134992876326748188) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718605853) (lf 1098953083654373384) (lf 68725718605853) (lf 68725718605853)) (node (lf 3490065) (lf 8117513249515194957880) (lf 3490065) (lf 3490065))) (node (node (lf 13892706439) (lf 7516389392) (lf 13892706439) (lf 13892706439)) (node (lf 11658900734477227950108) (lf 981883682867068980) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 6778560549) (lf 7748380189865518874644) (lf 6778560549) (lf 6778560549)) (node (lf 3293511) (lf 134153707094086) (lf 3293511) (lf 3293511))) (node (node (lf 10537361547) (lf 123151745450000) (lf 10537361547) (lf 10537361547)) (node (lf 12175328519692063694914) (lf 8265105228598277226574) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577896691) (lf 11408850980) (lf 16577896691) (lf 16577896691)) (lf 3539321)) (node (node (lf 10773348927598900822020) (lf 7516880920) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 981902380672499858) (lf 1062957271447494724) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727732084797) (lf 14496874534) (lf 68727732084797) (lf 68727732084797)) (lf 123156241842200))) (node (node (node (lf 11208417415) (lf 1008916278633300040) (lf 11208417415) (lf 11208417415)) (node (lf 134152768102548) (lf 1008919572671741998) (lf 134152768102548) (lf 134152768102548)) (node (lf 16980353181) (lf 747674506507878412) (lf 16980353181) (lf 16980353181)) (node (lf 3359007) (lf 120952453726268) (lf 3359007) (lf 3359007))) (node (node (lf 14161207443) (lf 100059182383120) (lf 14161207443) (lf 14161207443)) (node (lf 1663171) (lf 963870381587464246) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 8117396136133673811988) (lf 7315742795) (lf 7315742795)) (node (lf 3408215) (lf 129756868477008) (lf 3408215) (lf 3408215))) (node (node (lf 85837127537679366701088780) (lf 85764994203672) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14832672909) (lf 119854284357716) (lf 14832672909) (lf 14832672909)) (node (lf 66528305913909) (lf 107756703416356) (lf 66528305913909) (lf 66528305913909)) (lf 109964249595939)) (node (node (lf 1400875) (lf 819740897712652316) (lf 1400875) (lf 1400875)) (node (lf 12544308438262509879316) (lf 15838576735) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153060609606975724) (lf 11409162282) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 89620667334684))) (node (node (node (lf 13422895238) (lf 1008923975214694486) (lf 13422895238) (lf 13422895238)) (node (lf 66524279136309) (lf 8053981230) (lf 66524279136309) (lf 66524279136309)) (node (lf 12987084341976450596896) (lf 972878683977482252) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3260715) (lf 9002902928456405270596) (lf 3260715) (lf 3260715))) (node (node (lf 810733704834072708) (lf 981883680853491728) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 98531217821732469624815622) (lf 102262098264122) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1639371844329750628) (lf 8707754996888236507156) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3408225) (lf 134155183489116) (lf 3408225) (lf 3408225))) (node (node (lf 778273) (lf 7516569624) (lf 778273) (lf 778273)) (node (lf 131405532717255) (lf 1135024762163953750) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147447) (lf 118760812396580) (lf 8121147447) (lf 8121147447)) (lf 13086916624)) (node (node (lf 1466419) (lf 819740901605031964) (lf 1466419) (lf 1466419)) (node (lf 123159866687688) (lf 81372987424776) (lf 123159866687688) (lf 123159866687688)) (node (lf 2105591) (lf 107764085456946) (lf 2105591) (lf 2105591)) (lf 113262784528430))))) (node (node (node (node (node (lf 90119) (lf 123158389325870) (lf 90119) (lf 90119)) (node (lf 102816619602099) (lf 7600959364060951412764) (lf 102816619602099) (lf 102816619602099)) (node (lf 1794139) (lf 945830694041714696) (lf 1794139) (lf 1794139)) (node (lf 2023663) (lf 11946033202) (lf 2023663) (lf 2023663))) (node (node (lf 5033517067) (lf 1008926176385433690) (lf 5033517067) (lf 5033517067)) (node (lf 8120639541) (lf 819754095744565300) (lf 8120639541) (lf 8120639541)) (node (lf 1153045214564941984) (lf 1098955282677465100) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506479) (lf 111063828348996) (lf 3506479) (lf 3506479))) (node (node (lf 98966516703364) (lf 900819985864507408) (lf 98966516703364) (lf 98966516703364)) (node (lf 127008023060679) (lf 102262635364410) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941739) (lf 111060607123476) (lf 1941739) (lf 1941739)) (lf 3539297)) (node (node (lf 778263) (lf 98961684070424) (lf 778263) (lf 778263)) (node (lf 999912930287337614) (lf 1135026961187209306) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577781975) (lf 655396) (lf 16577781975) (lf 16577781975)) (lf 123156241842192))) (node (node (node (lf 7158066364012550996100) (lf 1135014320561684532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64325255864371) (lf 8265105201110486532124) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956933029675210) (lf 9127297032) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3285391) (lf 972885284000137272) (lf 3285391) (lf 3285391))) (node (node (lf 10537246853) (lf 85763786211344) (lf 10537246853) (lf 10537246853)) (node (lf 102816283967642) (lf 963869282075836468) (lf 102816283967642) (lf 102816283967642)) (node (lf 1925315) (lf 81367887282196) (lf 1925315) (lf 1925315)) (node (lf 3326269) (lf 9003002007648207601732) (lf 3326269) (lf 3326269))) (node (node (lf 10330428900450345598996) (lf 109958679560208) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 119310502125705) (lf 1008916275747618888) (lf 119310502125705) (lf 119310502125705)) (node (lf 70926084186193) (lf 134150351650836) (lf 70926084186193) (lf 70926084186193)) (lf 3178869)) (node (node (lf 1319069) (lf 1008916274136809496) (lf 1319069) (lf 1319069)) (node (lf 1728595) (lf 11140849702) (lf 1728595) (lf 1728595)) (node (lf 16980599019) (lf 97867675353126) (lf 16980599019) (lf 16980599019)) (lf 98966985670680))) (node (node (node (lf 13221601413) (lf 963877535123947578) (lf 13221601413) (lf 13221601413)) (node (lf 64324987297813) (lf 98964099989550) (lf 64324987297813) (lf 64324987297813)) (node (lf 12839492374438441861204) (lf 1098997065461956616) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3375385) (lf 120958627840056) (lf 3375385) (lf 3375385))) (node (node (lf 10035389081661512728584) (lf 819740897712504848) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1515681) (lf 98964100481076) (lf 1515681) (lf 1515681)) (node (lf 7449927719) (lf 9002776801278559600660) (lf 7449927719) (lf 7449927719)) (node (lf 3293515) (lf 972892981789605962) (lf 3293515) (lf 3293515))) (node (node (lf 12550627467) (lf 117655261069328) (lf 12550627467) (lf 12550627467)) (node (lf 14698537163) (lf 9298140911126400680014) (lf 14698537163) (lf 14698537163)) (node (lf 16577880243) (lf 118759201587236) (lf 16577880243) (lf 16577880243)) (lf 3416479)) (node (node (lf 126456052375714) (lf 117655261069336) (lf 126456052375714) (lf 126456052375714)) (node (lf 64327672045651) (lf 1098989367538040895) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852675792889672658419804) (lf 7748434245155675324458) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 10939727896))) (node (node (node (lf 1140924423) (lf 113262784806990) (lf 1140924423) (lf 1140924423)) (node (lf 101717107957927) (lf 123151745450030) (lf 101717107957927) (lf 101717107957927)) (node (lf 778327) (lf 891789696731217932) (lf 778327) (lf 778327)) (node (lf 3178789) (lf 1098993765584617532) (lf 3178789) (lf 3178789))) (node (node (lf 1220629) (lf 119852807602192) (lf 1220629) (lf 1220629)) (node (lf 11953940559313576148996) (lf 8043744286519220420662) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726091) (lf 9932603412) (lf 15906726091) (lf 15906726091)) (node (lf 3391835) (lf 16375513168) (lf 3391835) (lf 3391835))) (node (node (lf 121506572230797) (lf 1008892084880637976) (lf 121506572230797) (lf 121506572230797)) (node (lf 129755929673868) (lf 1135030259721961556) (lf 129755929673868) (lf 129755929673868)) (node (lf 139104664461493) (lf 120952453562404) (lf 139104664461493) (lf 139104664461493)) (lf 10939121680)) (node (node (lf 15772115115) (lf 85769960407068) (lf 15772115115) (lf 15772115115)) (node (lf 12618104422856248573974) (lf 7231754255613330292744) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1056891) (lf 9003001993354556440618) (lf 1056891) (lf 1056891)) (lf 981891931620196380)))) (node (node (node (node (lf 1138821) (lf 138549404860462) (lf 1138821) (lf 1138821)) (node (lf 133602810945683) (lf 900805694897848348) (lf 133602810945683) (lf 133602810945683)) (node (lf 104576584825608357357961290) (lf 972868788104249352) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8658067569) (lf 14496972850) (lf 8658067569) (lf 8658067569))) (node (node (lf 13624270987) (lf 1135026965952036954) (lf 13624270987) (lf 13624270987)) (node (lf 12416630964) (lf 7600959377255090946100) (lf 12416630964) (lf 12416630964)) (node (lf 876647) (lf 9002893890470824935436) (lf 876647) (lf 876647)) (node (lf 3326259) (lf 13153992772) (lf 3326259) (lf 3326259))) (node (node (lf 3691192343) (lf 1008906378532012048) (lf 3691192343) (lf 3691192343)) (node (lf 7896134315035445444742) (lf 927851482454802504) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 990873288056635412) (lf 1957999) (lf 1957999)) (lf 3178861)) (node (node (lf 1319055) (lf 98963563118616) (lf 1319055) (lf 1319055)) (node (lf 53331750412361) (lf 138546787582064) (lf 53331750412361) (lf 53331750412361)) (node (lf 1693423836756623476) (lf 990907372917112868) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 13087146000))) (node (node (node (lf 2483101701) (lf 107214598209590) (lf 2483101701) (lf 2483101701)) (node (lf 29140480991253) (lf 981870488190664732) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956382669815962) (lf 9002893888271801679880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195149) (lf 108863999754296) (lf 3195149) (lf 3195149))) (node (node (lf 1171471) (lf 102258473893904) (lf 1171471) (lf 1171471)) (node (lf 1126002723126591642) (lf 98964100251700) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8929278100447367282850) (lf 81369229459476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195205) (lf 7748542346939895201862) (lf 3195205) (lf 3195205))) (node (node (lf 1269787) (lf 981897974504865808) (lf 1269787) (lf 1269787)) (node (lf 110514207752328) (lf 1135017065582624840) (lf 110514207752328) (lf 110514207752328)) (node (lf 13577380161132323242064) (lf 118758396182564) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3252619)) (node (node (lf 319523) (lf 981897974504865816) (lf 319523) (lf 319523)) (node (lf 102158438020456222141603906) (lf 115455096930364) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315707) (lf 7748515307749944885286) (lf 16846315707) (lf 16846315707)) (lf 107214866432024))) (node (node (node (lf 4765048839) (lf 102265521045562) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025331) (lf 102260219002926) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709890977949) (lf 134149546344456) (lf 123709890977949) (lf 123709890977949)) (node (lf 3490073) (lf 107757508788284) (lf 3490073) (lf 3490073))) (node (node (lf 5570207763) (lf 85767544340496) (lf 5570207763) (lf 5570207763)) (node (lf 1597507) (lf 900819986669961270) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 97866467393556) (lf 16577781959) (lf 16577781959)) (node (lf 3227987) (lf 1098997069891141706) (lf 3227987) (lf 3227987))) (node (node (lf 1286173) (lf 1135026961187029008) (lf 1286173) (lf 1286173)) (node (lf 8634058124478159274122) (lf 113257751642190) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224480056519836713138) (lf 101159096746020) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3359103)) (node (node (lf 3825524773) (lf 1135026961187029016) (lf 3825524773) (lf 3825524773)) (node (lf 64327135158293) (lf 14093639762) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105067245805) (lf 882798990016872490) (lf 139105067245805) (lf 139105067245805)) (lf 89620667023388))) (node (node (node (lf 40133852274697) (lf 119859854393428) (lf 40133852274697) (lf 40133852274697)) (node (lf 135802102669479) (lf 117655261069358) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827031) (lf 990868890009763852) (lf 1827031) (lf 1827031)) (node (lf 3326245) (lf 14764703804) (lf 3326245) (lf 3326245))) (node (node (lf 46732801187861) (lf 138546786975760) (lf 46732801187861) (lf 46732801187861)) (node (lf 13490495621) (lf 1008906380142968886) (lf 13490495621) (lf 13490495621)) (node (lf 16846250187) (lf 882786896194338836) (lf 16846250187) (lf 16846250187)) (node (lf 3539291) (lf 129756465823826) (lf 3539291) (lf 3539291))) (node (node (lf 720662262378037388) (lf 100059182383128) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1695823) (lf 8265123247394833252438) (lf 1695823) (lf 1695823)) (node (lf 134706416615604) (lf 118760409694244) (lf 134706416615604) (lf 134706416615604)) (lf 98960543219728)) (node (node (lf 15906201741) (lf 7896017197248293535772) (lf 15906201741) (lf 15906201741)) (node (lf 119311441649815) (lf 6567707497755597504520) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007735) (lf 118759201669170) (lf 1007735) (lf 1007735)) (lf 107212853608476)))) (node (node (node (node (lf 1138823) (lf 963869287243235380) (lf 1138823) (lf 1138823)) (node (lf 8929061901273753084066) (lf 927827293198991388) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510733439179) (lf 7231925392399170682888) (lf 121510733439179) (lf 121510733439179)) (node (lf 8657969249) (lf 129754318340146) (lf 8657969249) (lf 8657969249))) (node (node (lf 7453250302387237781643) (lf 123158389522528) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33539064422427) (lf 900818889574252596) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925349) (lf 9395896332) (lf 1925349) (lf 1925349)) (node (lf 3473719) (lf 115461874925636) (lf 3473719) (lf 3473719))) (node (node (lf 12282159251) (lf 102260219002896) (lf 12282159251) (lf 12282159251)) (node (lf 1646665) (lf 109958679658568) (lf 1646665) (lf 1646665)) (node (lf 7584210991) (lf 972892978165727252) (lf 7584210991) (lf 7584210991)) (lf 3342701)) (node (node (lf 1237135) (lf 100061195714584) (lf 1237135) (lf 1237135)) (node (lf 53331750412305) (lf 118756383383560) (lf 53331750412305) (lf 53331750412305)) (node (lf 1693423836756623416) (lf 1769508) (lf 1693423836756623416) (lf 1693423836756623416)) (lf 138551552344080))) (node (node (node (lf 4630618117) (lf 1008913531129298998) (lf 4630618117) (lf 4630618117)) (node (lf 33538930286613) (lf 1008892086491807772) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555816989) (lf 111059801817096) (lf 53332555816989) (lf 53332555816989)) (node (lf 3375377) (lf 12348686392) (lf 3375377) (lf 3375377))) (node (node (lf 3154239499) (lf 117653515730960) (lf 3154239499) (lf 3154239499)) (node (lf 68723570810909) (lf 963869284357554228) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693605) (lf 9932406804) (lf 7315693605) (lf 7315693605)) (node (lf 3342661) (lf 1098987168514834502) (lf 3342661) (lf 3342661))) (node (node (lf 6107127827) (lf 1135020364117164048) (lf 6107127827) (lf 6107127827)) (node (lf 1663051) (lf 113257214541902) (lf 1663051) (lf 1663051)) (node (lf 7852679251) (lf 93463857414180) (lf 7852679251) (lf 7852679251)) (lf 3449251)) (node (node (lf 1400995) (lf 117653516222488) (lf 1400995) (lf 1400995)) (node (lf 120410953375891) (lf 891820484734795844) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298289549712696230074) (lf 11140726822) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 117660831105048))) (node (node (node (lf 13355786375) (lf 109964249694280) (lf 13355786375) (lf 13355786375)) (node (lf 134152768102578) (lf 109959216431150) (lf 134152768102578) (lf 134152768102578)) (node (lf 16980386013) (lf 666609716033650700) (lf 16980386013) (lf 16980386013)) (node (lf 3473693) (lf 13288128572) (lf 3473693) (lf 3473693))) (node (node (lf 12013707411) (lf 85769960259600) (lf 12013707411) (lf 12013707411)) (node (lf 680003) (lf 9298059833138968330294) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 828743700665794580) (lf 1925227) (lf 1925227)) (node (lf 3424597) (lf 1098993765584617552) (lf 3424597) (lf 3424597))) (node (node (lf 51131384569877) (lf 8053981200) (lf 51131384569877) (lf 51131384569877)) (node (lf 15906611403) (lf 117655261069396) (lf 15906611403) (lf 15906611403)) (node (lf 68727597867093) (lf 990893079265738788) (lf 68727597867093) (lf 68727597867093)) (lf 3473791)) (node (node (lf 1333096278577676296) (lf 8053981208) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 64327135043605) (lf 1827032) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304224719069) (lf 107763548586026) (lf 141304224719069) (lf 141304224719069)) (lf 878301993364799516))) (node (node (node (lf 109960357789828) (lf 13087211604) (lf 109960357789828) (lf 109960357789828)) (node (lf 1107986125593821334) (lf 119854821228590) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12986944728738600452128) (lf 801717703512834060) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522857) (lf 891820483728162884) (lf 3522857) (lf 3522857))) (node (node (lf 83418980840616371656237060) (lf 927840484519739408) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 56630687948871) (lf 900822187572265018) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 107762072190996) (lf 1941613) (lf 1941613)) (node (lf 3342685) (lf 15839461484) (lf 3342685) (lf 3342685))) (node (node (lf 990879889489035404) (lf 117653515911192) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 61028197556295) (lf 1008923972329013334) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147507) (lf 1098986069003108388) (lf 8121147507) (lf 8121147507)) (lf 102265520603152)) (node (node (lf 11142328850567594852390) (lf 810733702887145500) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798002144061472918) (lf 7748299118475156291592) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974943) (lf 882803388868755506) (lf 974943) (lf 974943)) (lf 100066497314862)))) (node (node (node (node (lf 1204363) (lf 98963563118627) (lf 1204363) (lf 1204363)) (node (lf 1482805) (lf 85769423847452) (lf 1482805) (lf 1482805)) (node (lf 121510733373595) (lf 972878683709046792) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 12348522552) (lf 3162371) (lf 3162371))) (node (node (lf 1206980094371930122) (lf 13087211632) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 102816351084699) (lf 8043708256622689763380) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 747678904554389524) (lf 1925351) (lf 1925351)) (node (lf 3506491) (lf 14497120324) (lf 3506491) (lf 3506491))) (node (node (lf 14429905047) (lf 927851479636181008) (lf 14429905047) (lf 14429905047)) (node (lf 44535120437257) (lf 981894677446475848) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943823) (lf 990910675210174484) (lf 16040943823) (lf 16040943823)) (lf 3457393)) (node (node (lf 6509830173) (lf 1008908577555300376) (lf 6509830173) (lf 6509830173)) (node (lf 62127843385361) (lf 118757188689940) (lf 62127843385361) (lf 62127843385361)) (node (lf 8389615675) (lf 16375513124) (lf 8389615675) (lf 8389615675)) (lf 10939121688))) (node (node (node (lf 9463472261) (lf 1135014320695902262) (lf 9463472261) (lf 9463472261)) (node (lf 64325255864341) (lf 819754091852234798) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057749) (lf 972892977360420872) (lf 68725987057749) (lf 68725987057749)) (node (lf 3522833) (lf 9002956965054864048184) (lf 3522833) (lf 3522833))) (node (node (lf 113259295359110) (lf 8053260304) (lf 113259295359110) (lf 113259295359110)) (node (lf 1423205656064065564) (lf 9298140896832749518900) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 16443613413) (lf 91269397528596) (lf 16443613413) (lf 16443613413)) (node (lf 3457353) (lf 945866977925791818) (lf 3457353) (lf 3457353))) (node (node (lf 12550643867) (lf 7516880912) (lf 12550643867) (lf 12550643867)) (node (lf 12175256455500754599946) (lf 963883578008715342) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846332147) (lf 828760191729549348) (lf 16846332147) (lf 16846332147)) (lf 3187075)) (node (node (lf 1368103) (lf 8053751832) (lf 1368103) (lf 1368103)) (node (lf 1089988771729391762) (lf 1098986069003108415) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329366109) (lf 120957419880486) (lf 68727329366109) (lf 68727329366109)) (lf 123158389325848))) (node (node (node (lf 13356032135) (lf 113262784577614) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 113257214492718) (lf 1499191) (lf 1499191)) (node (lf 1135030266232520860) (lf 765688905285795852) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3440927) (lf 655420) (lf 3440927) (lf 3440927))) (node (node (lf 12013756563) (lf 109955994992656) (lf 12013756563) (lf 12013756563)) (node (lf 1728707) (lf 981884780365381686) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 101165002326036) (lf 7315742763) (lf 7315742763)) (node (lf 3424599) (lf 134154915053648) (lf 3424599) (lf 3424599))) (node (node (lf 85837127663781805736280084) (lf 810733698323546136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15906414733) (lf 119854821228628) (lf 15906414733) (lf 15906414733)) (node (lf 68727329169461) (lf 108856349261860) (lf 68727329169461) (lf 68727329169461)) (lf 10938941456)) (node (node (lf 58827831894059) (lf 927827290380156956) (lf 58827831894059) (lf 58827831894059)) (node (lf 12544308438262509764628) (lf 16375513183) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1153060609606975708) (lf 1098971775352045610) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 107212853379100))) (node (node (node (lf 13422895236) (lf 1008923977362178134) (lf 13422895236) (lf 13422895236)) (node (lf 3825655833) (lf 138546787516462) (lf 3825655833) (lf 3825655833)) (node (lf 141302345474265) (lf 101164465455116) (lf 141302345474265) (lf 141302345474265)) (node (lf 3309867) (lf 909834882237677636) (lf 3309867) (lf 3309867))) (node (node (lf 85771907383428) (lf 1008905279020367888) (lf 85771907383428) (lf 85771907383428)) (node (lf 98531217821735768159698950) (lf 8265105217603160948794) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441600868458) (lf 9002902902068126203924) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3440993) (lf 134156257230956) (lf 3440993) (lf 3440993))) (node (node (lf 221207) (lf 8053440536) (lf 221207) (lf 221207)) (node (lf 113813078204559) (lf 1008926170815397978) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986798647) (lf 13556596772) (lf 7986798647) (lf 7986798647)) (lf 117660831105040)) (node (node (lf 32439284441139) (lf 819740902141902876) (lf 32439284441139) (lf 32439284441139)) (node (lf 123159866687688) (lf 9002677715489687502856) (lf 123159866687688) (lf 123159866687688)) (node (lf 2105583) (lf 108863597101106) (lf 2105583) (lf 2105583)) (lf 10939433006))))) (node (node (node (node (node (lf 155659) (lf 13087146030) (lf 155659) (lf 155659)) (node (lf 100617462112403) (lf 900805693018800156) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133398278219) (lf 118756382900232) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958111) (lf 1098976173398556722) (lf 1958111) (lf 1958111))) (node (node (lf 9597722763) (lf 119857707090010) (lf 9597722763) (lf 9597722763)) (node (lf 66524279119897) (lf 7379535397975390371892) (lf 66524279119897) (lf 66524279119897)) (node (lf 1153045214564909216) (lf 972885281047347212) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162419) (lf 9002920942854914785348) (lf 3162419) (lf 3162419))) (node (node (lf 1237015) (lf 100061195714576) (lf 1237015) (lf 1237015)) (node (lf 118210990497927) (lf 8043708267617806041160) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484325) (lf 9002920916466635718676) (lf 16980484325) (lf 16980484325)) (lf 3162467)) (node (node (lf 86441664369572614215221262) (lf 963869282075574296) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1071978770998050958) (lf 123153356292192) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577781943) (lf 129749620490276) (lf 16577781943) (lf 16577781943)) (lf 123158389325840))) (node (node (node (lf 1089541) (lf 878304194132918326) (lf 1089541) (lf 1089541)) (node (lf 33538661834789) (lf 963856089681149980) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191345281055680184474) (lf 1098953083654209544) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293443) (lf 8117450199120411656248) (lf 3293443) (lf 3293443))) (node (node (lf 10537246853) (lf 3087204368) (lf 10537246853) (lf 10537246853)) (node (lf 137451504287914) (lf 981883680853753908) (lf 137451504287914) (lf 137451504287914)) (node (lf 1990851) (lf 882786895388770324) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 129755526299716) (lf 3350935) (lf 3350935))) (node (node (lf 10330428896601853558792) (lf 109959216431120) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 119310502109321) (lf 9298167929425630068808) (lf 119310502109321) (lf 119310502109321)) (node (lf 13577380161132323242064) (lf 91263491948580) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3277173)) (node (node (lf 15100813469) (lf 109958679560216) (lf 15100813469) (lf 15100813469)) (node (lf 50033618231379) (lf 11409285162) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599003) (lf 101166210285606) (lf 16980599003) (lf 16980599003)) (lf 98960543219736))) (node (node (node (lf 13221666949) (lf 981891933633462330) (lf 13221666949) (lf 13221666949)) (node (lf 93091568007182266614972436) (lf 1008906378532012078) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12839492374438441861148) (lf 120955406614536) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3408153) (lf 134152767569976) (lf 3408153) (lf 3408153))) (node (node (lf 10035389081661512712200) (lf 837755296490422288) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 2105529) (lf 1135006070466281524) (lf 2105529) (lf 2105529)) (node (lf 6912794663) (lf 801722101559345172) (lf 6912794663) (lf 6912794663)) (node (lf 3359055) (lf 8117513259410799607882) (lf 3359055) (lf 3359055))) (node (node (lf 14698111115) (lf 1008926169741606928) (lf 14698111115) (lf 14698111115)) (node (lf 15772278987) (lf 1008919573745631310) (lf 15772278987) (lf 15772278987)) (node (lf 16846315731) (lf 990889780730806308) (lf 16846315731) (lf 16846315731)) (lf 3441021)) (node (node (lf 126455045701766) (lf 1135024762163740696) (lf 126455045701766) (lf 126455045701766)) (node (lf 51132995624981) (lf 655423) (lf 51132995624981) (lf 51132995624981)) (node (lf 114852675792889672658288700) (lf 9002812842170206535722) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 13087211544))) (node (node (node (lf 1140924421) (lf 1135020368882270286) (lf 1140924421) (lf 1140924421)) (node (lf 101717107957911) (lf 7516880942) (lf 101717107957911) (lf 101717107957911)) (node (lf 778319) (lf 909804095509135372) (lf 778319) (lf 778319)) (node (lf 3227941) (lf 120960775323708) (lf 3227941) (lf 3227941))) (node (node (lf 29139004497941) (lf 123151745138704) (lf 29139004497941) (lf 29139004497941)) (node (lf 97926681115941660810297348) (lf 963870383332311094) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726059) (lf 1098959680723976212) (lf 15906726059) (lf 15906726059)) (node (lf 3440987) (lf 990910679370924114) (lf 3440987) (lf 3440987))) (node (node (lf 121506840682645) (lf 85769423388696) (lf 121506840682645) (lf 121506840682645)) (node (lf 129757137682572) (lf 8053981268) (lf 129757137682572) (lf 129757137682572)) (node (lf 138554908754148) (lf 491556) (lf 138554908754148) (lf 138554908754148)) (lf 13086605328)) (node (node (lf 1053944578863022218) (lf 7379508363183486566428) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 119311441748167) (lf 8117197971152999383048) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056887) (lf 828760191998033970) (lf 1056887) (lf 1056887)) (lf 1008895937198424092)))) (node (node (node (node (lf 1204357) (lf 138551552344110) (lf 1204357) (lf 1204357)) (node (lf 133603213631667) (lf 9298059818845317169180) (lf 133603213631667) (lf 133603213631667)) (node (lf 104575551798932480008470554) (lf 91268592222216) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8658067553) (lf 1098997068280528946) (lf 8658067553) (lf 8658067553))) (node (node (lf 11476885643) (lf 123156241973344) (lf 11476885643) (lf 11476885643)) (node (lf 1531963) (lf 900818887158333492) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 7748542315054057996300) (lf 942187) (lf 942187)) (node (lf 3391797) (lf 1098986069003206724) (lf 3391797) (lf 3391797))) (node (node (lf 5838675991) (lf 100063074762768) (lf 5838675991) (lf 5838675991)) (node (lf 8486430125394151096454) (lf 9298086864632337252424) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211051) (lf 9932767252) (lf 7584211051) (lf 7584211051)) (lf 3244397)) (node (node (lf 1269911) (lf 98964099989528) (lf 1269911) (lf 1269911)) (node (lf 62127843434569) (lf 882780300131205128) (lf 62127843434569) (lf 62127843434569)) (node (lf 13872528070710259515448) (lf 14093533220) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 10939727888))) (node (node (node (lf 4630585349) (lf 963877534855512118) (lf 4630585349) (lf 4630585349)) (node (lf 64324987412517) (lf 981870488727535644) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810525) (lf 972886380290555912) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 972888582535069752) (lf 3244301) (lf 3244301))) (node (node (lf 1140973575) (lf 109955994812432) (lf 1140973575) (lf 1140973575)) (node (lf 33539064504349) (lf 1135006070466052148) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 945837291111481364) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 9002920943954426413126) (lf 3227973) (lf 3227973))) (node (node (lf 1946378251) (lf 1008919572671741968) (lf 1946378251) (lf 1946378251)) (node (lf 972888033719779464) (lf 963883575726997582) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1657395039200723024) (lf 11140382756) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3375481)) (node (node (lf 352291) (lf 1008919572671741976) (lf 352291) (lf 352291)) (node (lf 102158438002440724053245970) (lf 778300) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846250203) (lf 972885282792177702) (lf 16846250203) (lf 16846250203)) (lf 113262784528408))) (node (node (node (lf 9597689991) (lf 107214866874426) (lf 9597689991) (lf 9597689991)) (node (lf 134702322573461) (lf 109956800512046) (lf 134702322573461) (lf 134702322573461)) (node (lf 16980353243) (lf 666609713080860684) (lf 16980353243) (lf 16980353243)) (node (lf 3522841) (lf 118760409694268) (lf 3522841) (lf 3522841))) (node (node (lf 5570453523) (lf 981870486713761808) (lf 5570453523) (lf 5570453523)) (node (lf 565315) (lf 8043681236124437119030) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 9002812830075578630164) (lf 16577781927) (lf 16577781927)) (node (lf 3277139) (lf 9003002010946742485066) (lf 3277139) (lf 3277139))) (node (node (lf 33537051025421) (lf 123152819290128) (lf 33537051025421) (lf 33537051025421)) (node (lf 14832722117) (lf 1135020364117442638) (lf 14832722117) (lf 14832722117)) (node (lf 2007157) (lf 882806686598234148) (lf 2007157) (lf 2007157)) (lf 3383707)) (node (node (lf 2617548809) (lf 123152819290136) (lf 2617548809) (lf 2617548809)) (node (lf 64327672045637) (lf 1062964968028889170) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105067245789) (lf 11408998442) (lf 139105067245789) (lf 139105067245789)) (lf 107212853067804))) (node (node (node (lf 4899086345) (lf 123156241842260) (lf 4899086345) (lf 4899086345)) (node (lf 135802102669463) (lf 117655797940270) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827023) (lf 9395535884) (lf 1827023) (lf 1827023)) (node (lf 3375401) (lf 1098999263142838332) (lf 3375401) (lf 3375401))) (node (node (lf 83417800140907063963435012) (lf 819754091852234768) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15369543813) (lf 100063612108854) (lf 15369543813) (lf 15369543813)) (node (lf 16846250155) (lf 7748515297854340235284) (lf 16846250155) (lf 16846250155)) (node (lf 3178845) (lf 134154512400466) (lf 3178845) (lf 3178845))) (node (node (lf 990879889489084564) (lf 109955994992664) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 44535523139655) (lf 981902374564741206) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135041812513980596) (lf 990899676335603748) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 100066497314832)) (node (node (lf 1941645) (lf 8043591149838238384156) (lf 1941645) (lf 1941645)) (node (lf 9076798002144061571270) (lf 666607515668217864) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007727) (lf 11945869362) (lf 1007727) (lf 1007727)) (lf 89620667629596)))) (node (node (node (node (lf 1204359) (lf 963877534721294388) (lf 1204359) (lf 1204359)) (node (lf 8929043885775664726162) (lf 963856087936303132) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003542139091) (lf 972875385174114312) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050849) (lf 134152364916786) (lf 17249050849) (lf 17249050849))) (node (node (lf 1155085) (lf 1135030262339436640) (lf 1155085) (lf 1155085)) (node (lf 67624059232299) (lf 9298059832039456702516) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990885) (lf 972892977628856332) (lf 1990885) (lf 1990885)) (node (lf 3506487) (lf 8707809066472044118084) (lf 3506487) (lf 3506487))) (node (node (lf 14429642899) (lf 963872580610506768) (lf 14429642899) (lf 14429642899)) (node (lf 44535120453701) (lf 109959216529480) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960495) (lf 8117513229723985657876) (lf 7449960495) (lf 7449960495)) (lf 3285391)) (node (node (lf 999887088542466190) (lf 1008906378532012056) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 62127843434513) (lf 9127583752) (lf 62127843434513) (lf 62127843434513)) (node (lf 1693423836756607032) (lf 134154915053604) (lf 1693423836756607032) (lf 1693423836756607032)) (lf 89620666875928))) (node (node (node (lf 2483200005) (lf 100066497790006) (lf 2483200005) (lf 2483200005)) (node (lf 64325524332597) (lf 9298167905236374257692) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725718605909) (lf 990866690986868744) (lf 68725718605909) (lf 68725718605909)) (node (lf 3440913) (lf 1098979471933440056) (lf 3440913) (lf 3440913))) (node (node (lf 5301985295) (lf 119852807421968) (lf 5301985295) (lf 5301985295)) (node (lf 1423171021246464028) (lf 9298122882434240004148) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 7852564549) (lf 1098959680723779604) (lf 7852564549) (lf 7852564549)) (node (lf 3162439) (lf 9002956972751445442630) (lf 3162439) (lf 3162439))) (node (node (lf 6107389979) (lf 117653516222480) (lf 6107389979) (lf 6107389979)) (node (lf 58829979639883) (lf 113257751412814) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679219) (lf 118758664650788) (lf 7852679219) (lf 7852679219)) (lf 3473785)) (node (node (lf 1466531) (lf 119852807913496) (lf 1466531) (lf 1466531)) (node (lf 133605092909203) (lf 118760409915460) (lf 133605092909203) (lf 133605092909203)) (node (lf 2072701) (lf 1098969576328790054) (lf 2072701) (lf 2072701)) (lf 119857706909720))) (node (node (node (lf 11208351879) (lf 963880284506996808) (lf 11208351879) (lf 11208351879)) (node (lf 1098979476296319124) (lf 1135017065582231598) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101304989) (lf 81373255860236) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 13556596796) (lf 3490077) (lf 3490077))) (node (node (lf 14161191059) (lf 1134992876326060048) (lf 14161191059) (lf 14161191059)) (node (lf 1614019) (lf 927841584434233398) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 7748461254658811691028) (lf 7449976939) (lf 7449976939)) (node (lf 3490133) (lf 120960775323728) (lf 3490133) (lf 3490133))) (node (node (lf 51131384569869) (lf 138546787516432) (lf 51131384569869) (lf 51131384569869)) (node (lf 14832722061) (lf 1135024762163740756) (lf 14832722061) (lf 14832722061)) (node (lf 68727597867061) (lf 12348489764) (lf 68727597867061) (lf 68727597867061)) (lf 3506559)) (node (node (lf 162731479318564) (lf 138546787516440) (lf 162731479318564) (lf 162731479318564)) (node (lf 12544308438262509879364) (lf 134154915053631) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141304224653533) (lf 945849385739747370) (lf 141304224653533) (lf 141304224653533)) (lf 878304192388087836))) (node (node (node (lf 109960357789828) (lf 138551552344148) (lf 109960357789828) (lf 109960357789828)) (node (lf 1515577) (lf 123152819290158) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695200) (lf 972875385442549772) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162411) (lf 8117459212916736180292) (lf 3162411) (lf 3162411))) (node (node (lf 99516339626131) (lf 98961684070416) (lf 99516339626131) (lf 99516339626131)) (node (lf 98530627489893313900199942) (lf 981886979388637242) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727060930667) (lf 9002893894868871446548) (lf 68727060930667) (lf 68727060930667)) (node (lf 3318163) (lf 16376332404) (lf 3318163) (lf 3318163))) (node (node (lf 270363) (lf 119852807602200) (lf 270363) (lf 270363)) (node (lf 100949364644900102929465358) (lf 9298167937122211463254) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147495) (lf 13288128548) (lf 8121147495) (lf 8121147495)) (lf 107214866432016)) (node (node (lf 11142328850567594852366) (lf 9297969746852769595420) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 972858892499451912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138689183988937637950) (lf 7748515314347014651954) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 107214597963822)))) (node (node (node (node (lf 1597579) (lf 98966986162228) (lf 1597579) (lf 1597579)) (node (lf 33538930286643) (lf 85769960718364) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003542139035) (lf 101164197019656) (lf 138003542139035) (lf 138003542139035)) (node (lf 3187075) (lf 1098979471933276216) (lf 3187075) (lf 3187075))) (node (node (lf 1206980094170578948) (lf 138549404860528) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 138001260109995) (lf 8265069185507607035956) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 765693303332306964) (lf 1990887) (lf 1990887)) (node (lf 3178813) (lf 1062968272469459012) (lf 3178813) (lf 3178813))) (node (node (lf 963870385950048390) (lf 109956800512016) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1477224663142154248) (lf 981894677983346760) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16040911055) (lf 14496727060) (lf 16040911055) (lf 16040911055)) (lf 3482023)) (node (node (lf 2214797329) (lf 102262098051096) (lf 2214797329) (lf 2214797329)) (node (lf 62128917192721) (lf 9932890132) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255266907) (lf 1099008059235991588) (lf 8255266907) (lf 8255266907)) (lf 4496670744))) (node (node (node (lf 10000343173) (lf 900827140340645946) (lf 10000343173) (lf 10000343173)) (node (lf 33538661720085) (lf 900818886352863278) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555767837) (lf 8117513223126915891208) (lf 53332555767837) (lf 53332555767837)) (node (lf 3277077) (lf 990910677626093624) (lf 3277077) (lf 3277077))) (node (node (lf 44531361882121) (lf 138546786795536) (lf 44531361882121) (lf 44531361882121)) (node (lf 516155) (lf 1008905280094470196) (lf 516155) (lf 516155)) (node (lf 15906676933) (lf 8707610881700160389140) (lf 15906676933) (lf 15906676933)) (node (lf 3162443) (lf 118760812445770) (lf 3162443) (lf 3162443))) (node (node (lf 14698127515) (lf 8053751824) (lf 14698127515) (lf 14698127515)) (node (lf 12175328513094792527882) (lf 9298122896727891165262) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662547) (lf 97860561813540) (lf 16443662547) (lf 16443662547)) (lf 3219847)) (node (node (lf 3691372583) (lf 138546787287064) (lf 3691372583) (lf 3691372583)) (node (lf 1089990970752647314) (lf 13288333382) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727329366077) (lf 129753513033766) (lf 68727329366077) (lf 68727329366077)) (lf 7516479512))) (node (node (node (lf 7305658333200028598407) (lf 963883583041880142) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730989123407855654) (lf 113257751363630) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826911) (lf 828739301008506892) (lf 1826911) (lf 1826911)) (node (lf 3473695) (lf 134148203872316) (lf 3473695) (lf 3473695))) (node (node (lf 14161240211) (lf 113254932529168) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 1008906378532257846) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 9002839851673342902292) (lf 7181262891) (lf 7181262891)) (node (lf 3490135) (lf 14764703824) (lf 3490135) (lf 3490135))) (node (node (lf 85837127663781805736280076) (lf 900805692213133336) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15906611341) (lf 1135026961187029076) (lf 15906611341) (lf 15906611341)) (node (lf 112434676557187077582389300) (lf 111055640952868) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 13086425104)) (node (node (lf 10994736874783047434250) (lf 85767544487964) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1761367) (lf 5460866824533992112136) (lf 1761367) (lf 1761367)) (node (lf 1153060609606910172) (lf 9002956957358282653738) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 963859940924637212))) (node (node (node (lf 1138699) (lf 117660831318102) (lf 1138699) (lf 1138699)) (node (lf 8120639543) (lf 138546787581998) (lf 8120639543) (lf 8120639543)) (node (lf 123709890961569) (lf 882782497342455820) (lf 123709890961569) (lf 123709890961569)) (node (lf 3359023) (lf 7748542345840383574084) (lf 3359023) (lf 3359023))) (node (node (lf 98966516703378) (lf 98963563118608) (lf 98966516703378) (lf 98966516703378)) (node (lf 118211393167559) (lf 1008908578629353530) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639378441399517284) (lf 909808493958610964) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3473761)) (node (node (lf 221199) (lf 138546786975768) (lf 221199) (lf 221199)) (node (lf 131405532717199) (lf 1008926171352268890) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986667575) (lf 115454224498724) (lf 7986667575) (lf 7986667575)) (lf 119852807512080)) (node (node (lf 63225878470707) (lf 8264979100320919928860) (lf 63225878470707) (lf 63225878470707)) (node (lf 15034163414) (lf 747672307484622856) (lf 15034163414) (lf 15034163414)) (node (lf 2105567) (lf 111062620389426) (lf 2105567) (lf 2105567)) (lf 13086916654))))))
set_option maxRecDepth 524288 in
private def p25367 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17da248c7070921198e38584908cc31c2424841878cc2061a32fc65f030d197633181868cb719740c346278cb6061a004c6270011188631080088c3b18740044653833a118423c86fb0e8a194c098815d0e8616742e386f90e9e1a6c1188299857e0a6214dc2bf05351046231841087c311941f043e388ca0f8a1f2c46507c90de62338378867b0b4c19e434185a60d0219dc2d306753e96230847688e71184239447588c211d2178c2d705e13df60da8fa89ecf0b747d24f4383463d9a796c4df1ef93c261678f2c837712d40dd4571857e3d0a17dc2d105f511be2298f08871711bc1c5442588d610921a6c2db06990e162378384870711bc1c1438988de0e221dcc2dd077107160d981c4839706cc0e544ab836a15c2109c1b70425085e0db821687830b741e043bb85ba0eea0e1c1b303850c4616c831087ef11b41fb43f588da0fd21f9c46d07e5086e0db821a842b06dc10a4219836e08620f3c1b503cd0c4e16c8312861f0b64187430d85b20c321dfc2dd077d0fbe23683ee87e311b41f8448388d2120a216c46b085910a62358428884f11ac213442b88d610aa240c469090112162348484839312ac0e44f2788da3c9a0bac1b702e903ee01f8f9f01f53f260928fc78dfa192639a86489a9f353c1ea8d58838f13440e34fc5893e15a2338c7350ce11b7e38186de8d271cd43494e65827a05b2394c6b30e5132e665c8e6485cf0b3c1734dad8942006c7a74cbb99760f341e48cf0997734541ea8e90877b0b741de4cb9997232ec1ea8dac99730f341e48cb89f8704c40ae4fc187aa0f3474a4fbf8c2611947dd83a70dc61b943a787450df21b6c23b817907c53ef6309843f17ce0674382815d0cb31aa432c4fbb826e16841d384109adf16a41534c239b1a35ac65383c71add11ee230847a85e301041784bef8dfa1cce39a873297cf11840ce843f08ed2f8e6128be902a22fea5efcbe317ce05540ab8bde97cf2fe40a88be697c72fbc5f1815318453ee601f80729f6f1a1c3554fb59a463a941e58eea877b152c1de4fb38276028c0b64fb188da161418283f49ccb33046dc83cb1b65394e6738e650796394a1dec0e107793ebe4de806b127d3eb64d4806b124d3eae09983a7081d3ea616d84f109593e9e4e8806b12a10726250801b03913e9606b83be9f47004c00d80729f4300fc07e8f9f802e01ca7cec46d08d20ffa7cdc4cf09961822100c1b104013e6616e80d707793e5e2d482a89b1b363465783c3196536361e883cb1b193e5630c82ca9f270b741de4e7b807e01e2367ce7b1d0e0dbc747467f8d9e19fa7c8c0b103f13e3e2d482aa9f1b04f40b84f8b8c16155c2e34f859f0a3e22171c2cf05c53e260d7808103c13e1e74e83191d713e1633b862a9f0718342e3462985a6137c3148f7c9f0300d47bd4f7f8a7a15041534f7d835e02140f04f7b89660ba2359c6f70d65190637b86409ef31ad4321c6a70c853dde24e849f0b693c1e2688f069eeb03b40ae4f738c363dc60d482ca9edf186c2424f6d8c32177a7b5c5151ed30b0c05881f69ecf118430a839f08f13d9616784b305c93d8e258802d1e753d8625885bf09fd121e30d84868d8b137c04284b900661b1479d86f70cd51b1616986310d8a0cfc1cb809a8d0f1cf4343448788d206a42434d739ae612e425a8eaa9ae735cc2588d749ebf12c42598e8e84c30b041304f5d805e0b920e3c1b300ba071a7adc74f0cfd3d6637d8f578e8a194a7aac57b1e893d4e2d285a309593d4627485209e9f06cc0e34f0783663c1a7a6c5a708a6177a7a5c13308253d2628a852e9e8f14540df81f88e031c0c3804f45858206fc28a81f90306098a7a1c5a1026e0a620bac54b01c2085a0b9c173031205d279ec4911e7a13fa17dc4c7009a0bea79acd531e6a390a7a0c70f0ccd3cfe36c874f0c893cf6386873d0e0d06ee0d5803303753cee0d5824103753ce626e84fa9e6f16fc27e46af85ca13fc357870f8e5a1c3a312c6250e4e158279ac2411c313cce2c4811d04e13cc60d581ba9e5f007c00682f09e5b12dc01c83d505d13cae1e680cd01e53ca625c824503753c9e2c4811d07e53c960ce818708ee196c3a786f89e4719a431fc7170c7d1afe35f873d0c553c860a980a09e3f043c2bc8f1d82523c6e2ca8f198c9a1c0c39c4105858204342bd826301ff1654348874f0e5d01f6082800f01fd01ee03e800b00f51406234848689fb140424484fc9e2f178c07d4f1589b613fa2f1c0d301a2065a2f0c5e10bf2178a1c3c46f070d1aee37b86ba9e2717dc297874d0d9f1d3c38c46b78e7a1afa30fc61f0d6d19de39e86768d83188c36046b98c4a1b3a345c6250d15188e31186b88cfb0b5c1784629867e18a433e4f1189fe1afc39e870c9e1f035408146298c521b12786c6110b211a2634486798e5a19e2063c0c71e171bfc31cc71f0c71046608b811b0049045608c811500493c262d3813f08513c1e02e81c88ae3022c0f3456b8ae2125c2b54f038316063c0b845ff8bfe17f416c82db071537a60c6819102e108966f48f03044a35a41108df09bd337a411b821f0466352a782c5f9027a0aa2112c225047634fa781cf031bd337a411582411a7937a66ac82271bd13c0e6a68de7045e387a780c04302053bfe77f8f01005200b46274f019dfe2fac0198bde9dff00ac018803717c1) (q (ReplayFast.packedGroup 6 0x2d92839c28120e541fe140810d0af6098a83ec57920ea1ce438086df08f641ee0bc83e2a0f304741fb5077834204a283ac5790b2141ce086907081b7037c06d8196a0e3184c806c1a1201941be2cd84371f052d3609e8196961b04f4155493392662d34594839716192d361c8839d169924ce4aa8933071e249a81fc06d207d41b68368b8712aa0e545a6506da0da0e7c1cb8b48a0db25441c98932a0d70e7c5925069808e0402833c13d1f2d41962a0856ca0c718341cf843d206141861cf8615087e40c2785cf0b018540260d190090189048632d86490241417e0ca8274a0bb01b40945039a072057282dc0ab02d9416621e81a120a9415e08e83f4a0ab3e94829cfbf0b8d1d4634c875094bf02cc0588a5ea0a30b7416d8426a09f04f40b7504d868a41327f4cfe902b141362fc85fd0856412e0c88386a09319640af50398cae1a727c6c6490cb52b1632c85c68ca711043294ac18266104255dc1910855291604d86330d6924060558f8c8e972b144808abb0e9629141cf8ac1034e11a22d8c5b103ca0aaa7fbc03f1eba009255dc74b08ae2b0455d8ac495933d740394abb948a0e7c4804ab59f7e3e92556c5a71fed2a56181838493eb3fa40ad498f833a03a481c8be68e9727d44808ac5033629141cf839d15822a540d48f730c36121c2428455089209dc1fc842f15922aec556898f156a03a47f0810f0e961b9a823c03f208b178c0805019827e11340b84fa9892a128c2b64f6f8dba1bf27aac6e50df529167aa80ab148a2b147aa81a512023dbc56484590c322b0430a901b1e8610bc8194f6f9eaa06947b78ac10c363ea2802c19f1fb301ac0624fd78166030a7aac9f5158a29147aa8ac90c323f5c8028ac09faf240430a901b1e86142c80c4f55920229140588ac513ea066c3068fd720362a5480e8ac10c3606a42438f55090a0fe44c78449155a2ad40358abb1fc23f640625043a0160b9a22cc61708b1410609c813b004940fe0868128a07b04fc0b8503b80de3f4281ccfc7025540de260856ca06b17ec30085de8e2b18cc38a50338156142c7c681710bbe04ec2d281e703e13dbe5628901148a18540d28f6f2063406c7a1502f8b0218221bbc51b06ed40b62a28608a057146c0fb5029834a3e32813c70108f5409601a809ea047015403a502189de079a7b7c42f08663dbc0b8501f8b4e112c2ef4f298162145479441df8566077a80ec4410c1e11e280dc6ff0e3a3d2280cc42f086a177c2d38abaa02f130433e46bd8d7a1bfa80ac06d0189404e3198662a0233f94296500f834601b4806c47b1f8e04a2805c66d0d694026785847a8e9f02dc1bc457d8b6610b214dc0e90249077e2ce8131057e1104307819d08c21be437d869b1eae1c9c14d829902ba057c2e485c70e9e020426e8537019613ec38686770d0e12440ef82010afa1464383474b8c92049232cc6590e95401e0298f4ea00b06a47f35003821e04a2800cfe902453ffe09f842a9ffb13441884ffb826610ec209c59b08253fe635387489fef0d142154ff5896a06ec7a084fe9fe7069c7d44ff1868a05242d9842a9fc703a40ae46ed85fe0e2430283f48a63048c32786ec8a5714c42f4852a88b311647f14fef8e021a127f6c63901893fae7f2852e9fd33d5c3234fe788aa12127f2cfdb08f53f8e0d384849fc304cc2cd8fdf874e10427eec5130a5d3f6e38087209fb318f43764fd780de291456280b10c1a0e747a48fd59e4a03127e9c51b03f13f460628f250a5d3f3e35c86b09f9b166c2084fcb8e4e1d327dfc7270df53eee7a18fab9e1603127d4c45709093e461b58365068a11727bdc7070df13dbe09f8aba9ebb013c02881969eab10bc2424f4b80121982063c39f018e3d0a79dc1870e153ca6061852d1e4b18f43914f2185fe0fd23acc60f0eaf11047d2475581c2152c10c47538016005c081474f8b8e12c42e4474588c23c92357c2cf0d5d1d0e2bc8fbe8e7f09fc7aa473d88c63eaa23bc61308ed1cd60188f20820b0a04082472d88c63eea314c0850c511c7e1618f9088d311a47b74703859e3dea37bc2cf1eb91bae2318f4a8d5300dc794434389723cea0fbc2c303ed07860d781e083bf06bc0ef42d385a60d0a23cc46108f1098e160826283f30b0c0fc41f3858607ca19fc2d3067d097e160825e83eb0b0c0fa42038362080a172c2cf05c90b8616782e085d30b3c17443af85aa0eba17bc2d105ed0be616882f885fb0b4417e43ad85aa0eb21d8c2d50761103e231840e8827118c209437788ce0dda206c46308191976354865c8d331aa434c46758d5219d2327c6a90c9d18f6354863c830f1c0c0c346d78e061b5a32bc7030cad1b2638186c88d4f1c0c375463b8e0618ea326c7030c991a9635386a48cdb1a9c33646338d4e18ca346c6a70d19002637b80088de71bdc37946318dee18c2368c6f70da11c7638f871c8d7b1c7c35e46838e3e1a0a339c71f0ce51b5639a86d48dbb1cd436e47278e8a1d0a372c7450dc91b4e3a286d28d1f1d1434747078e9e1c1a313c74f0c4d1b8e3a786e28db31d3c36c46c78e9e1b1a34dc74f0d351a463a786908e2f1c5c39346a18e2e1a82378c72d0de11b0e39686c28c5f1cb431746cb8e7e1b2a248c73d0921187639e861c8bef1d542fb47518eb217da3a6c7510bed1c2e3ab85f68e131d4c2fb47078e9a) (ReplayFast.packedGroup 6 0x1652808c6152021463e17f85209f1b3e34092518d8af6043478e518b9e3204a28c4c14902820efa8c3c1291e3216428c2c11d04e5460e3088104a1131ccc2c64dd78792375a07fc0ff211146060c583f498371a441314bed97da2ff41168c1aa2ff0e9c774412b8b2e1ce43268127825605e4093517d82fa05728bdc3a507b5194e307865295432a8447f8395157d45e68bc917b115209ec455517b85020a1c477517992221d2c13c88bca2ef45dc3a58a85050226328bbd177050e09ec4cc517795de09e44ea51758eaa09d28b1c05107ed40fe02d91629e3715ec78d903e98172fb460551738ab603ac69051298aae44a28b8c57b219d0926075855b049145be30585570b2145b6006801500f145ae2bd810d1e7545a6029805104e9459e30981a108f545962cd8706a2c709ac0e546bd8d7a11ea015c02b180545860758124a213035410b40a1a21211ea04ec57b0b29000605080010139457e5f7847aa2bb3e742ca471b8e661c6a8adc0f3000e027a100c0cb0401456600b821aa25f0b54897467b8a7219ea245c22909151abe25986aea2af16048ab4f5588623d52867c60b219d439e01490e6a10f067484350598c1e416281fc19f207d403e1cd900e8ca70ac432947b5833a1ed2785c1a31e1542562598f14a10310d48404fe188723f8239ec4390e7911de23084769e8f0b0c7a3508f8c260412698c4bb1a611a2e01d868aa03b160484a50198566423a7c0c1a720312ab60ce901c88df113c55642cf859e3e02235c46b08dd34c601d82e49a5334c464e83d51a51426e25d83d12135455e25484a70232009418383f4a2ab0d2405c8384a2a701541928e7aa0af162482b4b478a8209342b64b098af609821c6c38d1611120609f8428871f069c240438d871a0e3c1c8839d168d0e3e1c6892f071e253a1c6c39b07320e34498515188a20efa8a7c4c9061d39e673c8ccb044e32c273cc23f04523512618ce79186230aa73cd14f1cf23a328a7c31d06323aca73cc31b1cf130c661c831718614536125816e8f6b10d47d247b38f661ed425646f18de21b328a5c46108ca2dd24b4c96901d6287a610cc07182e089c610514994f202c44a851478a3a12b28a2c449068a41342428189031a10ac30183869e1702c41cf8f0b1e850de605983970a260de28a1c5410acd15c609882af0c26067421a8fa50dfa1be437d87330d363d5c2cb8571046205728a0c1a505953d563968f5508e944fe3099074840314dc100513d849a085a877d0ef143544ee36c872ea27300f489a5137966a2d841ca893ca26b014c03950e184ca085c00b90e0a267032c1005131808a19f2063c1a3018d44968928a3aa25f033c29c8662a25b055c04f512b88822d62894c55b16d1449e13281c2a24b2e1421a8b88a247087403e512186de443a86dc2af21b5447e01f8f9f020144763228128a2373e340915119872a02cc804511781aa086288ac61508ea3f6c2965113812e0d8a888c58d1f3b1ccc3844bd59f3a2f52887c04d098e0be2886c1a10c26442e7d2910997de1652883c14d00f944161448f1ea20718943585101812613c41a650ff8a82086287ec015069943ee2a0856ea05702dc81550f9833a43de8798478a1eb18541cf8f4321e73f6c29750f181ae0eea186c0550619172e30785caa1df28842198a18a1db16cc0a482aa9ffb01747fe50cf88c210f42aa847717de1642600c083219d2fb65f6822f04622faa5f6cbed048a3002858c08309b642c2875c5a708491aa60d586a8a1d312747a750e7817e0282872c0830135438e09f842c867f020c26d833ea1c309940e550df8b52176a86bc265042d41e62c4907897cb020c26d8f11067d1a2e019802d17c919ee06782270406435c798448b806e0a4406581e10cf619dc34586650406122c79850dd882a3d9a86dc2b30ac1436625d803b1e61435e3438664830f061c38550d5800e080a869c4bb213700ec84d468d89ba13fa331c2030d1a198a34fc2030d0e1a7a868c4950946159a31fc63f0d620ba2389d0d10e2613fa868c6b31e11433e203834089f73d0427d46e18cba1b8484250cd8d820cfa865c53f1f25432625181e68d771aec33050c78d26196a862c0cf0c39430e06a821aa183043c83a90bf9e32049285ec4bd0bb2159a85dc00b002e040285cc081013542de278809303cd409e36f870a8d2f137c19f4623a04e1a5a0c3c467016e061a310c6230c411b46368866aa16b00540e542f186460bc2859c4b51e623d0478a509b85d2426c35a50b18cca19ac33386b70c621c3c19f809b072e13ea857c3e700aa0c422afc6690e2e157a856c53f0acd42ae070854b043542a633586310135429e040809e9f1313747c450a58c5e199a780c16b1e01428e2ec856aa1431304178509f87ce3e6284ec0d70201426e3368f30a13314fc7b3509780a6070a82dc2bf0b3a1c1a585c18d0322416a584cb0b212e2c241cb8922a12f0e7c1c9891c96172494585839516452a1e4f38a9705662a1a84ac3b707ed40b62a4902ca12716742e44377816e0dda848c1490b6610a282ac60f20a93f9e30b8fe6a11f04c42ce829888d306a4234508d8c1e10cc23c4fd783460e547eb508b83460e6c23d50898afe044c13150878882057a842c10f0af20f8a841c1fb0a9e0962293c6fd0dfe1ccc38e85950be6149a840c43b0872))) (q (q (ReplayFast.packedGroup 6 0x15dc2ba877f0f0216dc0de928d0b261cbc39d87371eb619d438e81f503ae14a40ee81b91e794a362ad8938a2eb047482b8f27038e45d2945c61122b947860c2817b0bea478449c46c9843a0a3207ac5a7051222da078c6c90d09000e07a800301e143e630a90f89bef03340658df6a4ff0b6493f528996fa2e2421d8a32a50f10fc2188a2c8e8710c43a1500b89d6402a620c4bb1881495627a9254a32b169c8ca51d78b06475a8cfc281233d1d3e28d874e88a7169c22951858b12461280ec1172039198e0d88662a0770e7481d503388b640ca942d2831c81458e02a9162a4a349448cc52839b2a4a060e68dbaa4ff1324256527d801e005c03c527ba43207c293cc1b503e149de43f8889074e21ca8edd1db1e4d49d6339864aa3070bfc82b4fc182a2277a777c1bf230527e60298bfc8853180c30283f7031e10a24efc9f9037e277a6c8cc8b02a233d268ccd911a323bbc1e58d249a330f241ea8d189b2333d47e08ea8995f32bc6c88cb6995f0f241ea8cae8c5b1b2c3165273a4d22f8c7538151196a073c65e5271988e36640e78dbca4c3132c0e25043a0f20ffa805c4cb0a4136fe6df8d9b039e312a75dc3191d751a5e04286969e970044930467b852219ea753cc6f039e31c271ec04d1e9532e665c81cf24cd38ae86c84bb0076410a66bc4b71b39334e6698cdf0792335a698d0d9201634c2711c25b249609526d3c25b04ca0962697cd2f1812307c0e68c0e9a5f369c0e881d31a5d369e6ab81cf1b4d31062598d9a985312d425d8ea697fb132c7a74bf597ea0f541e58e3c97eb38ac1e68e2297e330a45f88bf507922ff2614cc2907aa0f2c6204c29985a0f346144d9187963642937c5370ac149b61fb83fea4d714d42b05269984a359c0e78daaa4cf36747e08cb4a4cb35ac65383cd1ae9498e1d380e91a11498601081b724bf03f412c50f78c2a43da92ed25d1871368669d81cf1b4149766c281cf1b69492660992491bb5496e6128e51063a39727a8c37b1ea149661fb922f8a9648ba92bc03717e149562598d72a4a7180c2fe85dea4a31854879524f850247e2303c60701b60eea926cd17079233ca7edcfdb0a55492e06a80fca4930c746ea471b8e3614a2923c34507091966196921d06650f862bc83e086570b6416b832a8b9319642e4518f8992463a35ec60709d6079c35e808b032d2c26584817d053149162aa843d20a9490e3aa9078a317043c8c59074a02715d42bb90129fc7110c7f147578c161d5a920c03f01a603f291fc2ff07ed48f618383f6a4771a0c34a4b03856a2c0a91cd1fb23ba15b291bc23f1a25379e6688de7045a353291ac50b1ed948ce28384aca4630bfc83c40a18c2615e4050522f81c20efa2dcc7070b721632907c205241e0aa28c0d1810a0148b601e8074a457155c2ad8940a4530624242430b8616017a913c6030bfa176a484c5791211471e3018605238d2ad62208ab48d7b023c90c431f8d7a0c7a912ce07044e3622911cd611bd608bc72f522181ae03f290fc3e70659487617f83fea437150410b4ae78af215ec573521989d6079a90bc435087e2c428eec493242d470e2ad91c3137d0fd68ee83f4a42f125429052158016003405e52139fb6465a908c96501da262a907c18f04e1476e08e91db04e9483600e80fca3ff0a048ff51fda3fa19127c5c5570c263e2a905c43502661d12904c2dd21222232843c2811479302e2208c0b210d481e0d19170a40b1c6c2c95203821e15e414391e0a40315e408790bfa17e16528ffc60b033203a42aa91f88537066414d4fcb8b363f2a7dec0e91f7947f60998626a3f7127c2518520a3f304342bd91bca2fb183c073844122f947de37e8fa4a37f110c8df51f5821a474a8f6c60b033a47b27bac131055e3dd27e3cfc71f4947ce0d090cea3e3081415451ef97de164a8f6c2b523d945f60cc8fa50dfa1bec3248f5722fa04928f6c4410aae3e2e7c58fa49fc311947f0859b0e9b1b943a651eb888640e680c82b3026240e28a3c51f228d47a610582a8a3cf182c2aa8590a3cb10fc07484751f8e048a8f1c6070bc603f28f0c0eb0ab646f28efc04301f9477616e82d907dd476e0db82dd0a9612b28ecc2df06c9475e1048270a3ab090c6cb51d3834203a47e48be6a3a335dc18c8d708bcf03ac2f351cf81d618442f3c55b02550fd608c83f48b2f14fc2b645938b2e179c2c951cd889e10aa8e5c1bf19713e2e37e86fb0e661c9c2c885ed1f1547265968b190ab62a5a8e3c42d031e0fda79fcf3f20ed471607580e913b1470e2aa8557130947062cd8133237f171c32cc65902b9424e2ae874a956b2ad484947518b761d427ffc3a71da9114e2298ffea37b42fc2c851bb8c2611ea8dcc6fd0daa0f6a8dbc01d002e02f28dac2051e6546ce08e82749fcf06a47f34105837e04122e5cab50b9546c608983e29eb346c47ac89f2a363039c0748aaa9eb303ac50e4c0b9eb23e925f6cbed181546be02a8384a35b18548d1496981ce25a28d5c60f087a3e928d4c3a707c5469e1c981a1202146960868281231602728d1c10d201946861028f96a33f0434584519d885610940a18f928c47184c311519b8af20f92311c1a10c45466630a847aa32f18542394fe983323fa40924c1b983619128cac44b0855464e34982628c47188c83f4f879f0e310a8c8c57b0502) (ReplayFast.packedGroup 6 0x2d2423383f90c8e2cda379c105068a018c5ee846917b2119c2308b330aaa0f3c3798b4a95bb17d40bd81850bd642fa082c06308d20412379cbb906a21782378cbbf062e2ee2082c46308c204145ac412380e2048a082c46308c22dfc0318bdd0aaa04145c0464797b20f3c1e983ad97722e7c1a5c0470cf9018e5ee846308ca1184031834b16da11545a88b710aaa2dba1a5c46708ca118422483451675048e1448adc811b2cbc59e8555167d01d618a8321064a2e5c5dc8bcd005e12dc378406380c60d3c5dc40638de62f74231806307f2115437a8317177e118c5ee86f300c60fe4046807508aa1bd418e845707ce048c32383ac82470f541e48b9b24822e4a031c6f317ba12dc233846308ca11844e48123063a1bdc58d86ab128e0bbc30f80631f9d048e23184610de627240468075031e2f740bd81850bd60d2c06f8b59077e0f54091864d0e722dfc2ad8add23222ae413b91d715d10d2e379834b011a01d4048834d0322063c590408d8de6119c23184610316063423f8b41011a2c8635c838905de100a56ec5f502f606142f58f1c8d7318141bd83f6811b1bcc233846308c211fc5a0818d07ce0e245ee83550c0617f4231846108fe2d645bf85550bb62e0203ac6f30696117c35c83e900ea0d34046819680eb1bcc35c922f07d22f74231845f02f60614230819706fe02ec03a8b5907aa27245bf855517022b740928af784ee0a047998ae895bb17d42f5864d0e72165450cc2771f2901d61f3846308be0fe423e845525160efc00780750dea0c5c18e8b908deb2c445908555163d1ae61d686f317ba191c1e48bcc8d630fb41be81968c8f039421785f508c606040bd81850bd611845ac83f908ae115458889b700fa2d7450c8b5f063a048c323864d1eae1ce40ae91910b2a0acc56e8277236a2bda1d6cbdd179a2e7c1e483ad0d721ac478446f397ba1bd43794a05863a2e5a37ac41508ce11841aa8449089e0d145998b4b07922f3c2df8bac8de72f742338461069e0d54224844f068a2eec94f8b4a89fb004401080fc895f0034906434b86962f74233846308c20d1c5a0845516622d0c2aa8b44888b118c2328b5086870c9485742f780660d0a169c46708c6021426f82d285df119c231846508c22db417f8b40800b2f7495084bf05ee2f6c5e98ba1092e12bc233846505de1bd41a9834f17322f6401984450b7a2f3450286650cd6199c30f86310de61c3c94e84ff09fa0f4c246839d173e026c84f800505fa2efa502c6a903762e7c10e909c8deb2f0c26d8baf06751bbe02a929a888f005c07e42f7a5422f747888ba1173200cc25f8bdb095e119c231846508c20bac1778a05029a4a9c5ec85bd088e1bbc37a861f0c66027c8738005172e0bdc8118bbea54f118c230845108ae2c6a502cb9900662f6c502834f178642c40dd86a9043a01f45cf4a0597322f6c233846317b20d9c2228bcd254e28141a28a08a54f054c9108b9e9e234a8425f8bdb095e2f741ad835317b22f0c2de8f10975f1adc3868f61175d4a96125807ca54700340394f118676136c78852a18a12130a94cc3f9090d2e9e233846325310cf62338463082a2f0c37b86ab0d6e0cec19e8bdb010602140f6cb9903da2e9a94ec46308c24a727e7c2f7177d1bc61e482e71f9e0eb623184650a6a0eb2222c46308ca14d41e284450de20eb2222c46308c216f41e2844481130224012529f8b7e2eaa94ec5bd08890cee233846309b60cea94dc32300f14a66041833ca52f116c082434189b60d027b7d1991ede0f9223cc61508f103c605b80f0953f0e7c1cb8a9ea52b06fc04e81d7252719d439d5105833e01ac882528f80ba4a3a8e8d1d118114a464c0806b11e54a3e268830ea51b01c403788a8a39347248498a8f0aae2c5a409c81310ee228c2ad88249027424c43a85571025424e2aa9092a517151c2a18608a4b31604304854707ed48ce29e853b0c1147862cd84370b89414e307843d0aba167482984729fa702dc7e9519b837e1c7a8bac5032465439628983970a593c862bc85948d7f0bfc790819507110cfe87286bf067d445e087919aa0bb3f947a4503b833e4172546c615151919fe30880b11e9219fc7a34feb8c220e7c54686fd0dfe1ccc38e858d1e4717cc2974a8d83460e7c23d49438a2a02c481d44e589ca0d32266c4cd0c1124b61ce8397151924669028780871f115c1c7490b8a2a1e06308852e81e3146c1bb80f103f11dfe79180ee83bb3a8c1e38e94837314fc1dc41058a16178207ac5a7129603d42d388e50b52246415f85990c02252428a88b7037223ec082894708c24a2c2bc857b1286242c145811d230a3ccc0e39258820b18447b9828b020a242a0dcc5a701ea252445b861111ca14542d48919057e16648f081b903ba250c2bc87070e5e4a342c841dd8b4e16a42d186011ee60772364c61107323faa0eec8b7128e068410e86111272156c07591f91216047479991170eaa0fdc0ee8cd48373169c07a89490c2222dc8f0821d11ca14542d48919057e166430086c9251615e44a191750372251c1fc8939124201c48e741b98b3216a42d388e51292145430880f50d92246415f88b723c24a2c2bc8943023a087430081a1037209d43aa83f71fd607761c98399125a0bfc49041b98b4e03d44a488b70b52166447285150c22246415f91e12516)) (q (ReplayFast.packedGroup 6 0x18c23284610d622ddc18d80050a9e17d42f885eb085e0ed427a85c521121d1a1dac06308ca11843588b7708c62db4002854f0be206040bd851d09822dcc217834508a20d9451280970d860acc57e81490afa0ef41da46c3a0923e0a28ec0050d62018c232846116ee118c5b6854f0be206040bd85eb0ace14fc1a284510afa289457e82b30a3a270a358c46308c211940318b6d000a113c231846108ca2db42d38345233a14fc213464782920ed62d982a88637018c18d914a86ff0114180867c8637018c2318465228a2dba031c46300c606341bf831b067614041fc86f08677118c2308b7e86371184231837f06360cec58d82ff128e00142a785f508c605ec0c285eb08c227243238ae905020ed2323c54f20f248bc79982770769112e2a784c1065a018435889c88677118c230837f07620c6e031818d000a121419d831b09820d3c22a90ad07f90c6e19d8063031a14041fc837f08960c6c323831700f62e42323c07b171d0c6e18e831b1769112e002854f0bea118c0bd81850bd6268c490844b076b01ac8c3433b80c60634280848507f20dfc05d800508be0e041be83eb2466182485e85cf0ace130419d8365245a28145dc437f86fe0d141c182ff228a191a1bfc60500c606541c083f7076a001429f82dd06fe2aec05d80b9032242f423785af0ace009426082d381520d92031c06305a60bfc92346b18512461a169cbd305a6100a2d7c49b0952159a28ec443158a3f8a169d14500c71ac45e9800505a6018c1c383850a3a0b641f382ff0b5e1b3436146f192962c7a366c4c10cfa004425646c38d860cee231833a8d872ee45e6831d07960f0c5cb8b9f17b200fc23f8ff323c516be231846116360ec65be839d128d018e1698bd3000a153c2fa846302f606142f5846105b6018c1fc82ff0762220c5bf89c9071248bc8a384c1065a018457b918680c70b4c3588bd3000a118c23080630b5e0f9c378833b163516be00282d30d62018c23186470b5e0cee4d1844b08c62c7c002854f0bea05ec0c285eb06751ac628f8309071116be2d78bb917a60e24323845f063a2f345cb83cb07862e7c5ec803f08fe1ac42f186bf82c603f2323c40317a50b4e5e980050a9e17d423185eb08c214fc0f683b108c217ac0c2817b08c617d400282d30806001422f846924660d3c2d7c37b0de10ec61fc82ff13922dfc83c8a7316fa2ba414085910e5e3d6c3488f4485a715042a78b1b13462c7c169833ba37a03a47f98a0885a709dc1408f33159d07b6002853f0a8214cc231846517862ea45e680cf07621b34361833b05a62e9c0f68bda80c70b6c260867d0022018a2d5c5fd0bf61afa229c14300490eb60c8837d08590bbe1f883ef032a18141c4408d85023c6a03ac5ab162100160028bd280c70d1c256400597ba119c231846508c2018c04689cd00ea2db45a0800507ce0e0c2fe860316fe15545c0850b0bb50016031808d08ce118c2308075168211945b689cd000a2f741fe82ef179a0f241e683ac87fb0e0c1c28605067b06541fb407580c62f7422983fd067a01d41c183850c060644216433d88a6018c19e838300c6114c19e8abb089e16ba19ec3fd062a27345ee8321064a2ee45cb84b7079e0cf45ec45af88a62734046800517ba119423085af16ee15548a545af85ba0ecc8a388930aaa225a1fec453011a018c002846508c20ff42d782dd10b6191c5bb88971661191e4e6800517ba113c323485b88ca11841c3838303220f9c2378b768b5f114c031808d07fa109c23085af089e2c9a2d7c06308a602341fe842708c216bc1ce844f12a516be0318453011a0ff42138461089e2e221fec08d07fa018c59f857d000a02344e6845315ba118437982d912362c84008885b109219f43dd85af08a21f9a48dc06308a62cfc37983eb05b215f44e6808d000a05ec230860321c6246c42d8a0b15e6451c2a689a503f603a48f5491b800a02344e6845300c62b742178b3f0afa1bcc16c83eb0c06438c57f839d12352bfe301817b08c2223c57f8a33228e2cbc4e7491b8c0605ec230878511a2246c8a388b9165f15340748b2e967f0014031808d08a6118416e83fd07ce0ecc1c1914710b61e141ce888e95bb109c55d83e707f92aee1c183850c062aea213c425084e180c8254453939a02345ee846708c2114c5a58555169116be22180e90b5d286685881ba8afb05242be45af830205ec0c282b302ba16bc8004453811a2734031844f08c2119c2298a110b4e10ac0c4846108ce26bc0748b4914322b7259ec44f08492cee231846116b127360028063011a273459d846116262d841ce893a9677119c2318461166621bc5ac887105fe2c848e38b318766451a4e6c08d0deb11942308b528b5f0c745d5408d8b5e2f742318465011a2dbc22289c10aaa2dc422c8617144603a456e844b84ee3dc2046c5af00c62f74225914508ce1194046444b8c2e112a2d7cbdd000a0fe42d78b3108c6191c22486f5139a252e5c1839d129527365ee84630aaa048c4e64b3188aa191a225c44b24524652597c1fb20712c861c1838707ce0c240c8810508591bce8e383828b5f0fe423184690b5e112458845af88d2118c2248b5d024626da2d5c939073a2d6a082c5ab0b5e12b2031c063020a0d1423286f308ce11842348b3a8de71bcc082834500c600145ee846708c2) (ReplayFast.packedGroup 6 0x3b125eec2d705ba2f6e65d8ea11a420f2c7744bd9907a41e44404bd385820b0c3fb40c38346030a522c2d705b6115c0558362944b29145124bcf8c2202cc1cb85131fa11ee613681ca8f5b1ee42be87ac90b30b6c16e883f0afa21625e6c2d905ba04340878bcb906a41e443e47738ee641e43be4bc383120b2a3afd1670ebd2efe349907e97772eec44a861511392eee308861311212ee66df8bb7a4e2170c9344bb5834a3e525d9c8a110a6219c44688a30f9620f42898611057e04dc23380b30b42067c8b54bb18faa41e43f04baf8c2244125d6c2db05ba43aa5d5c51320212ea65d48443088221c25d4c7dd087a1fa25d3c0ed0aba46fa226c44d17312cf616d82dd0b4e2cf25d0c451173105be0c7818b02dd2e7e7738e9b07923bca5cec2d705ba3b9c74d83cb1a392e6e0558368973304fc8284b9797221f725c9c619034a2e4a5cac2d905ba04340878b8e972745348a04b9181560b5c16d8362971f20b483c886896e709046a24b71827203dc0b74b6f96de09045124b6f96de32dc1158ca096df08a41218d4a8baf175c2e8860896db3a2c76e83d51a152d4e68983cb1da9138627084e30c112d46086828120ed2d26182858923b52d161cf88ce968708ec1198e6a9683142428284ac967f3d644b380ed131926564ca8cb0967735b46c583cb19612ce629f83be949330a46208d7084f309e45244b318b120a32597c61921bd2c8601a82e4963f32d41148d48962300e417241e1852243540f04b09872a26c2583c289021e3cfc88b4aff88b60daa57ec6150732417257bc1a323752bce2c491b295d310549174919873a2462572c2a9216d2b7694583be959f14fc562c415077d29161178241048a331a512ca25045a08fc6f84a2599ce089c6674a23821a431c8cf4a19a4863cca4e6c0ab02e126f6041912c88db11b481749b7a0ce0aa42d6856e935b3c8c2ca49959b260f4c6cb49639f4a0f74369c6d30df5248649089bc928707442ca4921937624844df8fe7116626e43798972924322cc3058943130a24844dc8f7304ee0a2c4dd8973132a02c42bd8f470d021ccc2ca4921937624844b184410c1622cc1cf89ac936b16b48f449439242258c14289cd1242258c15a85b7043a15ac8e18bb317620a1430588b3033626ec4b989430a2a2684243846907f211242c989b5136e1cbc2bc9164940b16a47b6425f8a2a06fc12f81f4939b26f48f689b89383124c7e249ad9e86406c4b94921924226f234cc6990e45268e1cf8fdb1e852486490894b8c363fca490c8b3124226e2213c2b1084d24860d181a513760e7c48d89bf0c1625cc28a901b21ea4234055842f207a26da48dc1a50c3240ca42dc54f0bb91d1e22d85e084bf48ec12f469580d606fc83f81d90ce61a5237ac28b23091bce28a86f18c2a2a341cf90f28ddb105c1dc45eb896a17aa372cbf519a51b6e14182890e951b3691790788d870e9c84244e586c613941b545f5a45e426412a45f1806a3d922f5c0331431172e820816c8b8f00c40a8809e835f06bc040861c890306b471e445f802a4a8a229ca450ded112e30785ca884f09ec0fe857b0b3a109c397916e884f1a4434d8b08876b11040ce9054876304fc0d3844d02dd0eb621b872c867b10e456041238dca1b6a031d1fd02490016233833d00c6118c5e9800508ca2ce41fc8b071686048c4d6433d800a0bc6224846882f702ac1b5400588c2119c03182f1142205ec0024185828e114a044c03d011105ee23084670a9e17d40bd81850bd62ccc5a489af01d20a248de42f180c6119c231846116821144178433b8cfa011c0b942f181561184233806308c62d040f6c13f034a05c20c0d0490b8d018e0318bd280eb28cc1ce88d080c70bc403a80630bfa17e41a2838303da0f9c1ff4075830201d403180050bea118c0bd81850bd6119423082f116da0cec58d82ff089618642b3433b85e2118c23083b085e3186c031418180c6186c19d407580c6186c19e80050a7e12a4253849700c617f42fd846308ca11845b6818105fe2c6c03a83f3031e062c0ca811713920e1c1a483ad08c6117c2308b5917962e541788ff7176e0f2c5ce43ad88c61184036894680eb118419e846300c617ec2fe80050a7e11945b6807503010cf603185f90bfa001429f834503db0e0c1d6838683030cf41c4407585fe100a031c18103da01d4031846308c20d145ac431b81ce2aa20c0c31b00ea018c230842709022f4c4378181228e0d14590418188c201d403183b5084e2d841a28005097a1304217854f0be206040bd846108a2113c1b28a1b16ca025c36182b315f207a4876448185ba0b6c16c86f2884f01d40318b3a876b01d4031846308c22d6418d8345084e2aec1f38bd2863701d403186f480eb0c6c0318463076a0fe48a28074876b14040c5818d0dda0ed40318463228a2c421dad145062a018c23180748637018c2318465228a2d42031c0631fce0ed2031c3b51fe60ed40318481076a451418d46b184ee3dca18dc005063615ac1da806308c611945b889c123fe2b9428ec28b1ee512062318465228a288a1dac063000a118c232846116da1ac41da851d144a12042b384c1097a0d141b044818a7a14fc240451d88ca11845bb844308ca11842318b6d0be206040bd8b7316ee153c1a28ff1084e2bf429f82b30ace1b0c2609112876b)))) (q (q (ReplayFast.packedGroup 6 0xb6c16e85990b42438c446415d894e126414d8567051e057c011801b003e129416b84a105ba04c44038877105a1d3444c8613033a3e9437c86fb1eae21d40f3880f0bfe086c41e81cb0526057407291ca85270b5c16e82970526370c6e383c91b8917fe403829b101e057c3a68899033a184c43b882d1f4a1be443a859905b60b742d0888d085a06440c486fb1eae3dd44128f5b051621e414b82cb0bfe40ac4334879900e0a6c0af88770e9a22640988fbd0f9521d6309846118420afc383880f10d31454450474d82be0a6c40388690e9a1844450486985b60b742cc85a1111a1124212474d82be0afc14d880710ee20b461082d905b60b744348867228a203c45083fd10f2223428a874d110121a614d880711420a6c403879508ce057c14d880718420afc2898131033602cc79d8c330f9520b616d82dd085e10e421f888d105a2262403c14d05b60b74403842f175210ec221886d105b414421281890bf21212403c8070f62201c19e815f0c16167409882bf03322e543ff882d10ba1d14432c0b10ef51d1616c82db05ba1d14438914507fa0e0c43c850d1e7520b62338186900f0acc0af814d094e126414d856700460b5c00982dd0aaa03f4729480387fa219a14dcb3d053520062bc874d8e9a1cb23c6c61101191de616b82db0a162e6a19ec15f05b20b743bc429b8536088616b82db08aa088214dc15f05b20b6c16e8bbb053621cc44888890e8621fc19e88070a360ff4432433d85b20b743a1887f20f220e42bd85a108c210c415f87070df211dc0d1878c85370a6c44288030de61e0a14dcbbb057e057c16c82dd08c616844008bcb10e2215c383870b0e321a9c416829b106a41e443e83a706790a6e2318bbb10ae057c5e587070e32191443888690f7a0a04086829a867b0cf4434c85510c60b5c16d83610f0e13d48724851874e46c2416c2d705b20b6c16e850b07fa0d8443e842f0e5920065dd88010ebd1de62bc857b171d1d9e22d8b908ebf168423182bf02be0b6416d82dd0ef61d0c3be87730af61d9c38386f90ebe0e4c1fe87788ecf14543b34801826e168423182bf02be068c1cf8a8d0df220042bc8f5510a1200654686f908c6057c16c82dd100221a483c882d0af6214638385150ffd200654686f908c610c442888750af61c1c28a880090eb21d487a4851951a1c1437c81a305b20b7442888750e0e15cc1fb81070cba02c460e48758a2a3072428ca8d0df215ec38385130a2a0b6416d82dd07fa1fea3f8c5130a36201a3c8c2d905ba15e42bd8c0682bf21d40af8895113a30a43f8888b0f2210c487a47f190a22e843f8485182be225459e88a305ba0b6c2be885117760b5c0ce82b302622ad460584f5191d202e1b7880a991f025c1b24c3d85ae0b7474483d51da920fe68983c919d920ee1e483171a25202e16b82d919fa0f2467447c785b20b6c16e8d011a120dbc67c465187aa323c0b58d008b9303f4689415f99a620fc224888b02661154451859b187a129c24c856708ae10bc16b82db0f22066c0af8365039211fc23e84f510ea0b2c32885c901d21f1a328c80b10ea008c16b801305ba0ad4328415f99a620fc3c8819b08aa228c25384990ace115c43a802305ae004c16e81c908fe11f4405815f056a0b2c328c74b051636b407e91cb1075057e6698097107e1124445813308aa228c2cd8c3d085e21d416b815f030219443718e5107920cf2669c2d705b60d840f78362999f184c3da4ccb8332067c3b14c2185b20b742bc8c20973b0b6c16e870720b6166c5ce4cc7894e126425284a105b20b742bc857b0f6641e43d54cbb83463eaa620c3991e912f2e16c82dd0af215ec5e54c3d8c1a182c44e487988ca118c43c4805816220123d6c2db05ba1eb212bc28b040a095a42fc2b31f8520ae16c82dd105641e442f477385b20b743b94c3385b20b74087810d17b130be30982d905ba164489f8c218af62f6260ec2d905ba1fdc83c880097630b6416e85790af62ec20c3c51b030d305e0558172981b0b6416e90c123f2301e43c907910611a2629c868898030b0c4024bad83b607c25cec8850afa212a42bc5151009215622d87e8907f115c3f848298a2a21920c9c1930c11120e16b82dd09062e741e383d11d212046128810089070b5c16d82dd19e2340c68a8d1d080e0f0c2414689819e0a4410186891e591d6e09e82a48c3b18ac35b8c0089070b6c16e886d175a41445cc842510ee06242fc848317510eae74883c719e10cae120823f1a410886285836083933e8c026c2d705b23e1c02681c903fb310c6dd81cf1b290136621804d051639040e98d94809b013416b8e9c809b36541958811009a08841138e68809b0cac02681fd03a6073c72082651b7508861108023002604020fec4a70046004c10b81fd0202088616e8e0919960f2c42a41fd9022089c1168ce31022089c1178e6b105220440fe883f094e008c10b84a700461264009856f20ce040a026c32b1022129c011804d042e3082026cc070442307425d8c4106562044610832b05b20b7483c885705b630cc61e8c2f0eb6129c01182cd04ca0864606828f009a21641d583a705ce1aac30f861d0672443a110c2dd187a0cac40884a700460b641108c17042e086483c828f10ae21641d38854988300bc01d8c06985314544054bf585ae0b6c16e8e810792) (q (ReplayFast.packedGroup 6 0xa2460642578046004c07e84a70932159c00f815f094a12841d38881108a1f843d991ff199620bc8e08257056a205a3b9c3cb0046004c16c87728eef05741b8801f05b60b743bb477381fa33f2367c15d06e2007c16d82dd0eee057c367840705b21b8425384990ace0b7475b837306de0dc40ae87d105ba008c00980fd1a3600e40af860b05b23adc18b836f17a210bc00f82d705b611243be859b0ee61044371874123c213d47b283650d561adc34b81e91bbd1df63f280e90f591dce305800505b20b6c099859b0fb21e645d887e10706421428690268d9f0b6437084a70932159c16e8eb706e60dbc1b8801f02be0b6c42987f30afa223409986ce8dc30dc40af85550fe60b7416d801f10a615f44468133080e0f541e4802300261b3c07e87c68d9f1fcc00282d905b61f444338881070a203c3ca80ad0586066c3e58c330dc105761b88407094e12642b3802305ae004c16e86cf0ee60f0c0ae47738046004c16e8eeb07a203f468d46cf8046004c16e83cf07920f5407e8d168bff007c480884086e32e44203815f085e115c1b8855507920f5444c87cb18420b6416e81a1186611dc37e86490dba04941f1828117b10dc622b8373094e12642b3815f05b20b6c16e83711dd23adc1b783ff07be0ff43d7437188a2115c2038373094e12642b3815f07960dc43c183a70ef90dc622b842f05ae0b6416d836f178233f40b5836509ea0dc4442839311110dc61b8800508120e9c3678c211132184c7bd85fe8d9f001430591e10e821c1c2bd8bcb072a1dca203c4070f9e11443e7840702be1b3c2aa845711321e541cf88a08d9f129c24c856705ae0b7474c84070f9e0b6c16c86cf0f060e9c22b877d82be1df43d7c8671056218c3c887ae8efb0b6416d82dd07fa1df43ea887c8f070b6416d82dd10c2115c1fe88850f061f561cf92768f9f2e44203c373094e12642b3815f05ae0b6416d82dd0f9e1f543f684070aaa1fcc90484391d2639dc1d3836f10062202203c2d705ba3a9474c84070fca110c90447ed894e12642b3801f02be0b5c42988470aaa10dc75247d5894e12642b3801f02be0b5c16c82db05ba15f455d88531082155436747cf894e12642b3815f00460b5c00982dd0f9e3a642aa87f301fa1f2c0748cee8f9f007c16d82dd0f9e1dde22e857d10961ddc1cf884e8f9f0b5c25384990ace1f3c16d82d90d9e007c0af8023002611243e887ed074e1f9407e87d50f591fb616b84a70046126425284a100261f8407e87b30fab03a467b47d185b20b6c16e83df07fa20ac43387d923fe1eba3e7c373094e12642b3801f02be008c00982d905b60b742aa83cd10a615f444683a711020ff443380fd10150dce25384990ace007c0af802305ae004c16d82dd06e639fc7438555078a0f3442987cf19d615f444683a7110203f4328c2d905ba41e441e845711321f2c2ff81a118660a047e44373894e12642b382db05ba1f443288ec907861f3c22884a70932159c16e82db0ca23b241e187cf0fa2115c25384990ace0b6c32887d105ba3b241e187cf0796341c0b582d91d5e2f1476682d706ca13d4002815f05b20b6c16e83ff20f20ff43ea860b0fda2f2c442837310c51fb60af860b0fda1eac41881a123c23efc23b47ed82be182c002801f0af61e443d787ad06e70dcc7e591e08f2315ec3c847d591321f2c41e86130342493a328c7d1094e12642b3815f05b20b6c16e85550ab20f3c5fa83c90f9e3ab422b8651062e226459087cb07fe1aac1ef90790bfe187c41e86fd05f62efa3e8c02300260b6c16e87d107920f5407e8d008fa3129c24c85670046004c16d82dd1d920f2c07e8d068ca30b6c16e83c90ca11f3e16b82db05ba3a0c76383c91d9d1d7e30984728dcb0b5c16d82dd1cfa0f2475e45c985b63b0a14dce8f1daa0f2c2e4429385b20b744229079104d057607e8fb4803f007c5228023002603f40ae87cf0fba129c24c829b0ace006c16b84a105ba0a4c3ea81cb23950a4e0ae8799094e126414d85670fba0a4c0af82d705ba0a2c14486e485270a4c0af815d0fba155425384990536159c01182d700260b7408187d10562394a00fc01f02ba0a4c3f487dd0f9e1fb48318762803f1d7c5cc801f100e21c200fc75f02ba2e5c0af8293094e126414d8567051e008c00f84a50aaa10f43a6821b03ce384c6f282911cdd1e4614091f28ebf057c149860b0b3a0afc3af833d10e211843bd475f885e11440e4874d02be0a4c30582bf05b20b7440384610fe215cc2bd879107ee1fdc09b8107198e06847d286f90c4e20e4058875e8fe310bc3f884610aaa182c2ce82bf05ae0b6c38387410b8a13d43fdc0ab06c91fc616c82db05ba0ff43f888290ff5201e149815f0e9a167415f8885106a118c4488bcb0c16215c384873323ce0a043de43ad90a2048c1d6477b8ffe1dec4398a8d0a2a3dea3a6c2d905ba41e40e4c3ff03910a4e0ae829b02be0b6416e88770fe60a4c83c8881148a22643a18ba111190a4e0af82bf053621dc0ae87f3052620f43a68899089a2234403828f17661e52403c46318420b6416d82dd101e228443486110e161b7c42883fd11011d3614d815d0fe60a4c0af8c2110ee0afc16c82db08c2184c3a6888d086217fc37c87070a1a201c1c18866900f146c407474d853605745d087f28bff11dc0d087ca8527) (ReplayFast.packedGroup 6 0xa9c3ce81b3031e180413a87f50632203440491ff0ff9061e0a48186863306dc0da8d6e85eb06743ab42e78c0217ec5e182a8813b184c04e42dd8af6043432486930e6604948cf859105b7039484142d99e4244ec88b42d7964e282c21d8b1a859b0f441e58e3a855b2aa41cf88f680ef010403b429b898e1202149c02f0d5d088621c8443087e2e020d6cc811cb6054c6704187836e06d42d982ac82df12dc173415f80e22fea0aeccb917e104d618c8e2c80c715fc428404d86de35f2011c18b0595007e35b86968037183c7d24013835a0b7416d801f0afa013400d80630342057c309815d00261f745d881872215004e02681350026116c5cb4013803e04d4833816f02ba129c011849900260b6416e856d0202085c8218bdc82df007c09e813520ce116c5c9401f809a006c03181a102be184c0ae8135003e0b6416e88430fae088459e845b108e10c423b86fd0c921ccc14d812501ca120c1ff83df02de0a4c1fb857b0bf6180442d8590853704d412bc277176901360af80630c26006c09a801f009a210c5f38b3d0dfa211c36e822123a60a0436182928443006c00f810d021e0a4a026c2dd05b615f40af80630c26006c0d6804d04ae21b45ca87ff10ca482a026c15f00c6184c00d815d05ae0b644c78061009a07261968402835b006c144815e80c7006c0ae8135003e057c438884b18022f3459e88850f0e067c4028619035a018c13b8281050e0b2c41a881b031246820d6c15d026a1fa442a877880c7118c031401b826a1d9c09a8b3d02ba006c0c3886d0fba10d44384187830e10c421f87e4830f1fa421c8884803704d459e815d02be006c0c387bd0c2611dc5f381a30ec5061e0ae815f10da1f74667887080371bf4399815d02be129c0118499094a128400982d905ba061c3de86130f66331c07e90790f56006c13f859080371ec42a787ab00360b5c25082dd0396472c3d0418787be05740e4406381d2018a0aec221026b06b409a87f306e2061c0ae84a70932159c01182d700261f2c07e80e9107e1f1a09ac135035a291444c41ad830e007c0d682cd08860bd414d81ad059a061c2218a450fc90b3614d81ad030e057c2aa815d094e12642b382cc8537057c25384990ace05740c38555086e3b840af84a70932159c0ae81870aaa06b401182d700260b7422b829a835b06b40c3815f0aaa182c09a837108ce057425384990ace007c16c82db05ba212c6008bcb0afa22148f08eb50e822e741ba8ec285eb0b6c16e857d089a1f5a166c33d059a0fe476e42cd830e057425384990ace007c42c82cd00460b5c00982dd1dc23a3c76a8457079603f441d42cd85b23ad20d6c18702be1554305813506e2119c0ae84a70932159c16c82db059a06b46008bcb106a1ef414091e70e5e3b0c75a8375173906b60c3815f0aaa0b3400d84a103963dcc25384990ace05742e484db030e007c01182d700260b6416e8e8f1d6a3b547af8db7079606b42638d130202092c10e912f1c0d0b3616682d905ba41e419e42cd85b20b7483c818702be155409a815d094e12642b3801f05b6212c43e857d1ffe221209ac13508e21d3209ac15f02ba061c1b9843d0ebe1bf4399801f026a0b34413413582be05740c38373087a1d7c37e8733026a0b362bd827f23cd04d616e82db0afa20c425384990ace0bd40af861306e6061c0ae843d0ebe1bec39391e10b361be436386fd0daa1c04382837108ce006c16684a105b20b745e981cb0fee146c05b83770e9e1c2c19c83370ae615e42ba8577105e0fdc3d5810703421974205813507ae0f6c6dc84b3007212021b9c2f502be05740c382dd05b6007c429857d111a10c43af86fd0e6630bc25384990ace0b6413f883d20f23ffc44042f582be184c238837108ce061c0ae801f05ae0b6416d82dd0aaa156c2ac85531026214c610857d111a10c43af86fd0e021b74372833705ea20f4160885111020dcc1e484091cea0dd4385437385ba0b6c00f88530afa061c0ae84a70932159c0af8ed3187a194422e42f585ba0b6c429857d111a0b3416c9079040a22041d38eb107c6380417a81110cc50dc61b8818702ba129c24c8567003e057c16b82db05ba0dcc7478ed51dba0f0c1e58ee1107e101c30585ff1082218c2be875f10c2117437d816b0e4e0d9427a91e08bff0b6416d82dd07fa0ffa203c2d905b60b7442988670afa0ff444683a711010dce1b8818702ba007c0af82d905b60b742aa85590dca214c43388990afa0e0c446880f0f2a228428684311e16068c5f2911486e3061c0af82d905b60b7419e83fd0fa2069c22b85fe867b061c0ae801f02be008c00982db05ba0cf42aa885311021f2c2be8a45111a03f493187f2867b061c0ae84a70932159c01182d700260b747478ed507960f0c41f8ee108ae03f20c3c15d003e057c16d82dd067a210c43b857d0c1621b4231859b04ae1ffc43985151e25057600f815f05b60b74002815d067a210c43b857d0c1621b42cd818710e21dec12bc2c30ffd061e0ae8877000a29143ee82dd05b6007c421857d10da04cc21d859b02be182c19e87b1172a066412b885d0ffe0b0c0c3425783322e5416c82db070a1ffc05682c30e89057625384990ace057c1b9840706e2057421786e10d9e0f2c3bb84490ee60dbc3e882570c22182c4504257803e057c12b87ad1996))) (q (q (ReplayFast.packedGroup 6 0x1ec61228ce08f5f091473547ad8ec2085a3d5c4ed0699108e21181928f533b447018dd91cb21a2475f47a59b0e360c2e18d608857041421542a38546079a3d0c5a702951d36041874c867f0dbc19f479d98be35540a98ca28f3311042198a0881ff06fc13f80fe8f2f43b49174795984e02fc72f4231944a08c465247938582043488d4023840a008a273cf7d09ce0d9202dc05b00ae065a3c7c39311711e26070854b21ad0ebe29a83ae88a700bc2294787a30a0ef23c2c01d02010f0e3c283c31a360f3c67743c387860f1467b4785a49a348a3c1c61323223c645a8477d811e065a3bdc2890b250ed62ce82b307691de60d28e648eef2f5456446e197aa1b82266cbd5099913865ea84e08eeb2f5456e45d797aa175a3b9cbd520891dbe5ea90468ed72f5492c476797aa4a2a3b2cbd524651d8e5ea8f168ec32f54816475f97aa2d3206dcbd501b515a65ea85688ebb2f547ae475b97aa3e6a2f1cbd50bc518265ea8608832f2f540cb4181826216740c04757807a01ca2a1c49f0a86401c13a4751891e1aba078c1bf01e1007e00f86648e9b06ec01990a8840714e4101474580d623da171c0cb05c51d0624f856c85eb077c17a472d84ca0a32066c0cd05c700e40798f7905c5114e05f84528e1712e4117926e8e0f15842478f608e07235c467843311a11b963728b328ddb24e421e894c8bbb15e43088f128b470efc29f85a30bb90b9e307900e80470a2c173920f04e217e401146e5872a0e5c5b046e1807a2b22367c0d5049e040230ec4df0c3a26f21d7c0cd07960eba361c4b7079e16f4881870287df43b410d411787de045c1f8452f8c2a14ba360c0b10c2d0bee36082fa8d7705242d991f08cc705242d99091077a0aa2118cd69046234fa052c0bb0049028e05280a30231194629f91891f2d185e1cf81a31f750fbe1f790570b02085a2ffc6bb05f117de2d385da8bcf166c21987070df2006a2e5c19f00da3f543c045c9808e4272266c4c909990dd62bc8431074e41ec23b431f8c260684038831e80c70dd4031401380262d022ddc01322e902260098088820b004c0824185802606122d7c0130b9515de00990408aeb004c8a3456980263fda296c0131ea5045600981148233004c08c402580260092256c0130959146e6d08c12804300841b244fd87fe0cc2250c19d0941131e01f88108967068457e44a98a8e1bb2253c5a72399129625d8cd6800b00145e444a18c1e2ad224dc19923c9118614385e6889b0ad48be440b8512473a19ec513234d092614382488673184c83e433783321d5a010c36b08a20d32008c011067a008218cc06b01810b768b3828105ba1bf2008c0111fce008214ac617203d00460db81b5004235bc18c82c30366113419b8011067221243f38785052a0a440cd81bf01622e8c4498a230f750ce6008831908160ce41cf849a881712842308011066e11340db81b5004235bc18c82c3109a1e2414a82910162226c51187c0867306d418c8515094a07c404b83391e1643e43b04339804210bc20592348023004419b81b7036a00846b788490fce20cc15783391031004619b81b7036a00846b784a70022213441b82af103e0ce61458338802318542538337036e06d40108d6f063200443b7839f06ed004600c81b3002201cc2548775055e34bc145876a89530e7c0d9925c894f06dc0d987d30fd62bcc30a87970fde1d8488287de894b142c01044a1834606743b0440b8b4e102a19cc021036e0ce412944818b4e3db2226c1b5003200440398c13036606d46d04187864e39a2010c319004212040c387930de6227a1d6c61506ef406c546418786ee008424081b3075a1e240d184a5110e061c426844d0942170c159842f1b7e1fac0f781ec894b068c21984a18c1e06dc0d981b5089a34bc250881f05620ad4426875b0fd5128613b828b11361f0441b82dd23ed0eb61bb802109020c640d983ad089a34bc250828b0ede126e3c7875d093306fc8474483815607b21d6c3190c1e06cc0d1839f20363d0c556908d085e0eb404b8bb71e510eb618c80b10a2a06d40f884f50a5a1c8431d90050f6e07b43cb402180420ddc3c9861b036e3fcc3e484fd00d616bc2418bed1045008619b8499004214742d78319058606cc1d687890eba1e3c3b785150c1a06fc2bd907f1b822e943a843ad86320b0c0d980b100d61f043e287a90a2a18340df857b1e8e37045d286830b7617da010c4990952126c2b484a100d61e940db802100220eb2250c1b7036a1dac15882b50eea1d6c3b04499803200440398319036e06cc25084991812303c60c81bf044e1dbc28e876a89430c640db81b31812303c60c81bf044e1ea428e87a4893300447b984a9036e008424d81b309320a342b48af3075a207c3a5860d220a205224cc61b1fe6120e2d78f4a89031e143dd806b112e224c3c280190022223c30680730f76067c0d98d2f04ee0c640db8f1f181e21ec0df8af3106511360d9926888171134441840b0fcd113622687e308621f6a226c435087e21aa205c43910dd1026224834c880f3a9c5f443ad82022dba1bbc019002201ca1bac1230e590dce2bf83ac86e301ac093433d8a1602ac93c4319866e1e7418c87f9036e00640da80110eca01cc0358c130522306219ccbb509f90cde00c81b3002201cc9344319836e06d43ad87cd054a) (ReplayFast.packedGroup 6 0x10ee21d894693531b6c4d4828513012ad65a18d63046e365a3e3c7c71a992a8606c8218953f36447284a138aea0e0a315c62b0d460ada170c2e11a621aac6938a131ab928c60cc81290c8a1a443718a31233e2b8c1598aca90d33a346988d84862f21a454f815119ea32ac6548317193d2a7e6338c8b18ba0c5c632486998b6054464e4807844210f44034825912e0ffa3d5c11d104a225a245ce4f1bf2374c6438cf10102122a1d5c869167634c41d5441b86d60d9420d87aa9503054465841dd984634c40ee8cf48e9b395c641874d1acd08b66f5822d19c1233e69888cf214a322c67a85c701063a124dec9bd1065291612092368f631ec46b04a3196d6287c7fd8b5c90bb2174932489b913628c44a98397169528c61c9839f126928960868ada94473e8439bc03f02ce058c3bb40f195be29940788b328ce7076433987370fe1284e30f910e941f34c46bf83c91b1128265048d311c92392c6d480851b9928266ae8d331ab6349c18b8d5e8d8b32d46928cc318ae1b1468249bd9a623a32118cb6f046126de42c8d66932b18543068b649147228c6ca48f591ea32240aa8c5291eb055c0a88cf285c7318469f8ca51ab60b8c6b248cf8d523cc2451cd311d39214e0c78852914332c46788d2110aa338a44fc78f073e2c2244ac2ad112913ce30284f2913b1b341ff489b92ae2e241ca8b4e913304641f9832507ed075630881d50ce61cdc79048979e4e0c9483c42e382a60b8a44ac92115522a048d68aaa8847108c3ba4893a436036606e80d9032d22464d08a8f01ce281a413c619104d223e8fd876489db13a4276488d943a23341cf8a1a9117039c0934415882a0eea23ec45508fa401a444caa1153e23d41c988fc910f23dc54c83971555221611582411a8521c609381a11f8d1e3e45d878f11611b461c28383031a065435e46a9807621c21d7cce51ace39cc7318e510d521b441d748839cb6324c0a88d0c9103071c19446b98d720ffa43fc29d10fb432410d44e7893a125425184e690f70ffc43ccf3315d241e243bc9d104fa2bb243ace9d1a3e0f5477b4873887e10f4507480b806a202a438c033006e314a437c13d106921ae43590b690db1814301854d0ae918ae0a8862a90d7191c88047d386ca1f4c1b5440988120daa0f1cd31079e365a0dace4f1a62358a070c1b501c242ac0f1802490d33a6c6988d9290cf455c7d8801290cb284c46983951465218e7458d311b0110862ba8388882f1a8415b43638842105c1b148618af23f8223ec44908fa3ddc3ad485d9a6232ba42dc00f1f3d20ee4ca8d311075216642c823f044e333242ccdef045a339242bce2b1d3921561208d3090a7062c0b647e988e21fa2229c31d08a521460d091608b5f00442d74317862e02123e6c2870f99150e2a58542909f12d434647ef8c221fba3acc19d0eb121362a0913c9097184c5f345b58a9216d2424c27f2529149e3088526908f0ad45d348458582288a421c13d136d21063088fdc907f2d2482b483d8562414a0f2c23f0482337a0a0c14103c920ee74d8ea107a633c2204c40906c920e67108cd507aa38da3fec7fd06c920de2a591890ea9079600881e50555084673c8ce31ac608b46f641e583ca08441544835811e079a3bac0db0ee911b6236860889430acc25048339a8635fc6bc8d350d123582418c05b1e9d20be29f82588fcb04fc3f2482d838e07f2415c1c7065920a60e38d2e904f169c3044825a45e150c1df47e5832604f43f248239c3a359c0e98c24903f359c70e81cd1b55206e3ad81c4883f2bcc0e39078828b127c0a2841f004a05047bb4115831e025408a481984b20ef45ed45b58542037410d414794320ffa0a2c147028a16d240bc11f032d205612c8e650435204e2208a06902325e40df89968bc7178c07e480f837e3f4a406c7650acd202e01c8c4e8ddf010437748098b0a134a3ccc1cd1b81139622e84e485af0b5c3cc9217141d201e2188a30900b178c8ef4803843a15aa3ffc493093e159a3fec34d083a0daa048c091030a0d32042c4df010a0dbc86691208ff30044012429b85a20a6a3fbc05f0aed1fd63b2876104b11f9e2c182748f6f0a041438a8284f31edc3f3828704f11f9e3f3897c8fe71ccc37347f18c2216523f7c6130c162e223f6d1c512b603b44b547eb896e12ec92a8d9e8fd344942208433145913ce30084f28fcf09ec4b644f389e6160a3f2c4e10b69047e00a811e86930d241c347e383423e2a3f0cf59167e26ea3efc7650ada124c2c547dd80b6070a3edc5830c1105d61ea8cb4822f05d408b43c387a20f0a2d6c3c307aa3ed2271c4e30b5a12b2236c46d0b0a12b23ecc98b05022a0a3ebc94111ee24fc483842712291bb63768431086625023eac92b072624ea3e9c41522011f4606d8f928f9f133418745838b0e160c25644ed89da182208fc01d023d1f3607581268f9748ac47b47c9811602f2100cc5118fe321463a820107aa3edc0b747b9899e1ee20b4cd851ae20c74604416582d205940cb42ad855a2aaa3e3ce1f048a3342108c21109591ec63d88e5e847b08f46b447c581aa00923e0c04f235d1ef63de87c1115203b445247c181d203ac46147bd916623dc07388cc8f773e1485c47b78e96421c4b54425820a1092315c0310c8218c48ad40ff8af603fa0d7d0b9035e18aa3d9c29d03e1)) (q (ReplayFast.packedGroup 6 0x35c218bc1e3058a0b1c14583ff0846100c18a821d00c607bc2858373062d108e0e381c50fba4984267818f0322108c1fb4373a4d249c417b837288fb138c91742f5957e27cc4108ac71516207417a41e38a160b1c162806303de14a42da874b0fde12142c081fd02e6071c23e8f8703c62e7a242c921155229041568485155516d6146859983fa0994214458180fa20ec9468bdf12ba27644f884b313e514a6163806307fe0a34201852910562bca294c40307fe00440f584c720f22274271d0ed0ea9131e2828305231e1d840094485a036459a23ec0d700fa04040b8813f1bd2002c5fe877486e717046ce431796ca250453586f316d103360e287dd0b6a1d6a042c8950e8a2482031c085097a153c06681eb03de13d413b807b058a0b1c18a885b168e121421784c7217a17641aa90a3093e3dfc29f888f0fea08741459007228a14347f98487064a0fe44de8063062e11141b98611240a14a21b9ca01147628b4513837313f511163b5892080c70c5c50f89fd1452280c0318a2e862f282454f8d31062d0eee65a82431b3907566c58d371af61a246a24085819a121c066807b08d20fe419281d50a3a447c42d8315058e07ac0f78ff30a1611241aa83bb010a11f413289f9054e08c41c185990e9634645208aa51556111444382c30a2a1772042c08509c621742c089eb062e21a2042c7b11a3224843b5808501ce33923b5ca1f142e233451086738c1644120eac0cd090e0b1c03d80cd04ee0c941fc8469051a288c0f58469062a07bc7f9835503a9082e8fd87f483ab09640ee821d212e0184271885d0b02082c18b8a1f142e28744ef81d4810b0c5c120823f198a33f4683808519810bde6988ea31d52394464582f70b82055c334862b8d420af22c2c1510c5516065048d6089c734c47548e510972233a0a2c011054e0a940a284e2899728dc15889fe8917221491244298852122c1158b728917383c1138d96885339ac6f6822f1ac50ece43288d1072e28421d5cac313e20acc54443638c02181423642e381b2085a066c0cd036b0c5403d40cd80f6033414580cd223e216c16381ef0a16142428282e3110215ac41f88a106c61d2c43182ad10762f6c1dd84510f7a2cfc0da839f15850d8e734832b23a90b8e2828509002207ac0f783ff0f56225c87683b306c61d5400987db09962bca066c0cd00f5078e0f18ea1078a3a420eec797215506d60da8e9d05c6122c6988555215a365a066c0cd03ba0a3410e8862819b07740668fb900aa0ca2066c1dd10b60a3416381eb03de0ca42c083ab029a05cc272821d019a20642148b3a819b3a746988cb1019a362a2c0c01103d60b8487690ab04b212f429f90ad21960c142dd43ab865207ac0f783ab09cb0c1400885050026463c3fa448b97420b8a1d5c21d036a0b8c40c8b3b075610a61268d3106aa122c6e984df1d010b8e4468e9d1a622a0463541dd851a08740ee886885c348bc41783be84173a346878e5d1c5634ac7e08c6883bb0a341ff8325212e0b1c162806103de09dc272820b049a0b840ee817302da42f41aa8191070a223a170c4bd0a1642b20eec01105c608740ee82e085c712f417190bd0ace16ec214880885c7223c3b283fd06aa10a20eec21d0a1611740ee42e1897a07bc446850b153e159c4068d31111e14341fe8355068a0b8c170815102aa31b2272c28d043a117c42d83ff064a0b1c162801104ee15a47d0824b1f72063c09e8163027e00fc072845f002207ac27a84e51ece22642a2c5850025139642d8061093e128c2c0876b07ee143429083a50b461f0419a82e109ca1514339899913aa275c90388ba8ce7049c0d086490dfa46ac5c68b85086211da2a2c39f0c2a1bb475188711a6222b46a38d3905223592272c4e5024e273c4e88811132e15ec33944e58c8a1b8c2728b7d171210dc2cd840c89cb192c38e86451eb613943f7852889cb2bb453c91491e8d0b8649081270c8a3d6c34882e109ca24f4533919b15c113964ca839f171e21c2170cadf16c6299439f8b6084170a3412c845f10b6425c16382c500c207ac0f78277041620541f7801103de142c00984e50a3e2022105c25903f608740f7849f0946082c2a287f50a9614841fb83fd020e063c0b68d19066a0db40f78921111a142c1a28a9f1462129417047b1948a1ec25d1c9f3158e0acc5454ba19a622cea522ca451b12090c6564b9d9a6230aa56bc11d0b122b5c83c47a1838a1d6c2d481c503861f743ad8015002e1e825cdc1d31b3110b66268ebb1d510416082842c9733184c8af8b978c2616325cac52d0bb52e4e6e88dd71bb91df6045877c826b38a409a8c1e8617046c1854b918346006a185c0bb061504560ca8114971f1bb449d4b81a30a0ffa5b7c60109a52d760cd88b8969b068c0ce88a496971cbc2c64b499efa07c227dc4b509f63cc21dcc76707712d0e12a90c304b52d0625a8f3895d3005c5744b3d8eb620c255acab51e690c1e183805e8eb3355c6988e2883bf077c3ac4b339aa634c47124ad78846065a19ecadf15c20cf456b4b218b0609ca58dced918860c7474e4b099c822b265648d9483a331f45f481d118e12bf630484cd0b152ba600a814b00b5111e005844695c7062c7ca4add838e0cc210dc0d904352b6e035819f179d2b2e13f89969593074c62146998a2a06fc294869904c5) (ReplayFast.packedGroup 6 0x390c70c824319b10cae34c832b23aa32c235cc6b9071105a60b492688f1f378c7748ecd0d12383a3c2c3c51cc11c6e91081dd04b10c06180851f07051b460f781730462138c2e986d1193234740a8857e8da310a42718e6681ef087417681eb03de12fc07b8f031bd2025443384a90f51025609d80948d8b0d6400f469999c61ebc6b1415d8bae057454945c189c6222472d44c7838e131a0d6c5c1035919ee68e8ef3079a3b9a254d0f1027e12a21b1c36307ed02460c88389012118b601383888c0f15ec08691868baf175c47f839b157d175e1ce839911f904160c281048693009401383488ba73b5c3d884e28113009c04483848a03063428045d195d23d3a281c50302e5128647e890311861284478433d867a0a322e6d0b70da1016602c80bc8b8305540ab8c54845b08b411f8227199116ee4b288d114662b6c5084599834628545d58a388b23149c3a5458380d62c1a2bfc9f111860e7c4f944e389c617022a6c1a50b5d132e26582af1605148630985908a0f092c32345038202034c0b844e5805e00e45f544df911e15b2267cffd1e4e3c1a263c385070602ec5fe44a99f3243c424f842a891301ac4bc43cf832206340b6431d84ce09a41508193032d0ba612081e3989a073c6e0416983c61dd41158d48817308a465640a58f1e26bc1cb89ce80c71fbc30786151719009e05c80a4803f009c031801f0a1615ac3ff828b038a07f200fc027097a2d1c03181eb03de0f3c2b590ad0ffe159c10e825109520b1c145888f038a100c1b6847108d23fcc1aa848924b605a4924801f05d218a4742401f863a007c86c44a980c6009c1e7832d062a07bc2b58251009207ac25e8567043a42b45a382c7038e1d94162828b111e13941b6830306f60ffc2d784710913122441992690a9a300c203854d17d62ffc60281510796277a244d2691a623bfc92e82e90911122e1c988ca879f009c2ec83cf088b11a420143cf804e174c2e685d900c6004419684cd0b76223c17f846907fd0e465738aef0afe2de2184c3091011078e93487751b390576479839f152103fe2459222804f03fc013828c81ff05740318b1b02ba121c013815d01fe3bdc8e481e301fe009c0ae82c7085e018c00885070a0617443ed850d0b322a4c47990f5152108060b38163032d057607f840101fe097401381e300c607ac0f7811d0b120e44285845700fa080461881c707ce496c203925d02ba1eac490815102bd08068e4820107ee071c934815d151e2c6415a8a0684033bfc152847d046223cc54382008723100c07fc0ff103108063ca820085b300343c240ff804e0f3c490806303d6078c07f832d05e60b1c00881ef04ee49a4203925d07220fe425282d90a160d547f98445056a05443628b6885b31d2c5558aa50c220b621e7c06303d6078c01380ff058e0b1400883cf07f212940ae847d0952142428284490b061f6c82f8606894b115c03e43cf81fe018c196801107230ffc2638af2867b0ffc182caf308fa41e207fc0631055009e0f18063058a0b1c145802701fe07f2174c145052236846084145982a368c0e78d4081ff07149308317099e175a013c0270516087403181ef09ea09dc07f8921028a05a4038868b094a3cc433586b305d230aa07fc2c7004e100407f83e7058a0a2c21181e30806087403181eb03de49742038d1904960c140b492490d16129479880810cca19ac35b863106aa026c1c888150d2e0c72182d25d08e2142c34c836d0f2e0f3c49940ff804e0a2c03184f504ee30c407f8145949e2c5458b8acd0a2a15ec19e40ff804e100c0318c31058a0a2c1638401084608740f7850b1fe64974203862d1f5a1dac05f88c9125247fc457402780c60ccc18a828b058e08740f18063065a0c141fc850b0a1214141aa8ff30892009c490862d1f5e01ac49e890711c224dc30880fe804f11c40e3828b058e0b140f180630022009c302860324fe14848fd402783d607bc3f2867b043a497468c824b088e1a641b683131eee0a3c0a28027091318b47538da1017e02043dd848909be114c742467b843a133457e87f50ec2111c33d831306da1a662a6862d973a30222a6cea71b4200a405f83a30c5a42e2290c3810c0e15341258d18867b184438d87f0860b018c19681c7062a0a2c163821d03c610bc00881eb03de13d413b83ff07d60f9c17f830509c214842eb8355098e2084490925d20da44dc3f7833d0af60434886869914c9208633d889b20da0f3e2aa8d9d1a620f3a40ec0950231157e25c855f1e610c76760831d1869206603183328cf72e4c50788331bea3934744868b094a19ea40ac6971c9637cc33d8e7e9023152458642a1832e0a8455047e587ce0ee23d5ca1d073a2332252c4a509723aa23cbc92916560e5c5874775844e090470b41e388d2078a3b5c99300d624123a2caaf08662a9a2e0caa913d611042858aae8b6b10c421e8abc8b032684035891e8a8f3e1c43145298bf60d8a152d0ed245e0a92271c4e3087e10f428589f689c727c4221850b15850a9615382a50a8e4622242c39f17090dce51b843714550bde22381c283c7018c16282c703c60a2c17b8372879f35d461681cf1b650dce28581fd062f07143ee81c324c2133c066849f0fca002c00b925e85ef078c145821d058e0b1403183ff08460c5c0f78403062a49c417b8d9d079e))))) (q (q (q (ReplayFast.packedGroup 6 0x419c1b390b703e10fa61ff8e40863b0fa40cb4237802208da171c31d05c51a2624b849321c1140634485008d9b04cc7ef401d9542086400e85d285cf183c2d582e68d8b1bfc0c18fec8b57060c8044171816214540b8450187f20bfc2d5850107111afe61d83d517e51a6630a83931fca2102344c2ff0bfa18141fc91808c3b1aa440545ff8aaa47bc8d545e78f0e07722eec45b02e5174e02780bc8ba3015473d40e38322038a136c26d038913ce2018c42899313cc13a41af835e07da189c35d06b61782026c04d1aed0c3e18783f9062512fe25f801e88cf13247a840b7816e119c42245cb87fe487c20143e987d21f4225ed227097913be1a78d7c85472fbc3f8419383a630aa047c08f032613bc15145c58d9a3cca2e0c439170506ce3f58d72804b06cc02e8024869713041a542cd9c4e0b3466d45918b2239122dcc4930e8116d62608b468a7714a41fb40dd8a820372276c4b10e2510b624e84a30b1613b211dc1cd1b6104d609a91d1047610b228fc859163e26da116c4b7220504561168e4481b3065c06c8114845b36640e68dbc817308b46a180b91ac114262bd890881c7065407180268a0b06645ae40fb8e6e03ea271c911037e23aa060c183018112f62ed8b6f1729045e82b8116884b0bfc5094085846234640424087810e02f2109caab15b62a620f7c89b0aaa07b20f5c3210709050600e814103cd075630585c48117079c41a808b102d0406080909d0425004e00881eb03de07542858509003e0d641a882ed002642b42b587ff0ace09442128f7f02e612f416282c7111e17441b1807303f912f60ea850b0026007c2848567215a0d441ac832706420b1c234888f07fa13f211ec2431965075628f821d03de07ac0088013097a142c2da835906a20bb43ff8567215a450c29d823d038a34bc40f83270a0a0754941803309c516d62858013097a147c2b390ad228614ec1298f730f520ffc3d7803f22c601ca2d6ce351872074c6c245919736311a28fc50b0ad6004a282cc7718e6325c3448c9089c7386471f8c7b1b9238bc30e8e3889532cdc49f839716cd12161cb8ad888fb10c421e848480bf017c2da8ac3086e2ae2232c0471c450f0e14387e2871f034c35f4115811e21fa07bc115085e03da1b9c61518810d8e05d8a94862f015c0e143098a3e0c22031c47100c506de0db87c485eb182c2dc42dd8bf61f7a168c4650bb9083623185e684130b442ff4171873a172a08ac2df0b5903de16f83c2812b43bc403837280bf1d14554401380260bd427a805f0d8a142c28481ef03d609dc00f828b06a2121c16382c5062e045412580951f4207f204ac35105da08740f581ef0a1600446f48f0316e203dc0b88095152a219c0f6906d113612a42e085550f1d04561768c170e36045410481ad05b908260f683b31136110c33d411584b2004408a832303f904565098385041a009a009c2f503d607bc362805f0022096c12a80d508fa0bb41a88363071e37a4781809510ce00942548a9509c640a40098b43093e071494140138a12141410480130229138e7188e391c7e390c1e281ec88fb0bd412d805f0f510bd60f581ef0d8a017c17a82ed0b220b14243850300fa1b442e9832b08fa0ab4271867a8b230bd417681ef0d8a164403e81a50a051646362805f182e079424385910db61a6217ac1ef0d8a017c18a801f0f52305c0f2883b130a27ac36d879d05ea38ac47a46c580be121c1ac801f0d8a0c5455a8b330db61642362c7a904b51a6671f869909c507b689b81ed0fa9170673387851cd50d261818348895312a424b8f98822b045459045bb8156477a02fc05f0b333dcc293c6c508d10c0e181862c8383085423b40138382004a245c61310e10b762cc87ef0b76085423d852712ce0b744fd437185120dc21b1c2ed1c45051e4638a01073e27fa02fc05f06420c940e3801f1a5d017e0f581ef0a12141402f814700221704176835107fe388c245828b058e1c6c1b145c180be051c00f825b1f420cb22ccca350b322352245c18f032a20721d9c86507660e7c432848b076515de943843f08622d120f6c39f0dc9017e1ff8147002202ac0d281ed003e0a2c1ac832706420bb46f48f0302e2017c2a2c2c7084507b60d280ab07fe051c00891410bf6096c07c85451e0607b40b885f5247915160a3825b06b21cdc3d741718aee05c219ec2ff065906b60d6888285eb334470d815318f1051e0a38359064211a41a8835900220ffc2a2850b182e0ffc27a81eb0eb209dc146833d20f2099426382a5046222242e082f507551d660f284e30b221b6c72245f9834e05c22a2d0690b92034480e854507ed084e06883f6828f007c7b98759003e0c540a385910db61f1c444807d003e00448a085fd0426216c8a9803f0c59084e00f87ae828f1d6403e801f044a07ac3ac9141042617e45868b81038e051a109c0d504251f1e6a88d311c411eee79983fe8427442440882128eb3007c7b9801f03ca007c2c886db062a1d622c8c98d1152262c379896a894302a4024423d822a09c210ac1a11699037610b821501ba3e3a11bcde91e061fdc0b841e583ca1e5c11b823d194908de11b8235196d07963e381e51ab2090c65142f58e96128417a859115ed1ebe4158d2e865f20a419747a986520ccc02a8fb88f2f08e4119823b19cd1e567838d2e8d33) (q (ReplayFast.packedGroup 6 0x2d9a078cb670b8228e206cd03509a6138205ec3c70cf634941e28d14809b013471a403f807e31f2044c23b1c5101366c281cd1b6900fe63781cd18e1007616280890dc206440f4801d051601ec193801314920c5410e803f009a34c47288cf5006e3cc433286690cee1a846ea80bd1e5a0adc0aa8ea306ae3a1205ec21d149200dc79886670e1e19a438b866b0c820a3c1488dfb049a42ac10d8ea91a3214cc27690db1e563a5a026c2c501121b840c881e9003a0a2c03d832508be216c01f82c7009a0a3c055814b248e082c1f78d3b1a920a446b3404d811207a403d832700260c9418a803f017a013465a80391ae1013602683571b3634ec6b38d710e823662026c04d1a7618a46be40bd94923a346878d351b0e00e458884dd0d561abc33b87a51e5a0d5c6bc4089803a01ec193801310b600fc0f8836501120d1410e83150026292485b828f01b203c41709267049a02f2078c21d062a004c52490b7051e036465a8c6f0b0a359a06cc6a91e6234c43348e51153e105a05ec0bd1ca233d454f8df71ad6350429c8560817b32d41e58d8e811301ec0098365066a0dac145845f058e0b1413b80610812174c3e9910110d6113c12680d91a32041c49081ed01e2018c80640858b16182200ec07b064e004c042836b010a11a403d832700260074192831508be216c01f82c5002200f437081e90c5a009c92980ab0ad6491c04a814b1cda3a8c77d8edf054a03dc42a823d05590216008807b064a007404283270026216c01f828d011202f41ff83651fce10542b58d18817b216c05e807a81130044162807b064a0c9c009801d010a09bc01f816d051a216c0308089017b225c08e8543158a0d92044c92107fe3f9c04482770ad6085c11880bd077a18441098baf142e2d5c15a83ae84df004403d8325003a02140098191070a0e24274826f10de07c2137c01d00f60c940c883850712181422f841d13f2063c00880850026216c0a5828d0f6609d210bcb6b143e25a415a8ce484271ef43e5812a817b3d648948d2481131d2c5528aab175e23da042c85b00f602241ab8362803b01ec1938013064a0b1c1628011017a44e4370818f03220074042835703d20b8c1468ad709920ffc26181619fce15aa042c0bd003a11a416286e1032201ec19282c7051a2b5c1ff401d858a02f4370803d00e601ec22f80110c0a0074234808522d20a32042c605007a20dc44c83fe803b180c30282c5017a1b840c8818f025a44e404b807b064e0c9442d803f04ee0184217816503d247ec8ee801d21da0a9c10b8b47060a0f0468c892104261ec42548085143a285c5d788cc810b039c445819913e9007605e803d00e60b143708191031e059403d832708be216c01f8277003a052c8b4844f083211242b78084817b09bc30182c502c21d7422f807b002602f40cb828d04ce0aa493d426f858a05843bb845f00f60c9c90a819700260b1c146826f083618221c7c01303e1058603d83270026117c3fe836509e207c201fc03f058a00440b0927d22da15a41c7844482c300fc19387af00260e3c7d0816106d508861989130812b0254840822122562d7a3b3d1fb0ecd202e3be81e684271d2c10988f69013067c80a4807807e3c3a3a9c75317f91dce85d80bd0ee52006114822b1a491fde2b1856509590e2e49f8b67073e2d8a167c3450715090e12185bf059d1fbe1ea8bfa843f08cc10f823519410306036864d0c76030481d47eb808e010c1b547e9a06e0cb23f2c5bd21651f8e2bd85208fbf032c07747db8b9e17543ad47d587ce432a3e8c0531f711f1e01383848f8b257403588c28f5f0b143bb4751858215ec8ae422d80720f543a8822c8e53043c512470d9d3e16fc7504707834a05b234fc19f03422342346c91515f22bec3798a4c8ac31a7c15b43c78cf60f4c1e38ee889db16fc2588706859f0b3c24784ec845b08b40b742cf8962158439482ce885b16fc25884dd0d1a1c340f0c6770d0e14dc0f0426b84d61f72204c365090e10241fc842c8f5b464c3404623a2ce1bf439986130c4615ec4a190728e7f1c64296cf5b0d221cfa270c4ad0a5a13842ef46cd84ca213216ec4b51e610b5630282dc83630b540d8430388721b3200cc01906051e3e21e878e8e271814389461d80ae3d3a307c2df0c3914160ce85048a93015c3e44089807a0222106c60f04190c0e005830285431524150479d80222e52206c59b08661032241c4510905048e208812321091e3e0d0801a8d8b1b14838458f9f3a163a3c3c6110c1a2cb23c2c21d13811d860628f250a5d1d664d288af073e269a11dc23b1ae114ee180807a86ff04fc1a2836108560d9c1bf8aba867f02fc19f4119823214ea3a2c7e9251110ee220843a836306c4862474189ba170c357473782d6178238dc0d71e0118fe0f4902903cd03ce065815507a200e431f80f287030e0419447158a6a0822171c76105c5180687f81e488c709dc40f42bf857e118a08fc11f0ef909b630085fb0eb609b2389c5fb04d21eb2367c39b0d9d1b9615f843908c7168423188008da30e7461c4531821e066421c86cd01d214c2367c61300de3eac8454679812e2eb2317c4c12261027e04086790c5e1c3c7c4809f05661a321f9c039006a3162041c083212a1c5481240a387e6004405188528bbb142c05585dd252e011c055845b0d9e) (ReplayFast.packedGroup 6 0x3d6c348828b04c62b820bec34116d211c40f6848316b626ec49e806b0866068c40a86fd0df219243718b6705122d44094900315c2041c0be8b550b1248fc1d28fcc86b30434131434188b20d045b0435185e6160a1a0c93d07362c5419dc45b0156004c2ee836a8633281400f8f9485f7114416642d780fa1f8466e42cd85fe0d1455d42bb81620c620c5c20b1376246c50e81991ee63e5449e8b610312062c058806b16ce0a2430986cf1c82446458a8799166a1624799923f08de48ba0abc5432392349200fc527003d02ee13280cc803f004c201801f1db101de3b2856c803f004c00f4075815601f200fc4bf003e142c1ae835106b20e3426380770dde1704203926902ae0cec17187ab00ea10f41cd88d680ef0e342638385157602ec6f482d700ee49c2102c5b70c59074e282869e839301f43de8cdc81df1604038806f116500e60e180570eb5001e32d89268007190c01c87df03a6000c336820480070724321800307aa00e43ef81d31c2e03bc064800707960f4415d8e0b08760b7c8658b390faa0f7c2028e11159e20446ff8da51bfa385417d83408577032416f8e0b1c2210ec567913906c90726321800300721f7c0e983cb1c16190c001803901de03241ea87df03a6385c33683d11c222ce410287d505be11240e44205a1b235120e9c0390c8603bc064800307960f4407285130bce081415d86cd03a61e242c842bb840a179c32183d124e1074e16f8c3f1b1a074c16642058c860f4401c80ef0192144c2f388210cbe0aec59c80070c66113c13282051046150459c915108921fa4812895b12ce3c2c45242058a8208148a8895c8577190c01c80ef0192144c2f388210cbe432c3529185049a15ac93490ff0b6e0a3c15d465f909a34bc32f81c48f1309343c445e78cda179c86c8d948bcf19b486c864307a23664321803901de0324289882105be2b3c21d801d06ca07a489c85e69043190c00183cb0cda43646c745138cda190c00183d521b236721e8c3d1000502ce0598513097520761a98382883b043420e4819834a240240bc55d0b3a0ac482c481588662e4233cc67903ed204e4948b2709a62caa408c31500f630c23fec7d10099083e251820f03cd1fa64b2899d0566274a3f3d0a521cd1f663ec839b073a273a3ecc8bb073222e23e9c4b51df91f2e63781d317d1181e06a906885030a04303475d8fb21d2a0f1c1e31b39036e06d875c8f8f1fb4105449b873e126c0c186168e0b15ac70b44098e661022307d07517de11da2fdc01f03e110b667a823f1ca10ebe30c8f4c859717ec165422b845610b2183c3af0e09046e08d830684d7063c13540318c1e00c2276c03b09d9165e26085968033005c00c47b384a201f43d6c91b0ad512f600884bc86ff11441bf42e787360b9a2a2c2c50a891d163a281cd07aa02223d2c151007d1e4e1a284c6822b025408a47458f26391a0e6ccdd196a073465e443b802601ea16bc43b05ae0e743a247999ee60ffa10dc21b04b11e4e3cc8d9c8cff0e7433f41258dfa1bec3248f57024a05f40ad477fa51a4a42109c6fd0dfe1ccc38e82128bc7011c2f14767831a0b2a3b0c25d04f61f6211cc239046633921bcc2f306f226ca354c5550b3a105a345c4db052516be1758328806b00443e34029806a1a2c601802918c51086008842080631aa46318031194d0036006801505b216ba3aec767077d036e8db80da842f0e6c10b908a892f127c24b8f4f0fcd1d6e0e3926107111d4619887e90ad614fc7f390428e830e0c3e380d510d9038e50983850a7e15040714709808201ca0c3c18700f51c0e1d980e901491b861a38a128cf7007440f467799ca379c11c82231a7d197e3ed87fe878f0f1c34181f6876b230c48188f121260ed232ec1e7071d196e8358b288ca3150c448464188063902316c56b21263492314c48f0abd029644f80a489cb00ec272402b807200dc01546279eb2189603e8ce48c0712d45f245d381aa092c83442e1843a0b840f245c1838e49c22d5c23f04823492031c06308f5163e4e98b77175e2e2a25dc1a30ec1114e04084bb08a5162e0d2904e8ac30f0488e4263837e1c7c2f98262806b00d4017803b17c1150e2a1856112bd0f367688edd079a342a2c2c10f235115d62e785d50c1115be81d8183200915a6144857b16a204340df8c1a8ac303a407689808a8703a407589e68a5f484c297408780ae021a29cccb107aa365a299c669091e1892276c02d24ad10ee381843b129a10d44a944e98156492a270d22f0ca1134e1cf861300d60a242d5907089931d6c7a74005800a1d42261c00522b912a6002858e888b00143c942f5800a0bd220ec0051f1910660028844882f00148884121800a048220ac00520b51026002870887df001432d43c7800a197a1e0c0050c4d0ebe002865c863b158c2b2857486370e7c29543058ad6116420142e385c62c9c505844316250b8e439881316310b86171823085530c8480b42a788320c72137c7ad0e3d08f60f4886f02d908ee01b877f1e61085e036819f0dfa1bfc32486390252060c404420b94ce29a44b9828912e6082c53288e1151a1bfc38e86fd0e660e7c53482138f0217cc3f8420b94d2082c470821314b214045d78a628427238456d8a688417299c52788e1073a293c470806f00f630e20a5c9b90636286a07bcaab2252))) (q (q (ReplayFast.packedGroup 6 0xb60168e71003e208a016d26901a2359c612802d1cba208c0258ce501ba320c05f822f1cda033428f834f0e9908be25a87350c6219ac79880cd0a3d03760258d671046034425a8c25005a39740f48dcf01ba3cc433286b7045e1a5c1a98e5681bb33946b3821d0a3e091413286891ce6037487d404b89ea012a117c3531cae0dbc0e38e5481a3359c25a8c251cba394492d86f70d6a208c934866d21b203441178dcf08a60abc641404b8096359a157c72d00ea147a117d25b1ca239746128d6724d2034425a86f70d6a19b486c8633104607a464180bf000203340a6807d0a3d06c63e8867b0f5201ea097c7d1103d03f618a85d11021012e934804b184a00b47388e5d24b639447b286b50c66034403e814d0156439c64140d1843a34c2025c1c7184a00b472e8e55009639c41ad834f19060cfc72b404b85be016c0c38e6d184a3954025802d1046007c738827724d2011c07287b30ba617847398def0b7a08bc1578447244203f43dc8e6301a20f141fb8a210e1626fc5ab87250e56043c0d8866d025e06ec7f442af805a007c738814d0156320c3f382dc84df180410f4113822609ba135c2af16a5056601e815883531f6c8034159862a408c408414f85e202ee05d8fe7165502ee5948b1d124a16dc05d8a0d1ee6269c03d8a5304ee01ac34a8ad305162a4c2ab806d0ad610dc22b8c4881772ca4492819b0176053c549851d134e2b4c52982c1021a06fc83f80b105a1053e0cd859b0c16211c036408f84d6023c0cb40bb8352186c096813102662bd458e85b30176053c59e807b24d102ee05d815902622bd487681e9190505660ac8a5282af15ac0ab4159924a02c403680bb03360efc54980ed02b2195431c80f7134d0efe492819b0a3a269c56980e900d6111205dc1a90c363dcc00f829516560acc57a90ed00f6191c0f480bb080d0ec616183c686770b643b942298fb21d6210fc677043e337411f82291a790cde12a834b04a50086273802085fb12e43e942d18d260fba157c3d5079234220bac175055e0b4443a81cf003a30aa157c175039e06f415782d1837a1d12157c875003a1fbc0f142a7803a1afa0bac2af1ae20a9c00e81bd02ea078a157cd4f19b90a9e29c8d6c854b130403e8fa905b2210c0f342038aaa41ba0f0c2671125052e0be814a835b0a9c1df418b92360aba07fce2300f9033e07e922101a249b2043c0cf0405016e02d8e8d010e0cdc72e80870ba6021c3d98c391dca03fc92e801f1b0a2f1c7718e05005a3d8c2df85370cca199c2af861f0e1e062c6ed81c71d6607a40258c951fea3cdc24684d709b2136c1688ec105fa0db4435418b89ba0782043c7fd0b59016e746833b010e49740c585ad00b6071c13682c5058e06b4047926105161d420d6c7dd10620a2c2dc405b8b5a09b40e3818b003e1ec416282c7019a09ac12c877d03d20cc4152805b1062065c3838b3d17fa12742a484ab0b5216cc0d68382854b09643d88191011e13ac90c900b244e21bc32381eb035b0d3c0d68469012a1f1461b418ba4ba062c24984c1038a1ec46d382a4831716b492e8f2f03d219f40058f4f224e127405c81e703160964152c77f1871062e0058bfd003e062c1a782c7140a20320c5c00b1e9e127c00f83670fb6159a043c33b0b5a0cec746925d010e033613282c5058e0332043c0b924ba071c72e801f1db207c41ad8c1706a6131c16282c708d2021c1d8828d080613f43a8841f15ae489c152850d1746062c10a925087630a2c20183ab8a8a13f219dce8d05ce013419bc01d1db10b9e0209134855f093c2b5407380aa01ca121c3d504850a6621e855d23721e3a10dc7cb18f9085e2768f30834f1454058839f0975062e26583aa82fb484407480eb13e10126176804882bf128c1a38424805700ac6534121814a0a2483640f7833e0aea06dc28b0435028e7a08f3080db03dc06d8aab00da24f45b382851376028c3f082d700d6169c00f8f6d052a10bc2458b6081ef036c5558b67050a03dc30c806d143a2d6c099893d033626ec3f0807d05ae01ac00f828d0c4e0abc57d85a9165e3ea4270820b058602c4090810f16aa2cc483c8f270c1200748c7815f162903de0368a1d01b62aac5b482b50c4e26ea06dc9bb127a01ac5b380f704fe036c5b4860b00da28740cd918c81ef036c5b48b6700da287449e8ae113760a2c0118afb056604c42ce867316aa3ccc0fd82990d3a1c0419b8f7316c1036e5b3893d137601ac06d8ae11fce2d842b4820a81b70a2c0c540a380da03dc2b5807d0fc23492036c0db16d201b43058b6680db01b45b089bb01462c5449e817d155614745b3808d15c105f60518b1500da2d844dd821d02fa24f47b98277041602c440486370e66036c5b380f70b2501b65b380db16d2028c58a893d137601b414482e681b7028c58a893d08b22d845b38613176a09dc10b89ba814726ec19d8b61127a067c0be8f7300d609dc10580b1018a18dc32481290146043428e8ae0814724f40cf833b16c2186c035817d041602c406286370c923dcc13b81a7024e400c0728b5507620fe42808b3101b6028a19dc93d033e05f419d8b6909062d6c84686ff0c72082c1a0c0b11fb105f649e817d162a0e6c4a58b6082fb0d045b4893d041605f45b0929913762d545b3819f021e182c1448f7300d6400c8c5864501ee) (ReplayFast.packedGroup 6 0xc5c26781fc80bb173c2ea8455069e005410e856500ba03241a3831d077e0c3426683fb1022228a064c5d906ae113c285405d8bb217542e78357002a158c2b2834f00ba0cb42668b4880bb0d5c2ec80150ac6159402e8b48813304843818cdc80bb17542e78455069e113c24e87db099a0ca41ff830908be0d3200acfa90b72113c22a80990192045c2ba801506220fac2c4805d1cf63b640ae851f04210176188858907d6072c0fe40158baa173c2278fa90132032400a845500aa017418583fb03f900561a680150f9d045e1bd90fd229d03261a780c90666026422a84670a4e15d2064c099064a0c5422d8357069e113c22a85cf0baa176423385750eca07c40d4910106fa0bfc57e80c915ca06243b7821110c615fc156817d1a3d0326134928307d1026608b834f08b60d5c22784550b9e176421781f103b644042e684e103520264064807b065201f41ff8897051a0b5410f40c980c2204406480bb11e61b0451f40c98e960ca40e08fef00c20ffc44b828d0192063c8bc81c8831f1d2c3098f6b073e25ac13c91a3147903268bb82d6813307c40ed8811066a153c04c874b15222aa455f8ab913e2290c47e8f6b0d021a1439986a70e7a1bac55885ed112e1d74786409983e2076c03080991436278c51a8a3311a23dac34086490f9a259204cc50503e2076c19a854f013201b45ac820b16c624ec7b586810d0a1ccc35386eb0bda0a14786409983e244040ed806101322dfc5398b7d128e3dac34086490f9a272204cc1f103b60184408809901762c944918a5101623dac34086850c9218ec3e68229018902661b681f11492204419a832901322b940c781910d71026609980ed03e2076c03085b70a9e07ec40388250062486c06482ef081e1bac1d485e50bda17bc2cf825f01323da453c8a47249e25e204cc6810d0a1b5432b83dd02b61abc04c8cfb053632fa12fc94f12a2239c486876104bd0bbe37386e90c921b5431c86830e3a0f7417286ad0d960bbc1d083a3129e242c4a843a181623dac1d080c485df29e43e68978822f0d3c196845b06ae113c22a85d903e244042e684e105de057408b8575080639a46ca823f03fa1d4c68f41178c0a0e240c8818d1f2e100c08b8f9485df0cb4177452787d60ffa177c52708060bba293c3fb1db1147e93e921a85ab216c90d4117849a09a408b82d481b348d430c853d01b1144e2df802c883302c40cf841886ff2a2c478839f151109ae74685cb04d5035e01a80d706fd142e88081f089eb100c56444ed89da36fa08ac45d022913b62df81e289d7076c1c744e7905a0cc2272c0af0189036e3fa80da89b3156c4008e1688db2644035890287a7093c3dd433f80f6307a122c33f05a101e603c87c10719081e2de824507a611b2012c28b1e66081c37a811d0b12069407c861d032e04ec09f8025113a0b42265c2ff0dea0a2c26385c510f2120225fc7f30b1912ee30585790b0a1b645a544b98c920dc2256c6370c6a1a4c7ad826285471bc48cc85f30545128630884a10e461cec4d644a18c7a193c2b740b9871a02e20bec17d0f7a1fb48308b3e88a701f422944978c26183a244c48911cd0a660758298892b142c57f436f892a0dba249c50b0e6d12362159226875f142c1d7448b88563e42092c1990249060615981808183067c060435589460d521b7c4a306dd11b625a81bb0a663fd2232c35b0c5e178222cd17722f20e7c3ae442b80261664201842a88a71ef46724445967e0e743de442b802601ec00f8b08884b0e7c65d8a8c883b0e7c48f440585da12821fac9b50b620aba1f7c07d07cf1ef410243d58f4a207a1e8c06b12510f2614287810be645ba1e3c28b0385036692980d880571394276802a82bf25045d78b56814700dc05140118022057a1dfc0110fed0dfe008874081c70044071436f80221b821aac011092d036600880d8863b004418e434980220dfa08cc01102310d0e008834881230044048410580220412013c011004d0cfe0088528862f0044509430d802211b216ec01108550616008818485a300441fa42af802212b2051c0a3109d0a5614587a081ff010c07f42819e0a4502136c1c70b8908be2a590dc81f70b1407d41b5803e06c60f8808f84da0a2c16282c7062e4984047407584a201d20a7d159038504be035812e80e700f40398328825f1b148b340bb81762ca414489a68177053c320801f03622cac0978295017504be59489a7164604bc145892515a601ac2b48a528363269c097806d05162ca44928ad30c1615540cf806b050104be0978a0d036202ac2018f81017506c60d8806d1526269c0978a0d003e06d485d8e7b0e8e2cac2ae892500d631120dac06d22e62ca20d8c12f0f5a2832097c12f029e100a097ca93124a01b4076814d025e4a944d3807b00d62fda097ca93025e441c73c412f80da2a4c076814d0c4903f6160841c81f70a2c3ee4095812a117493840dd88ca096a068d0a106c900b6016804b830e39440258d6701ba0dac07e8d31043a03ec01681871ca2359c07e8d310472034207ec1b50059037601681871ca2359c00f80131c3a03f4734881101ba339411c909b21a639b41e583551cc60d0c1f3853b061903f600f8d31025e08e206ec18701f9012e025802d030e06c2025c02d0096034670e801d1cd1012e6b3802d030e39440ac82391a61)) (q (ReplayFast.packedGroup 6 0x1b44c6814313e61f8442584b90df9050e064874b00da04bc444815d11fe068c0a1891b158e10f42aa91ab219e125c37e857315661b5417f9183023a0fdc01083a50b960b7c1eb41438db62632097c0c90e9623fc4c681a30db604ba091c02100f5034603e80d0820b0d1423785f7089e43ac0a182cd219503f621f806c81932afc47e80011316290c05890050c761c84485874a8023013460f4003983e013403d40018e9603f400188f900023f9c48188f71152424c25d82f111f5000e07e80011fce240c47b800307f2252c064807d0409000e243800181fa23f40ae861111ee041447d843100020b7c17682eb0006240c849801111f215e41d383d70dae1ce45cb40119112057417f801122aa04641d2815907ae1b4c3c7400382ba0bac16f88f711fa10c4444842b0bba15fc4258133033a1be437d86e31eae048c0a583350602212c37e86d5086206040a8800307b217f41d3838305fe23e20c0c1331f7a22a2001c19d02a21e742a78962800303f40c08001120602ac24a4001800203f447b88fd020a23ec218888902ba424c0ac84bb0f1e1e4447c86fd11de0bfc36a917b20f100060c283350302053407e810511f623f447b85d708561db43b48611038212542b589030b36424c0e4852309f213dc0018bbd191a105c8098000800703941f983cb1eca103435a86e300061be43c741c98b3610c475581d507961d24353840c838302ac0c04185830210ac3fd418181fa23dc47e810511f610c421586110afe212c099819d0df21bec3718f5702460cd41b2809702971ef40ad4123826623f4218888902ba1cf420788f9074a0bfc83c815908b247d4477410581fa23f447b888908560d14082836506c211442278903076a15f438d83e6820b0574444834506c60c0447e842b05be0bb4175818506920b7408284a70afe10bc1d289031096424c37e86d507ad03f6308839f024610ac0ae888901fa0d1418083631552060417682eb030a0d2408284a70b92052c561418188562224554834506ca0d8404b842f08a2113c2bf8ac30336424c0c08a890afa1c6c0a5c14b040903f6091839f148614541618ab90c222aa44c580fd12362b0c2cd81c10f6e2a0c2bd840923cd0706091839f1552057407e891b1586424c0e0898b11120bfc8c18589023a171444e827704ea06f4035877b2526076207ec123073e07044c5888902ba290c05882ff157215fc0cd8133029603f48c18589023a171444e827704ea06f4035837124ea076207ec7b701fa2a0a0e0c39f02462ac455c842b0c222aa41d381c10a9e424c561861912362cbc2bf837f08720afc286852307723bb20e0c123073e2ae45588aa9074e15e4308858d0e721b7c8428158834f1ccc0ab4123824645140d3894b00fa07044908baf154907067f381c103922af44f780e9040907267f381c9175e2ada0e4c205212603a425d89ec83833f9c08a89908247069c7f3839715462a6c234842f08ae11244f48a9d1532166c09983a70246260a0d3c1a7253224b20d3cfe7073a140408b894b00fa19441028a8e82af148c17a411580fa08143de90930b6e18447b982770f8e0b0c28a891902ae11a494c8449022a25745d789ec822b03a44c38861131103463f08205158d033e0ca861d04e503262228650811323fc2ad895480f306540f0405380423654026802100260c543cb8ef51a3e014c76c8ef700f2326c2f582071d960d3c77840798042004c77a8ef7006e0d6c1a98ef10fca3b2a029c79710ea215a026c0211c8100fe4cc88ab034e25b201ac289159500c6577827d13a90086010805300f2070c01a845f064e10ec20d805306d60d9400e83250992186c43d4021803a3dcc18a843b064e292401a836b144600c400e808905ca1ad431981cd007e013422f8079014a04840648dcb00420f541d940c9a14e355c0738d3080f310ec193803506d6288c00e8365064a01e201ac85b08760074192803d015644e43ab804f019200d41a1924706ae494c7b981148193007489c804d0156216c2dd81cd1ee6062203ccf7300f20e240c68b0b1f2a122a03ccf730bfa4504245805d091901de16f805b00ee0d4c1ad804506ba11a41c680cf015601e426392711772032417140cf86ba119203bc35b06ba0c9c17583210156033c23482c7058a03441d9802d0382226c189925301b20a5403b41c1856a2ee4444828b07550346022835b06a60bac2348321006a0c5c80e83fe819f02ac190832706a60d6c7b980cf01a220741c285fd0ecd03460688590819f3dcc1ad804506ba40d492980cf103a026604c81ec81a303440f641a9890a2baa0c7c45b03131c0c0f6417d83de41b20acc98b11520e7c4c641179356045c59386b107a205640c480bb0f0e05f20c4cb19152e0f4405d840b165905f6494819f05162cb48d28ad482b30f4419f4117925202ec1cf8b2d15ee185480d8a56819303241cd839d171103461d98443113503264ab839912a5003e02e800f06c617641b287570665003e22a800e815302ec20e8b12801f100c007403b873a0e644a8400f801e0d6c02e85d90b6e00ec05484c700f207f201dce8d1d7e360476d803b09b61abc0ac8b1a801f0db402e85d90b6e003c64a8ebf1b02180c76d400f80ba17642278365098219f40078b3906ca13041a580c9043a419410840c986ca0344260815d0ac6) (ReplayFast.packedGroup 6 0x1c740a188ab0516008c03a88ad0d3222bc3a188b100ba22d2064c05f114a032445f80d100020ad422940d1914e22ec068851d117a22ac296872f0285034621580d1019222fc02f88a5014a08a41a283630602040415988ad029243b435d86470afa0fd407082eb05a5040606888bb117222cc02f88a5019222fc2208505114e0b0c45e91ab0aaa491437e86f9089617b40d340d1914e034445c8101000222ec45e851d12161cfc4554101819222fc45388bb117a242c2ab82852409034645d80c9117e017c4528aad0dfa1bfc399871d01a200041e488bc81a3032445f88bb00be229410a80d1115a16cc0a482ab03b62ab437c8f5b0d7622ac45d88a70a2a06fc0fa40d1955a1bec3938f570df21a6c220859d0566194c80c885f1f060b6c00040c98b4e113c91a4083889e10ac04140a7889e3f9c21580a501074134082405f80be00044a588b9117a006c459407591760dcc453405f923622fc45d88bd0c22120c45b88a71166166c21b82c30a2a155402f851d1ee622ac13b800480bf22ec30888b9082e14bc2bd8579014a08a445588b50516017617f85c48037156c02e801b00be020c1d283bd0192029c03a89c523de2a3203ac55b0036017c04183a500ba0ef406480a7034615e419c8497219e0e7c218807513ad029e05388b48193087411182570e09029e2bc85210e721c0436f837507c601d40bc90cf117d020e02f8613010603240d180a7151a3e9423584311395032600d88b50106017c23883ff00ba0394309855b043a0a1483a87390dbe0dd445b80750ad6114405e408380be11c400d83ff00ba10ac2ad821d0dfa1be439980d1010622d42bc913f04ee095c2b588bf01923be45eb815681a3006c2ad89c5050a44fa041c39f00be006c02e84710ab6020c064c3ff01ca08745da856b0799006e00d891b00bf0174064821d114a259c37987c68037032400d805f12ce1bcc4ad405f80be0344917821d0eaa017407284510b1503462ad801b014e1bf4399821d0ad6017470b82230b25020e13b85928037017c1d2821d0ad6017407284710ab622fc21e801b0dfa1bec36a872707ae0b7c041810101a2100c1148b6c820311c405287b081a3032417d88a4810722ec91788b709b2080a00dc8bf087a032445288bb00be0e9410e856b00ba03943098471003611cc0bb80a504520bec91788b709b23f347fc820280bf08742b5805d01ca032430984710ab6017c041827b0fc61ce438080a7117e229421e842708e622b405282290b161de417f835707f9029e0d18a8d2356275a041c8ab02b2266202fd0791e4e100c01082ff06420294135405d843a156c02e856b1a4a01f4238805f01060ffc45a8483116e43c48bf408380ba017c45f8083043a156c2b58d2500fa184c05388ab22f2109c2bd87e322e222b439781790d2209840fd828d0501029e10e807d034a0b64238811d014e11cc41e86fd115a1b543af83db074a3c9c83c840305fe0162053c11d0b1242ec03e84710856029411482ff247e04042e480a70fd60d9486e822f06a9017e04184710ab6068c23b86fd0daa1ccc1ed805f074a03444cc815b014a08a4918811482b7156c04181a308ee1bf4399805f01a2266402e86d507b60e9410e856b1a4a0b6403e84711dc2056c08ac0d10346020c2ad81151389056e7938589023a41e42018201247e01620acc6f312d9034604180d1073e068c23b86fd0dfe1c7439983c881a3156c04181a308ee1bf436a83db074a1ccc02f86f90d8e0174238899b01a2271c08ac285092d03467938589023a41e4201923f06f1020e2ad805d087a22fc7f589d680bb03242ad805d086201d44b38feb114901d61d788b71fd6272a02ec0c90c26156c10e80d108e61bf437f86d50c720f7416f815900ea0b7c2db84710856229403e8d0b1a1a3444201805d022a33fc4b080831fad01d612b845b092a38cc03a8d0c82b33494770845b00f90346309815912c6034416f8d2500fa124c24a415992360852068c47104520294309896305be04543d4800f1a39032630984710ab608740a680ed033a10fc425807d1a4a258c37d856b05be3d5c06480a50452034468e811587fe008419e40d180ba0674215844f06ca025c0ad8133116e0e7c4e540c9843a15ac076814d00fa08142158d0b1a1a3444201802100ba0c545f9868b19fd017e13d87e28003032402f84691fce0004036845701a1032608a80c88297140408b41159296017a064c05f1fce0324068805f0e96045402d82df00be3f9c243856b132201f423686db054e20e2064c98502961d2c0648a8f00da0a24250414b8192017c3a59299154a2ebc03640c980be186c7f389031fe60fbc47b405f80be032447b412f8af60832064c05f04160324097861500020dda02fc05f11b225ac064812f09a61d2a02fc14b01920564217843100be48d42d3891b13dd017e0648159087a052c4fb848300bd056609780010e9603248cb86ff0e3a242a0a5c14b0e95019603284e4829703240ce812f000210fc23c86ff0e3a052c48588d8829703240ce812f000210fc23c814b01921bfc38e812f00021b6c18d87811fd6144428785550aa615643d387a31e79052e064819d025e000421f821308f1050e2bd827f0fe104be0368143150a2634086874b025e116406486130f22474c563891b13e5050e3a588ff0192)))) (q (q (q (ReplayFast.packedGroup 6 0x67c8c58a6d253204be00280ba81db0454000812b0aae3f9c076807b030903b608a812b0c363fcc076895b11822ebc56d89e10a022772076c0ed041504ae7f3897f1fce29f44768baf15b629c45308501000a295a08acfe71ee60a2c08a8a7d11da292c4bf8baf15b61e34538814b14c104567b9828b129609dc7f38167025625ec02e896d12b60b042bd8115179e25c4002914512de4a644bb820b12ea166c2aa84c30a1a04ba095cf730516252c13b8fe702ce082c2aa812b01d205520b3c6110c1629f20aac9db02aa23020b1c8e7148e05560cf91a4828b0a2426985ff11d904d64b78a5511ba02ec2698a50821b0d6c19440c9889e1202007c42b001e3dcc064810d004234bc0e3856b0b720ffc0e285c51432113c502410d80023904141828512f903260008ab5006e01d2007c42b001e03240e380df006e0cc206fc0cd038e0b1c16280010856084411885b90ad6058414683ff1062187420f80df15ae14fc0d69252801f000442d911f00420cac108854121fe1c4c2b59037140a15d4007923881930b1421581fd006e043448d80ab0ef2214c585856b03e21af4064410d8f8e07f401b80ef996a32f40e78bfa81af23a4035897a81a723b4035897e81972304035895a8183068c0d0805c811b126c105404380da2d9437989408053288c0148077011a0cb40b5835f03d2010c01b821d2496030412881c7062a36fc01681e30a3608ac6a48d3102890306014816b144601dc046832d006e3dcc07f83d30f2900c6018828904fe2662014c025071e0232012c029004a288c01b8d2f038e03042fa879920f20bda060c029144634bc01b80c1004605242d9881b05921f72060c029144634bc01284af088e43a40f340938cba21f424e8f4f230900a6012808d144600dc10e8251058a12bc14582c7005206d4045c085051e007c18a8059005a36fc0f1840709620ae435186a10d6619a438885f103763c542778d70810b007c0f883f901164864810849d09460212014c025058e00dc2578251003e02340148b2f0bb6169432e4029806e00941ff8447095e0b14128801f011a0c54511821d08ba141c0da81f103ce04143e484d50bc600a2012c03702ce024c22b83ff08a2058c51185f5004a1f746974025a30a41e426880248127115c04983fe80530164014842b1b7e101c7fa86af1ae1024e228845708b6288c0468037036a041421581f122020944049889b0285024e215805881170fe40f8851d011502362018f73080200147f38117144600dc00f82510a3a151402cc4ed24d100de04684a5011a00dc03e805904020fb41ff405988060b6401b921d00b1023603e808d085605ea046c0370c0e011c15491530002071c0b4403780fa023405587b3006e069404980470676140c1a782eb01ad02360468093806e0084196408d806e004c03b860703e20a9406d403780fa00dc03b906901a6100c22b85f8806f00dc046801f015617ec1b484f1012618fa046c07b12360c140008135022e26a460f8e470aba03ba01bc4570805001603780711ee60c5403d802d003e312c0c9828b00e200147f3803712b2138c2e18c0f188e071c0da835b102100de18a807b032601c400286d112aa27540cf8f730a3a29ec13b8aef021a06fc2568c0f0576025c0da4005862a01ec01b8c1f003e312c0028c4d032601c47f3828b005a16fc065808d0182067c4ab8eef11d9032e02e899b13ae19fc4bf40c1811a04348d281290bd218443228a7d12ae3d6c8cd408d95e2244c0b88a4a806f1ac4038400580e21ac42a78193043a0c5403d80711fce307c00f8251049a312c604802d17f6306425a80371e6219a435090d11886001462385c302aa0af2002c31500f6064c60f8c0917f600dc10e801f189612d479886670e1e032c016807108fe30e4002805d04760e745f18b4103d2304a002c5930e720c5403d8bfb0182307c6048bfb006e087400f8c4b096a3cc433486a10cca1a1c0d5828b056e0af42ce82910c16304c0478c0f000a02341ce9133091e13ea002c199000a07fc26b8523098a1e2c2484199847a2312060c64d062a01ec60f811501d2054409480c1021a0a2c4834193862a01ec0388fe7000201bc0c2802d048230220c2c56b189906062d583ba82f30b3c2e24071862a05e4037c06f00e201720bcc07b09e503d607a923482ef00ec2158b8714f62554058806f0346031431c86ff00c611d430c842f0bbe169c5c18435123628e20aec1931c51056e05f8c0882b33f9c3ff83f9219606e400b9145061d055e215836a8287476402d412f8af22d2c1d386d90dc60f8439e82f3066a0e0a08ec555097503b6000807d01da081208ac19b03320172082c2ff22aa0dbc1858309065a0bac17682af02320edc3fc4101874a0ff2070c03510ed036e12a8225000100ee01d8b8707362552068c253043e0002064c075058e0b1417080db000102e61c6928f0172151a03ac1e504b6000202fc0230001017606488b700be22ec459805d117e18342cd8075117222f42aa83ef1ee6147413b88ab114e0b042bd8515095101d606488b71166017445f859b1176183402f88a502660854423800100ea22b401188a711560b0c28a812f117901d602e88bf019222dc2cd805f114a085415992451179017606488b700be229445d8fe71172141445e801b1096000437e86ff0e66) (ReplayFast.packedGroup 6 0x139c42d828b02960d0c1c88999138a14340df8112811b010c00e84710fb2029401a800f01060234053801b00d9029e1458000811b26641468039037e08746968d311b5d020e021801d00ba11c40528229006a01b472080310166460c01189c5133e1d0c05389cb0906259a021c04308e20074114802108e2029432c8228808711c400e82290042029401a807700da0ffc00d8105000200e40da80ca807f010c48d8483007d010e217804301fa11c41d989fb051600040418ff1147601b440b8146808715dc036401d851200d4309800f018211c4021806b220a00742b4812f0be644342ca842f0e721cec326863b0cea0dc409480f703b20394083809702a606f40b983b3144e27ec17f9183059a162444e8274808700d4021806f12ae10cc22089490906234a037c91b011a234a021c289006a003c0608477221a1bf437c857b0af21ccc7ad890f128a164c021806985161bd400181bd00de3f4c05d80cb1261010e044806c803b003c21580c10162007423b86f90dfe3d6c31c80a8803b00d4035812f0512000c0078613220a10ac2178069003a031c2a785e100863bd2063c0b10512164c39c872f0c763d6c054c67901ed01a60358613220a02c414480690b261ce4397863b1eb603dc0fb809709d501a6217842b0a9e17846258043885e0e542de8b4f16f60b3401fc47d00d900d600785150182494401a80c1001e14543648471073e0174144803f015217fc0348812807f0e7c02e8289006a184c060803f000201a4915877b0e721c047d2842f0dda031c0218662818f11c42ff844d10322232034c42b140a2cbc217854f08ee2fbc3bd4043885e11c4067889a806b031c01a803f873e0174144839308e210ac060803f051619041f480af019603240f685ff126900fe007849905120e7c28a861308561dc448385ff1226246c06488c50aee212c07491d3131e1be409281830212042c0348f5b035d00d6063839f00ba003c24c82890002010c146803f006a23140758bb50fad010e00080c7073e017414483930182003c28a86c90c2611c402185b70aae17fc3bd868d123e24ac3978415056215e41e18937085e033e16686ec808700041cf805d05120e4c060800f0a2a1b240678043081603ac2ad877b0e721cbc398864d1eb61a3c428818303ee07e40de81cf0492091c0fd829115e6245a021c001001e11c43468043123e24ac48d8083111a15c449c40cf80020e7c02e82890c2603041ef92032402057c48d87bc818f0304007851524a102be145826d0de902b605780ad183e02fc03580a503a20fa40658038815b003c05980ad004602c4090819b018e033c28a80d313a23e9c58080cb005a04c45ba82b3021e163c1d88083052e2dfc298838a81a7033c28a802305861844144899d0196270c2bc80d30106274c354892081a7184428a89c90dca26e2067cb870512273a063c0ad004604841cf80c70512267c05380cba30a0bfc3c985c4814f0e7c3df87c3043a27140ef89d7014e272c3a18920818f02b4011812108562754582806b005a0acc5c6808309962e0c1c58b790b4214c2057c42b009a117c09080ad015e02ce00086db050a27541cf89d0815f07c4011865d216e486424e8387031a0b2c06740ad80620e7c070408d885e10d407a403f8002039c14380359c8200dc66e400f806a003c4be806b011a29e40078fe714fe186c0028a551fe60bc44f2803f04150236007897d006a02b453f891b13ca02342178435246a169c53a408d80d6003c0468a7a815b10ac01a800f14f60e7c4be806b015e3d0c06386170df2025c0bf8a5f0dc6050c19a8345015902be0078441086627942418a74815b104c53a403f94ea4a642cd853114dd00d6475800f801e01bc01a84891fce034c01f806b11ba0bc410588e525320474471403f801e00d42448fe701a6186c06b861100de25bc1788ff3041625dc94c80cb0aaa166c4ba8579097e0c0a01ac00f006a034c01f806b015a1104219895b090625da056c00f007e01ac3cd879f01ae0e7c01a80d300de030487a89a30be6143c28884f900b61bdc35584910aa22e6201fc00f006a030406b805d028a082a01ac00f00de11c409a80c101ae184448d80cb006a0174144869911be020c47284350f6a04cc88686f90bda15e437186eb11c6104419a82ff020100d6007891b019616dc035803f085e10d401a403f801e035c1cf806f018243dc4d1850f0526016a01ad2350b4e25da007c0ed001e001409a400f801e1844076803512f20a24008803f05160004205820a807f058c4bc4035801e02cc269879b073e030418a803f06da03b45468feb0de2109415186fd0dfe17cc286850f0a2202b40c180af04ee00d436e871d0a5612c408a89751ede1c541f1411585fe05e2059c00f0c22017414487830022045446d403f801e03b401f80c10166134c34c88de8167055402e80b312e105561c9839f11bd00fe4bc88e715b6296a01ac035051209fc01f414b8042117c17f80410e120b443028018801f03b4474897b14ee04bc0d182890c2644640088a5d001e117c010812b14da400c8c586450c921b6437e90851f4a0f14105412b85fe0ca41b785af05da091208ac28b00021184105400f92f629dc474800f14da0d4427e400f858e0b1408284230516003a076cfe702ce045400082850256155c07688e912f6)) (q (ReplayFast.packedGroup 6 0xb14163803100b2009c0a682bc806308740314027800636fc25a9269043a00d412c80590bc60ae427f8195051e13544054009801200040038055006e1ea2004c001000e000c17682eb03e200b411f803d206e15ac2dc8fa90a7a1774163888f246a0504013834f020607ac56e8040800f00d400380d101b60d2c0184007806600fc10e8277015600d40018005005a34c416282c70516001c02580fb038e49843d08191022e0e24004848701720944386400985160b1c16284230801001e0078077090e016c00382290012248c34a8ad0807f00cc00080ab00fa0152019c0350066010c10e8337007e0042021c023006707c4002806100660874698808f009500ce0f88061000a023c10e80bb03b609dc001800f0a2a0b1c145802d080e36fc01981bb0cd619a433386310d421c3c02781f70d023d6c33886930e320174021806384a2130402085c702a201fc15b82bd051e16dc90c880c808700b400780030086016400481d9022e06fc7f38ad080bb02ec0e78fad0ed6242c83f80bf00b901860008055006e00b411380351c19015601a885880a300f40164043800636fc0f180590c523d8200cd2531f2e0064048403d8eea00d601a8541007a010a01ac03d006a181c01e80010b5600b2021d037006900f601a8003007a01dc021824d098234bc022c1c70441010e01a8043049600f41ae82fd043a000c0f480cd008236fc02c80a30a35010e01e8035008a13a403a403d843a000c215803d049609340da8eff05fa3cc4016804100b2101c33481510c5500f601a803d0a82130402185dd0acd010e12780031a5e071c01a84c10a823dcc00191431f2a16b40c68421013100f601a8003043600cc697802d085607c410e807505fa035479886690d4203740a682b7051e00f4021404f816202d404d4043968621f424f90b48083000c077403f800a34c201ac035006201040668001007e010c0c592a48097012c0e78db08097000c615404380060ba2020c031019a00d40008003007e08fc077403f800649a201ac031003e0874126824b000a0a2c06680030366085c33486a10e2e49a402c81e305720a3c8558d191c5649ac74a4031806a008e0018031004500d67b98071006900f6584803b834a3dcc01483ff139a04fc0574035843a34c40084031806e2c22011c003000208e466e823f104500460ae8003802201ec091801300460b9c0c382df00b601041918003043a0c5422f80310f5e36ec64d8ef51d7200cc2f584b503763b2c33286670c3e027c8878de106da13c488081490cb900c6091802305ce4a12011c1231d3a000c10e807b062a34c2001c0010246216c0019069030e08fc68f4003a23e000c21680008007000403d885b0022018416f804b0466000c16382c5223e16ac42c871300f243fc1c7801d824601ec14f829d0c12065c1c092150eed0046030802300f60044010801d058e1d5c89c8055021a0ca400f835305d60d8c06c888f0acd00763ab804f0046018403d8011058a008401e80ab003a00043b1832a803b008c030807b002202ac3ab804f058a07a418a821d1a622014030801105160084243800f007a1ebc096875700aa014412c81fb00620d5c02d87c120da029400e81d3006a10640d44035921a02dc4974031858607741f880bd124201b40e987290252158432280b11eb61a4449f89070a123d12011c07b004244e4940401b8012003c00d8157085e00c401d803f08e2008c2598035000e10ac1b2804300521ea2021c02d0002060400a856a807f0a2c271403b8076055c21780c1001e006c28a861503b607d434287011f4900ee21581f0806b0304007801b02ae10bc28a90f6806318541cf90308047006c02e839f075a003a00dc00913aa00244aa800f0162006c00482c3018211c45bc8177021e02ec01a82770db600c40118b05007628e448d8b8d090601b45c1878f026e0c1a01dc0b1058603042388131078218d41a080f7012e02b201ac01b08e200240bb80bb16f2043c00780b100d610ac06080030252191432586491eb61a4431c86fd04c60d0407b8097007e07c47d281db0bd207da00dc03500360024007842b018225541a086370c6a18e43498f5b0dfe00ec2c4806308ea10bc9298827123603c201dc95500620d645774035801211c4836803b000e0bfc8aa812b00360024238803b000e41b401a80210072041201ac4710076001c036802112aa01ac83682ff04ba019c0659079007e000436d8037074a03ac14c887117f2049c5c685e50c8a113c48d86e317062b0451c401b93aa002600780c10c2600d400e847b0dfa1be43998f5b025e010c004806d0036000403289b100ce00c404e899880cf0a2c06540659fa6203c0de86f51331002602e80c10c2611ec37f86390162031403380c300ca1efc3e183150df23d6c37e87330dba27142bc89431fa61c7c0f985170a3202042c680690a6a002425b805a80d315e41f083e305f2044431040098cc20824004811107c9010e01a80c1003a184c23d86ff0c72003c1448341008602844a24043803a188c01a800f0182184c23d86ff0c720d0448782890df21b1c7ad86fd0daa010c034907900da0e94037406980d2003a037c001011203ac14c83db00de255a021c2f3063e1d3c05d82ff1261007601a800f08e2007402e8229014a010c04682ed00da020c00d82770002) (ReplayFast.packedGroup 5 0x3db418c84ab0541008e004821d003200dc007801080370064004821d006e003c00d80230b6a0042011c321058e087401b82310982165c7d483ff09be0bb48aa81188037087401b81610021006600781fc80230604934400f80120874007803701bd003e0049123001208741468265042100260018001000e048c14580050012004405d800f003202ac0da40118006001c0918009029a00040028277003600a40088dbf24d2008c03b8d71005600941268d491eca1ad435282b7052200d2012c003005635c4934805903c60af435186b302de05d469440238022001c0918009003600a4000828b058e0b1473283cf02da04ec04283ff023601242a6401b800e048c004814d0002001416280111b7e49a45dc82bd0d461acc055800302e6101c07c85f1046e0c846b84011800e048c000828b1e0e00940d84009800600040038123000a0a2c00480bb001e004400ccdbf24ba30242928fad10921daa008c0050176003c28a828b04ee06f478383c724c2008c02b866f07123d6c7e9871f123900260018001000e048c002828b003200a4016800900ee00ac1968f071b7e35c47b286ab0d0e00441268d490066000c0ac81e90a360a440438d8e802300446df40098002001c0918019005200141638eff03e206d492e8027049a00bc1b2801b10d60db4004402f8006497419084c1069e1014071888f0ace3f9c0c78cb4804f001c0918001003200a40da8dbf004e00040038123051600640da81e324ba07c416382c5064200bc1ff810505d612f40be402f824600041fc811f011500660038001005e0934128801900ee2924018403583d2146a00cc007024611a4000802f04a209340f881b524ba49cc1d9836b06ce10141908035216e13c400c402f8006001c0008123000a0a2c2f08035065a3c1c6df927103c635c40178c08806b001c000812305be01dc234805b036a0ffc5dc8095059a226a017c02f0d8616f424782928063000c0188d708067000c65a8d850cb20622008c003196a3674008822c8063000c65a802d1a9203cc6cc4027800631bc65a8d9d005a090c6b840098006292401382e50d5a1b2c1d1800918dd009e0018d70804b01dc19640238006075a008c0031b36144c6ce40098006056a003cd95000710ac0018007062a00240128d2f00460874698801100ee0bac0224025804a001c18a8027043a34c402580031055009e00080510f660152012c009000e01dc00184e6801300240f880031a5e3dcc584803501a200941ff83671e6600e44354009800e0c54004821d1a6207c4047804b001207c40478003080e0874001808f1b7e06ec333870f0cd21a84335863124d2))) (q (q (ReplayFast.packedGroup 4 0xffc00c80238132016a00ec45f200e44e424e865c801b004c006401b843a15b2000c03b000100660338000802b087401b4011843a09ba004c0dd0001001e12780008007000c6ab4005801a01ec002800d00123f9c20180068013003408b8009043a004401b856b00290046004821d0ad601640668428801f1de432e400d801a0084007801100e5003e16382c500120874006911f002207c400c800f043a447c01082108033216c22f82c7058a08741188713051a099c00e820f04310046004821d001a447c010832b09822d1c108400f90b601e490d8269003a43fa006c00d0012087400780110f5a006a008c009043a003401b8011058e0b1400780cd046216e42b5861d207e3f9c1d7819702ca04e42d183ff083e0a32008c009043a003401b800f0ef21c1c09d802300320042011c21d006e1c1c09d8779019a08c400ccfa90cb9003600780ab0019005611880cd00210036199800f00120874162800d002a3ea42608b471086197200ac21d058a003456e80112176011c0db8168801f0c54004821d001e006401b801500ee00ac00d856b0b6e000c6df8d710d5e137401a401b843a00dc00840158032002410e8037001e0c5477f801b004615ac7d48fe707fe000c2db82c5001208741468af304ce36fc6b886af09b613746be851b002a) (ReplayFast.packedGroup 3 0x1c69784471e9e070c2c387ff15c609c2004c00d1a5e00347b9800b0026036c06a844701fe12bc00481c303e20cbc02f809307fd002e006800b176a004402981a51f6602ac868800e802300340058bb50022200c00b4011801606947d9800d176a01d40688d2f0a82004402f90d101561972008c7dd027a053a005c00d0032014c026800b0026216c00881cd046a118a008d0070f0a1f6c50280108033003469781c7065a005c006800b098203442a0801a802f003403a400b801a002c0109285003a017c84b400b801a34bc0e3832d001a3dcc16f800b00322c22005c2df001a3dcc93081c30016005c1a180228033)) (q (ReplayFast.packedGroup 1 0x3402687d1250500060058001002a139a000c007034a002c009800d09ce000469780ab0fba07140f8849d10dd001e0058fa10016448c005800d0012) (ReplayFast.packedGroup 0 0x201ec00280031ee613d2002c01f0009000600580010042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25367 : (runProg 6 (evenMask 217) (s25367,get4 s25367 0) p25367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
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
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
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
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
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
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h52 h76 h82 h84 h86 h88 h94 h96 h102 h104 h106 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u86 Z1210 86) 88) 96)
  have u72 := (R u96 (R u88 (R u86 Z1222 86) 88) 96)
  have u120 := (R u96 (R u88 (R u86 Z1223 86) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s25367 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4348 u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1259,(R Z5135 u120 120),Z1259,Z1259⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6751 u82 82),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3253 127),(R Z7612 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4692,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1404,(R Z5514 u106 106),Z1404,Z1404⟩,⟨(R Z2502 u104 104),(R (R Z6985 u94 94) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3539,(R Z7743 u44 44),Z3539,Z3539⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4824 u72 72) u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1797,(R Z5703 u124 124),Z1797,Z1797⟩,⟨(R (R Z2779 u22 22) u38 38),Z7146,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3762⟩,⟨⟨(R u15 Z734 15),(R Z4969 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2022,Z5865,Z2022,Z2022⟩,⟨(R u127 Z3056 127),(R (R (R Z7273 u44 44) u82 82) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4031 u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4411 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1290,(R Z5177 u106 106),Z1290,Z1290⟩,⟨Z2338,(R (R Z6834 u44 44) u94 94),Z2338,Z2338⟩,⟨Z3319,(R Z7645 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4728 u120 120),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1492,(R Z5563 u120 120),Z1492,Z1492⟩,⟨(R u113 Z2532 113),(R Z7040 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3602,(R Z7762 u44 44),Z3602,Z3602⟩⟩,⟨⟨Z586,(R Z4863 u72 72),Z586,Z586⟩,⟨Z1846,Z5782,Z1846,Z1846⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z7166 u44 44),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3831⟩,⟨⟨(R u15 Z765 15),(R (R Z5014 u76 76) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2051 u38 38),(R (R (R Z6223 u52 52) u82 82) u116 116),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u63 Z3140 63),(R (R Z7304 u52 52) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4064 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4484,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1306,(R (R Z5424 u87 87) u106 106),Z1306,Z1306⟩,⟨Z2364,Z6873,Z2364,Z2364⟩,⟨Z3418,(R (R (R Z7679 u44 44) u52 52) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4753 u72 72) u87 87),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5582 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),Z7067,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3663,(R (R (R Z7800 u52 52) u104 104) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4888 u72 72) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1896 u38 38),Z5828,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2947 113),(R Z7217 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3873⟩,⟨⟨Z963,(R Z5042 u76 76),Z963,Z963⟩,⟨Z2135,Z6597,Z2135,Z2135⟩,⟨Z3196,(R (R Z7396 u52 52) u116 116),Z3196,Z3196⟩,(R (R Z4110 u76 76) u120 120)⟩⟩,⟨⟨⟨Z141,Z4632,Z141,Z141⟩,⟨Z1364,(R Z5487 u87 87),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6906 u82 82) u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3465,(R (R Z7718 u44 44) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4806 u72 72) u87 87) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1733 u38 38),(R (R Z5635 u106 106) u120 120),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2727 113),(R (R Z7121 u94 94) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3724,(R Z7829 u104 104),Z3724,Z3724⟩⟩,⟨⟨Z702,(R Z4913 u76 76),Z702,Z702⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5847 u106 106) u120 120),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2990,(R (R (R Z7241 u82 82) u94 94) u104 104),Z2990,Z2990⟩,(R Z3978 u72 72)⟩,⟨⟨(R Z1048 u22 22),(R Z5096 u87 87),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2210 u44 44),(R Z6714 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3228 u94 94),(R (R (R Z7480 u44 44) u52 52) u116 116),(R Z3228 u94 94),(R Z3228 u94 94)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4362 u87 87) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1265,Z5152,Z1265,Z1265⟩,⟨Z2312,(R (R (R Z6761 u52 52) u82 82) u116 116),Z2312,Z2312⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7618 u44 44),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4700 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z1414 20),Z5528,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2510 49),Z6997,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3557,(R Z7748 u104 104),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z513 15),(R Z4832 u72 72),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1808,Z5764,Z1808,Z1808⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z7152 u104 104),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3773⟩,⟨⟨(R u79 Z742 79),(R Z4974 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2028 u104 104),(R Z5870 u120 120),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3063 127),(R (R Z7277 u82 82) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4038 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4432,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1294,(R Z5181 u124 124),Z1294,Z1294⟩,⟨Z2344,Z6842,Z2344,Z2344⟩,⟨Z3326,(R (R Z7649 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z4737 u72 72) u76 76),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5568 u106 106),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2538 113),(R Z7044 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3620,(R (R Z7767 u52 52) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R Z590 u44 44),(R Z4867 u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5786 u120 120) u124 124),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7178 u82 82),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3848⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z5019 u76 76) u124 124),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2089,(R (R Z6439 u52 52) u116 116),Z2089,Z2089⟩,⟨(R u127 Z3154 127),(R Z7343 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4498,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1314,(R (R Z5441 u87 87) u124 124),Z1314,Z1314⟩,⟨(R u102 Z2376 102),Z6880,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3434,(R Z7688 u94 94),Z3434,Z3434⟩⟩,⟨⟨Z406,(R Z4758 u72 72),Z406,Z406⟩,⟨(R u96 (R u88 Z1652 88) 96),(R Z5586 u124 124),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u113 Z2632 113),(R Z7100 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3686,Z7807,Z3686,Z3686⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4895 u72 72) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1901 102),(R Z5833 u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2956 113),(R (R (R Z7224 u52 52) u82 82) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3878⟩,⟨⟨(R Z967 u84 84),(R Z5047 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2144,(R (R (R Z6643 u52 52) u104 104) u116 116),Z2144,Z2144⟩,⟨Z3201,(R Z7429 u44 44),Z3201,Z3201⟩,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4652 u106 106),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1371,(R (R (R Z5492 u87 87) u106 106) u124 124),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6910 u82 82) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3493,(R (R (R (R Z7724 u44 44) u52 52) u94 94) u116 116),Z3493,Z3493⟩⟩,⟨⟨Z472,(R (R (R Z4810 u72 72) u87 87) u120 120),Z472,Z472⟩,⟨(R Z1737 u38 38),Z5643,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2738 113),Z7128,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3738,(R Z7836 u44 44),Z3738,Z3738⟩⟩,⟨⟨Z712,(R (R Z4919 u76 76) u124 124),Z712,Z712⟩,⟨(R u102 Z1975 102),(R (R Z5851 u106 106) u120 120),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z3013 u124 124),(R (R Z7247 u82 82) u94 94),(R Z3013 u124 124),(R Z3013 u124 124)⟩,(R Z3993 u72 72)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z5107,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2219,(R (R Z6728 u52 52) u116 116),Z2219,Z2219⟩,⟨(R u63 Z3234 63),Z7577,(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4384,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1280,Z5168,Z1280,Z1280⟩,⟨Z2318,Z6783,Z2318,Z2318⟩,⟨(R u63 Z3269 63),(R (R Z7627 u52 52) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4712 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1452,Z5547,Z1452,Z1452⟩,⟨(R u49 Z2524 49),(R Z7011 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3572,(R Z7754 u44 44),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4836 u72 72) u124 124),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1815,(R Z5769 u106 106),Z1815,Z1815⟩,⟨(R u63 Z2811 63),(R Z7156 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3814⟩,⟨⟨(R u79 Z748 79),(R Z4978 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2037,Z5995,Z2037,Z2037⟩,⟨(R Z3094 u44 44),(R Z7282 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4044 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4452,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1298,Z5186,Z1298,Z1298⟩,⟨Z2349,(R (R Z6853 u52 52) u116 116),Z2349,Z2349⟩,⟨Z3378,(R (R Z7668 u44 44) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4743 u72 72) u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1507,Z5573,Z1507,Z1507⟩,⟨(R u49 Z2546 49),(R (R Z7048 u44 44) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3637,(R Z7776 u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4880 u72 72) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5818 u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z7187 u82 82),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,Z3859⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5033 u76 76) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2109,(R Z6529 u94 94),Z2109,Z2109⟩,⟨(R u127 Z3165 127),(R (R Z7359 u52 52) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4508 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1330,(R Z5469 u87 87),Z1330,Z1330⟩,⟨(R u102 Z2383 102),(R Z6890 u94 94),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3451,(R (R (R Z7694 u52 52) u94 94) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z434 65),(R Z4764 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5613,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R Z7107 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3704,(R (R Z7818 u44 44) u104 104),Z3704,Z3704⟩⟩,⟨⟨Z688,(R (R Z4899 u72 72) u124 124),Z688,Z688⟩,⟨(R u102 Z1956 102),(R Z5838 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2966,(R (R Z7231 u82 82) u104 104),Z2966,Z2966⟩,Z3882⟩,⟨⟨(R u20 Z978 20),(R (R Z5052 u76 76) u124 124),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2154,Z6669,Z2154,Z2154⟩,⟨Z3211,(R Z7446 u104 104),Z3211,Z3211⟩,Z4136⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4660 u106 106),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1390 u95 95),(R Z5498 u87 87),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2454,(R (R Z6929 u52 52) u116 116),Z2454,Z2454⟩,⟨Z3510,(R (R (R Z7730 u52 52) u94 94) u116 116),Z3510,Z3510⟩⟩,⟨⟨Z482,(R Z4814 u72 72),Z482,Z482⟩,⟨(R Z1762 u106 106),(R Z5651 u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2745 113),(R Z7132 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3745,(R (R (R Z7843 u44 44) u52 52) u116 116),Z3745,Z3745⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4958 u76 76) u87 87),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1980,Z5856,Z1980,Z1980⟩,⟨(R (R Z3017 u106 106) u124 124),(R (R (R Z7254 u52 52) u82 82) u116 116),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩,(R Z3999 u72 72)⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5111,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2237,Z6738,Z2237,Z2237⟩,⟨(R u63 Z3239 63),(R Z7587 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R Z4184 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4406,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1286,(R Z5173 u106 106),Z1286,Z1286⟩,⟨Z2328,(R (R Z6815 u52 52) u116 116),Z2328,Z2328⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7638 u44 44) u94 94),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z249,Z4720,Z249,Z249⟩,⟨Z1470,(R Z5559 u106 106),Z1470,Z1470⟩,⟨(R u113 Z2528 113),(R Z7027 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3579,Z7758,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z555 79),(R Z4844 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1822,(R Z5773 u106 106),Z1822,Z1822⟩,⟨(R u63 Z2824 63),(R (R Z7160 u52 52) u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3826⟩,⟨⟨(R u15 Z759 15),(R (R Z4988 u76 76) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2047,(R (R Z6091 u52 52) u116 116),Z2047,Z2047⟩,⟨Z3124,(R (R (R Z7287 u52 52) u82 82) u116 116),Z3124,Z3124⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4460 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1302,(R (R Z5190 u120 120) u124 124),Z1302,Z1302⟩,⟨Z2355,(R (R (R Z6866 u52 52) u104 104) u116 116),Z2355,Z2355⟩,⟨Z3395,(R Z7673 u44 44),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4747 u72 72) u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1522 u22 22) u32 32),Z5577,(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R u49 Z2550 49),Z7058,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3644,(R (R (R Z7788 u44 44) u52 52) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4884 u72 72) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1886,Z5823,Z1886,Z1886⟩,⟨(R u49 Z2932 49),(R Z7198 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3863⟩,⟨⟨(R u20 Z879 20),(R (R Z5038 u76 76) u106 106),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z2130 u106 106),(R (R Z6559 u52 52) u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3182,Z7387,Z3182,Z3182⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4572,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5481 u87 87) u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2390,Z6900,Z2390,Z2390⟩,⟨Z3458,(R (R (R Z7713 u44 44) u94 94) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4799 u72 72) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5628,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2705 49),(R Z7113 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3716,(R (R (R (R Z7824 u44 44) u52 52) u104 104) u116 116),Z3716,Z3716⟩⟩,⟨⟨Z692,(R (R Z4903 u72 72) u124 124),Z692,Z692⟩,⟨(R u102 Z1967 102),(R Z5843 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2979,(R Z7237 u82 82),Z2979,Z2979⟩,Z3886⟩,⟨⟨(R (R (R u20 Z995 20) u24 24) u52 52),(R Z5088 u87 87),(R (R (R u20 Z995 20) u24 24) u52 52),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨(R Z2158 u44 44),(R (R Z6691 u52 52) u116 116),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3220,(R (R Z7469 u44 44) u104 104),Z3220,Z3220⟩,Z4160⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4676,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1397,(R (R Z5504 u87 87) u124 124),Z1397,Z1397⟩,⟨Z2478,(R Z6971 u94 94),Z2478,Z2478⟩,⟨Z3521,(R (R Z7738 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z502,(R Z4820 u72 72),Z502,Z502⟩,⟨Z1788,(R Z5689 u106 106),Z1788,Z1788⟩,⟨Z2764,Z7139,Z2764,Z2764⟩,⟨Z3758,(R Z7848 u44 44),Z3758,Z3758⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4962 u76 76) u87 87),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2002,(R (R Z5860 u120 120) u124 124),Z2002,Z2002⟩,⟨(R u63 Z3024 63),(R (R Z7265 u82 82) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4020 u72 72)⟩,⟨⟨(R Z1154 u24 24),(R Z5120 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2273,Z6744,Z2273,Z2273⟩,⟨(R u127 Z3248 127),(R Z7592 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4322 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4352 u87 87),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1260,(R Z5136 u124 124),Z1260,Z1260⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6754 u82 82),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3254 127),(R (R Z7613 u44 44) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4694,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z1408 20),Z5517,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2503,(R (R (R Z6989 u52 52) u94 94) u116 116),Z2503,Z2503⟩,⟨Z3540,Z7744,Z3540,Z3540⟩⟩,⟨⟨(R Z510 u106 106),(R Z4825 u72 72),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1798,Z5704,Z1798,Z1798⟩,⟨(R u86 Z2788 86),(R Z7147 u44 44),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3763⟩,⟨⟨(R u15 Z735 15),(R Z4971 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2024 u104 104),(R (R Z5866 u120 120) u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3057 127),(R (R Z7274 u82 82) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4418,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1291,Z5178,Z1291,Z1291⟩,⟨Z2340,(R Z6835 u94 94),Z2340,Z2340⟩,⟨Z3320,Z7646,Z3320,Z3320⟩⟩,⟨⟨(R u86 Z281 86),(R Z4732 u124 124),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1493,Z5565,Z1493,Z1493⟩,⟨(R u113 Z2534 113),(R Z7041 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3603,(R (R Z7763 u52 52) u116 116),Z3603,Z3603⟩⟩,⟨⟨(R Z587 u44 44),(R Z4864 u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1848,(R Z5783 u120 120),Z1848,Z1848⟩,⟨Z2862,Z7169,Z2862,Z2862⟩,Z3832⟩,⟨⟨(R u15 Z767 15),(R Z5016 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2052 u38 38),Z6243,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 Z3151 127),Z7322,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4065 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4488 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1307,(R Z5427 u87 87),Z1307,Z1307⟩,⟨Z2367,(R (R (R Z6875 u44 44) u52 52) u116 116),Z2367,Z2367⟩,⟨Z3420,(R Z7681 u44 44),Z3420,Z3420⟩⟩,⟨⟨(R Z377 u24 24),(R Z4754 u72 72),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5583,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z7079 u52 52) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3665,(R Z7802 u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z657 79),(R Z4889 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1897,(R Z5830 u124 124),Z1897,Z1897⟩,⟨(R u113 Z2952 113),(R (R Z7220 u82 82) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3874⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5043 u76 76),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2141,(R (R Z6619 u52 52) u116 116),Z2141,Z2141⟩,⟨Z3197,Z7413,Z3197,Z3197⟩,(R (R Z4111 u76 76) u120 120)⟩⟩,⟨⟨⟨Z146,Z4636,Z146,Z146⟩,⟨Z1366,(R (R Z5488 u87 87) u106 106),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6907 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3467,(R (R (R Z7720 u52 52) u94 94) u116 116),Z3467,Z3467⟩⟩,⟨⟨Z455,(R (R Z4807 u72 72) u87 87),Z455,Z455⟩,⟨(R Z1734 u38 38),(R Z5637 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2731 113),(R (R Z7123 u44 44) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3733,(R (R (R Z7830 u52 52) u104 104) u116 116),Z3733,Z3733⟩⟩,⟨⟨Z704,(R (R Z4914 u76 76) u106 106),Z704,Z704⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z5848 u106 106) u124 124),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2998,(R (R (R Z7243 u44 44) u82 82) u94 94),Z2998,Z2998⟩,(R Z3980 u72 72)⟩,⟨⟨(R u86 Z1057 86),(R Z5098 u87 87),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2212 u44 44),(R Z6720 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3229 u94 94),(R Z7482 u44 44),(R Z3229 u94 94),(R Z3229 u94 94)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4364 u87 87) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1268,Z5153,Z1268,Z1268⟩,⟨Z2313,(R Z6763 u82 82),Z2313,Z2313⟩,⟨(R u63 Z3265 63),(R (R Z7620 u52 52) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4704 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1421 96),(R Z5529 u120 120),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u49 Z2511 49),(R (R Z6998 u52 52) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3559,(R (R Z7749 u44 44) u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z517 15),(R Z4833 u72 72),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1809,(R Z5765 u120 120),Z1809,Z1809⟩,⟨(R u102 (R u86 Z2799 86) 102),(R (R Z7153 u44 44) u104 104),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3774⟩,⟨⟨(R u79 Z743 79),(R Z4975 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2029,(R Z5871 u124 124),Z2029,Z2029⟩,⟨(R Z3068 u124 124),(R (R Z7278 u44 44) u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩,(R (R Z4039 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4440,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1295,Z5183,Z1295,Z1295⟩,⟨Z2345,(R (R Z6845 u52 52) u116 116),Z2345,Z2345⟩,⟨Z3372,Z7651,Z3372,Z3372⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z4738 u72 72) u76 76),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5569 u106 106) u120 120),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2539 113),(R Z7045 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3632,Z7768,Z3632,Z3632⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4876 u72 72) u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1866 u104 104),(R Z5787 u120 120),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2882 u24 24) u52 52),(R (R Z7181 u82 82) u104 104),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,Z3849⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5020 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2096,(R Z6495 u94 94),Z2096,Z2096⟩,⟨(R u127 Z3162 127),(R (R (R Z7350 u52 52) u94 94) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4500,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1317,(R Z5442 u87 87),Z1317,Z1317⟩,⟨Z2377,(R (R Z6881 u52 52) u116 116),Z2377,Z2377⟩,⟨Z3436,(R Z7689 u94 94),Z3436,Z3436⟩⟩,⟨⟨(R u1 Z414 1),(R Z4760 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5591 u106 106),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2633 113),(R Z7102 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3690,(R (R (R Z7809 u44 44) u52 52) u116 116),Z3690,Z3690⟩⟩,⟨⟨Z669,(R (R Z4896 u72 72) u124 124),Z669,Z669⟩,⟨(R u102 Z1905 102),Z5834,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2958 113),(R Z7226 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3879⟩,⟨⟨(R Z969 u87 87),(R (R Z5048 u76 76) u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2145,(R Z6655 u44 44),Z2145,Z2145⟩,⟨Z3203,(R (R Z7431 u52 52) u116 116),Z3203,Z3203⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4654 u106 106),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1375,(R (R Z5493 u87 87) u106 106),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6912 u44 44) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3495,(R (R Z7726 u44 44) u94 94),Z3495,Z3495⟩⟩,⟨⟨Z475,(R (R (R Z4811 u72 72) u87 87) u124 124),Z475,Z475⟩,⟨(R u102 Z1750 102),(R Z5647 u120 120),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2739 113),Z7129,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3739,Z7839,Z3739,Z3739⟩⟩,⟨⟨Z715,(R (R Z4952 u76 76) u87 87),Z715,Z715⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z5852 u106 106) u124 124),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z7251 u82 82),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩,(R Z3994 u72 72)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z5108 u106 106),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2223,(R Z6731 u82 82),Z2223,Z2223⟩,⟨(R u63 Z3235 63),(R (R Z7581 u94 94) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4178 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4396 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1282,(R Z5169 u120 120),Z1282,Z1282⟩,⟨Z2319,(R (R Z6790 u52 52) u116 116),Z2319,Z2319⟩,⟨(R u63 Z3270 63),Z7629,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4714 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1454,(R Z5548 u120 120),Z1454,Z1454⟩,⟨(R u113 Z2525 113),(R Z7018 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3575,Z7755,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z531 15),(R Z4837 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1817,(R Z5770 u106 106),Z1817,Z1817⟩,⟨(R u63 Z2814 63),(R Z7157 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3816⟩,⟨⟨(R u79 Z750 79),(R Z4981 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2038,Z6007,Z2038,Z2038⟩,⟨(R (R Z3095 u44 44) u52 52),(R (R Z7283 u44 44) u82 82),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4454,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1299,(R Z5187 u120 120),Z1299,Z1299⟩,⟨Z2351,(R Z6858 u44 44),Z2351,Z2351⟩,⟨Z3380,(R Z7669 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4744 u72 72) u76 76) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1510,(R Z5574 u120 120),Z1510,Z1510⟩,⟨(R u49 Z2547 49),(R Z7049 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3639,(R (R (R Z7779 u52 52) u104 104) u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4881 u72 72) u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5819 u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2912,(R (R Z7191 u82 82) u94 94),Z2912,Z2912⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5035 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2121,(R Z6531 u94 94),Z2121,Z2121⟩,⟨(R u127 Z3166 127),Z7361,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4512,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5470 u87 87) u120 120),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2384,Z6891,Z2384,Z2384⟩,⟨Z3452,(R Z7696 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4765 u72 72) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5614 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2645 u116 116),Z7108,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3708,(R Z7819 u104 104),Z3708,Z3708⟩⟩,⟨⟨Z689,(R Z4900 u72 72),Z689,Z689⟩,⟨(R u102 Z1957 102),(R Z5839 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2968,(R (R Z7233 u44 44) u82 82),Z2968,Z2968⟩,Z3883⟩,⟨⟨(R u20 Z984 20),(R Z5053 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2155,(R (R (R Z6679 u44 44) u52 52) u116 116),Z2155,Z2155⟩,⟨Z3214,(R Z7448 u44 44),Z3214,Z3214⟩,Z4138⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4664 u106 106) u120 120),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R Z1392 u95 95),(R Z5499 u87 87),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2475 u44 44),(R Z6941 u44 44),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3512,(R (R (R Z7731 u52 52) u94 94) u116 116),Z3512,Z3512⟩⟩,⟨⟨Z484,(R Z4816 u72 72),Z484,Z484⟩,⟨Z1765,Z5668,Z1765,Z1765⟩,⟨Z2750,Z7133,Z2750,Z2750⟩,⟨Z3747,(R Z7845 u44 44),Z3747,Z3747⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z4959 u76 76) u87 87) u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1983,(R Z5857 u120 120),Z1983,Z1983⟩,⟨Z3018,(R Z7255 u82 82),Z3018,Z3018⟩,(R Z4000 u72 72)⟩,⟨⟨(R Z1150 u24 24),(R Z5112 u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2238,(R Z6741 u104 104),Z2238,Z2238⟩,⟨(R u63 Z3241 63),Z7589,(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4408,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1287,(R Z5174 u106 106),Z1287,Z1287⟩,⟨Z2329,Z6817,Z2329,Z2329⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7639 u94 94),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4722 u120 120) u124 124),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1471,Z5560,Z1471,Z1471⟩,⟨(R u113 Z2529 113),(R (R (R Z7028 u44 44) u52 52) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3589,(R Z7759 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z556 79),(R Z4845 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1825,Z5779,Z1825,Z1825⟩,⟨(R u63 Z2826 63),Z7162,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3828⟩,⟨⟨(R u15 Z760 15),(R Z4990 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2048,Z6147,Z2048,Z2048⟩,⟨(R u63 Z3127 63),(R (R (R Z7290 u52 52) u82 82) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4061 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4464 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1303,(R Z5191 u120 120),Z1303,Z1303⟩,⟨Z2358,(R Z6868 u104 104),Z2358,Z2358⟩,⟨Z3397,Z7674,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4748 u72 72) u76 76) u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1525 u22 22),(R Z5579 u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2551 49),Z7062,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3649,(R (R Z7795 u52 52) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4885 u72 72) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1892 u38 38),Z5824,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2940 113),(R (R (R Z7199 u52 52) u82 82) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3864⟩,⟨⟨(R Z889 u22 22),(R (R (R Z5039 u76 76) u106 106) u120 120),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2131 u106 106),Z6563,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3184,(R (R (R Z7389 u44 44) u52 52) u116 116),Z3184,Z3184⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4574,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5484 u87 87),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u102 Z2394 102),(R Z6901 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3460,(R (R Z7714 u94 94) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4800 u72 72) u87 87),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5632 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),Z7114,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3718,(R (R Z7825 u44 44) u104 104),Z3718,Z3718⟩⟩,⟨⟨Z693,(R (R Z4906 u76 76) u87 87),Z693,Z693⟩,⟨(R u102 Z1968 102),(R (R Z5844 u106 106) u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2981,(R (R Z7238 u82 82) u94 94),Z2981,Z2981⟩,Z3934⟩,⟨⟨Z1023,(R Z5089 u87 87),Z1023,Z1023⟩,⟨(R Z2159 u44 44),(R (R Z6703 u52 52) u116 116),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3225 u94 94),(R (R (R Z7471 u52 52) u104 104) u116 116),(R Z3225 u94 94),(R Z3225 u94 94)⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4678,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1398,(R (R (R Z5506 u87 87) u120 120) u124 124),Z1398,Z1398⟩,⟨(R Z2479 u44 44),(R Z6977 u44 44),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3522,Z7740,Z3522,Z3522⟩⟩,⟨⟨(R Z506 u76 76),(R Z4821 u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1789,(R (R Z5690 u106 106) u120 120),Z1789,Z1789⟩,⟨(R (R Z2776 u22 22) u38 38),Z7143,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3759,(R (R Z7850 u52 52) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4963 u76 76) u87 87) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2015,(R Z5861 u120 120),Z2015,Z2015⟩,⟨(R u63 Z3025 63),(R (R Z7267 u44 44) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4024 u72 72) u106 106)⟩,⟨⟨Z1235,(R Z5124 u120 120),Z1235,Z1235⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6745 u52 52) u116 116),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u127 Z3249 127),(R (R Z7594 u52 52) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4340 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4356 u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1262,Z5149,Z1262,Z1262⟩,⟨Z2295,(R Z6758 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3257 127),(R (R (R Z7615 u52 52) u104 104) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4696,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u20 Z1409 20),(R Z5518 u120 120),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2504 u104 104),(R Z6991 u94 94),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3542,(R (R Z7745 u52 52) u116 116),Z3542,Z3542⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4828 u72 72),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1799,(R (R Z5705 u120 120) u124 124),Z1799,Z1799⟩,⟨(R u102 (R u86 Z2789 86) 102),(R (R Z7149 u52 52) u116 116),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3764⟩,⟨⟨(R u15 Z737 15),(R (R Z4972 u76 76) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2025 u104 104),(R Z5867 u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3061 127),(R (R (R (R Z7275 u52 52) u82 82) u104 104) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4420,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1292,Z5179,Z1292,Z1292⟩,⟨Z2342,(R (R (R Z6836 u52 52) u94 94) u116 116),Z2342,Z2342⟩,⟨Z3324,(R Z7647 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4733 u72 72) u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5566 u106 106),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2535 113),(R (R Z7042 u82 82) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3604,Z7765,Z3604,Z3604⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4865 u72 72) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1853,(R Z5784 u124 124),Z1853,Z1853⟩,⟨Z2873,(R (R Z7171 u52 52) u116 116),Z2873,Z2873⟩,Z3842⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z5017 u76 76),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2083,(R (R Z6283 u52 52) u116 116),Z2083,Z2083⟩,⟨(R u127 Z3152 127),(R (R Z7329 u52 52) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4066 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4492,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1308,(R (R Z5429 u87 87) u124 124),Z1308,Z1308⟩,⟨(R Z2369 u38 38),(R Z6877 u44 44),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3432,(R (R Z7682 u52 52) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R Z378 u24 24),(R Z4755 u72 72),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z5584 u120 120) u124 124),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2607 49),Z7081,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3668,(R Z7803 u44 44),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4891 u72 72) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1899 102),Z5831,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2953 113),(R (R Z7222 u44 44) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3875⟩,⟨⟨(R (R Z965 u84 84) u87 87),(R (R Z5044 u76 76) u120 120),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨Z2142,Z6625,Z2142,Z2142⟩,⟨Z3198,Z7417,Z3198,Z3198⟩,(R (R Z4114 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4640 u120 120),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1369,(R (R Z5490 u87 87) u106 106),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6908 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3488,(R Z7722 u94 94),Z3488,Z3488⟩⟩,⟨⟨Z459,(R (R Z4808 u72 72) u87 87),Z459,Z459⟩,⟨(R Z1735 u38 38),Z5638,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2732 113),(R (R (R Z7125 u52 52) u94 94) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3735,(R (R (R Z7831 u52 52) u104 104) u116 116),Z3735,Z3735⟩⟩,⟨⟨Z706,(R Z4917 u76 76),Z706,Z706⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5849 u106 106),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z3009,(R (R Z7244 u82 82) u94 94),Z3009,Z3009⟩,(R (R Z3990 u72 72) u87 87)⟩,⟨⟨(R u86 Z1058 86),(R (R Z5100 u87 87) u124 124),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2214 u44 44),Z6721,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3232 63),Z7485,(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4366 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1271,(R Z5154 u120 120),Z1271,Z1271⟩,⟨Z2316,(R Z6774 u44 44),Z2316,Z2316⟩,⟨(R u63 Z3266 63),(R (R (R Z7624 u44 44) u52 52) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4708,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z5543,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2514 49),Z7000,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3561,(R (R (R Z7751 u52 52) u104 104) u116 116),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z518 15),(R Z4834 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1813,(R Z5766 u124 124),Z1813,Z1813⟩,⟨Z2806,(R Z7154 u104 104),Z2806,Z2806⟩,Z3810⟩,⟨⟨(R u79 Z744 79),(R (R Z4976 u76 76) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2035,(R (R Z5872 u120 120) u124 124),Z2035,Z2035⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z7279 u82 82),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩,(R (R Z4040 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4444 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1296,(R Z5184 u120 120),Z1296,Z1296⟩,⟨Z2347,Z6847,Z2347,Z2347⟩,⟨Z3373,(R (R Z7657 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z300,(R (R Z4739 u72 72) u76 76),Z300,Z300⟩,⟨(R Z1499 u95 95),(R (R Z5570 u106 106) u124 124),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2540 113),(R (R Z7046 u82 82) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3633,Z7770,Z3633,Z3633⟩⟩,⟨⟨Z618,(R Z4878 u72 72),Z618,Z618⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5788 u124 124),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z2883 u24 24),(R (R Z7183 u44 44) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5031 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2104,(R Z6511 u94 94),Z2104,Z2104⟩,⟨(R u127 Z3163 127),Z7356,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4502 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1318,(R (R Z5447 u87 87) u106 106),Z1318,Z1318⟩,⟨Z2378,(R (R Z6882 u52 52) u116 116),Z2378,Z2378⟩,⟨Z3437,(R (R Z7690 u94 94) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4761 u72 72) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1659,(R Z5610 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2634 113),(R (R Z7104 u52 52) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3701,(R Z7811 u44 44),Z3701,Z3701⟩⟩,⟨⟨Z671,(R Z4897 u72 72),Z671,Z671⟩,⟨Z1923,(R (R Z5835 u120 120) u124 124),Z1923,Z1923⟩,⟨Z2961,(R (R Z7227 u82 82) u94 94),Z2961,Z2961⟩,Z3880⟩,⟨⟨(R u20 Z972 20),(R Z5050 u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2146,(R (R Z6663 u52 52) u116 116),Z2146,Z2146⟩,⟨Z3208,(R Z7434 u94 94),Z3208,Z3208⟩,(R Z4130 u87 87)⟩⟩,⟨⟨⟨Z159,(R Z4656 u106 106),Z159,Z159⟩,⟨Z1376,(R (R Z5496 u87 87) u120 120),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6913 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3496,(R (R (R Z7727 u52 52) u94 94) u116 116),Z3496,Z3496⟩⟩,⟨⟨Z478,(R (R Z4812 u72 72) u87 87),Z478,Z478⟩,⟨(R u102 Z1751 102),(R Z5648 u124 124),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2743 113),(R Z7130 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3741,(R (R Z7840 u52 52) u116 116),Z3741,Z3741⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4953 u76 76) u87 87),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1977,Z5853,Z1977,Z1977⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R Z7252 u44 44) u82 82),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩,(R Z3995 u72 72)⟩,⟨⟨(R u86 Z1112 86),Z5109,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2224,Z6735,Z2224,Z2224⟩,⟨(R u63 Z3237 63),(R (R Z7583 u44 44) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4180 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4398,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1283,(R Z5170 u124 124),Z1283,Z1283⟩,⟨Z2326,Z6808,Z2326,Z2326⟩,⟨(R u63 Z3272 63),(R (R Z7630 u52 52) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z244,(R Z4716 u124 124),Z244,Z244⟩,⟨Z1455,(R Z5549 u124 124),Z1455,Z1455⟩,⟨(R u113 Z2526 113),(R (R (R Z7019 u52 52) u104 104) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3577,(R (R Z7756 u52 52) u116 116),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4842 u72 72) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1818,(R (R Z5771 u106 106) u120 120),Z1818,Z1818⟩,⟨(R u63 Z2815 63),(R Z7158 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3817⟩,⟨⟨(R u79 Z751 79),(R (R Z4984 u76 76) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2039,(R Z6011 u44 44),Z2039,Z2039⟩,⟨(R (R Z3096 u44 44) u52 52),(R (R (R (R Z7284 u44 44) u52 52) u82 82) u116 116),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩,(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4456,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1300,(R Z5188 u124 124),Z1300,Z1300⟩,⟨Z2352,(R (R Z6860 u52 52) u116 116),Z2352,Z2352⟩,⟨Z3392,(R (R (R Z7670 u52 52) u104 104) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4745 u72 72) u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1519,(R Z5575 u124 124),Z1519,Z1519⟩,⟨(R u49 Z2548 49),(R (R (R Z7050 u52 52) u82 82) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3641,(R Z7781 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z631 15),(R Z4882 u72 72),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1871,(R (R Z5820 u106 106) u120 120),Z1871,Z1871⟩,⟨(R u49 Z2920 49),(R (R Z7195 u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5036 u76 76) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2122,Z6535,Z2122,Z2122⟩,⟨Z3175,(R (R (R Z7380 u52 52) u104 104) u116 116),Z3175,Z3175⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4564 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5471 u87 87) u124 124),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u102 Z2388 102),(R Z6894 u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3455,(R (R (R Z7702 u52 52) u94 94) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4766 u72 72) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5616,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,(R Z7111 u104 104),Z2700,Z2700⟩,⟨Z3710,(R Z7822 u104 104),Z3710,Z3710⟩⟩,⟨⟨Z690,(R (R (R Z4901 u72 72) u120 120) u124 124),Z690,Z690⟩,⟨(R u102 Z1958 102),(R (R Z5840 u106 106) u120 120),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2977,(R Z7234 u82 82),Z2977,Z2977⟩,Z3884⟩,⟨⟨(R (R u20 Z991 20) u24 24),(R (R (R Z5054 u76 76) u120 120) u124 124),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z2156,(R (R (R Z6680 u44 44) u52 52) u116 116),Z2156,Z2156⟩,⟨Z3215,(R (R Z7450 u52 52) u116 116),Z3215,Z3215⟩,Z4140⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4668 u106 106) u124 124),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1393 u95 95),(R (R Z5501 u87 87) u124 124),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2476 u44 44),(R Z6960 u94 94),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3515,(R Z7734 u104 104),Z3515,Z3515⟩⟩,⟨⟨Z485,(R Z4818 u72 72),Z485,Z485⟩,⟨Z1782,(R Z5669 u120 120),Z1782,Z1782⟩,⟨Z2753,(R (R Z7134 u52 52) u116 116),Z2753,Z2753⟩,⟨Z3749,(R (R (R Z7846 u44 44) u52 52) u116 116),Z3749,Z3749⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4960 u76 76) u87 87),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1989,(R Z5858 u124 124),Z1989,Z1989⟩,⟨(R u63 Z3019 63),(R Z7256 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4002 u72 72)⟩,⟨⟨(R Z1151 u24 24),(R Z5113 u124 124),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2240,Z6742,Z2240,Z2240⟩,⟨(R u63 Z3242 63),(R Z7590 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R Z4318 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4409 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1288,(R (R Z5175 u106 106) u120 120),Z1288,Z1288⟩,⟨Z2330,(R Z6824 u44 44),Z2330,Z2330⟩,⟨Z3317,(R (R (R Z7640 u52 52) u94 94) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4724 u120 120) u124 124),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1490,Z5561,Z1490,Z1490⟩,⟨(R u113 Z2530 113),(R Z7037 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3595,(R (R (R Z7760 u44 44) u52 52) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z557 79),(R Z4860 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1831,(R Z5780 u120 120),Z1831,Z1831⟩,⟨(R u127 Z2846 127),(R Z7163 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3829⟩,⟨⟨(R u15 Z762 15),(R Z4998 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2049,(R Z6151 u44 44),Z2049,Z2049⟩,⟨(R u63 Z3128 63),(R (R (R Z7291 u52 52) u82 82) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4062 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4468,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1304,(R Z5418 u87 87),Z1304,Z1304⟩,⟨Z2360,(R Z6869 u44 44),Z2360,Z2360⟩,⟨Z3399,Z7677,Z3399,Z3399⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R Z4749 u72 72) u76 76) u124 124),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1526 u22 22) u32 32),Z5580,(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u113 Z2572 113),(R (R Z7065 u52 52) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3656,(R Z7797 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4886 u72 72) u106 106) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1893 u38 38),(R Z5826 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2943 113),(R Z7215 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3866⟩,⟨⟨Z917,(R (R (R Z5040 u76 76) u106 106) u124 124),Z917,Z917⟩,⟨(R Z2133 u106 106),Z6565,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3194,(R (R Z7392 u52 52) u116 116),Z3194,Z3194⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4624 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1341,(R (R Z5485 u87 87) u120 120),Z1341,Z1341⟩,⟨(R Z2397 u106 106),(R Z6902 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3463,(R (R (R (R Z7715 u52 52) u94 94) u104 104) u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4803 u72 72) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5633 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),(R (R Z7115 u52 52) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3719,(R (R Z7826 u44 44) u104 104),Z3719,Z3719⟩⟩,⟨⟨Z694,(R Z4907 u76 76),Z694,Z694⟩,⟨(R u102 Z1969 102),(R (R Z5845 u106 106) u124 124),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2984,(R (R Z7239 u82 82) u94 94),Z2984,Z2984⟩,(R (R Z3974 u72 72) u76 76)⟩,⟨⟨Z1038,(R Z5094 u87 87),Z1038,Z1038⟩,⟨(R Z2162 u44 44),(R (R Z6707 u52 52) u116 116),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3226 u94 94),(R Z7473 u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4680,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u20 Z1402 20),(R (R Z5507 u87 87) u120 120),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2492,(R (R Z6979 u52 52) u116 116),Z2492,Z2492⟩,⟨Z3524,(R Z7741 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4822 u72 72),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1791,Z5694,Z1791,Z1791⟩,⟨(R (R Z2777 u22 22) u38 38),Z7144,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3760,(R (R Z7852 u52 52) u116 116),Z3760,Z3760⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4964 u76 76) u87 87) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2016,(R Z5863 u120 120),Z2016,Z2016⟩,⟨(R u63 Z3036 63),(R (R (R Z7269 u52 52) u82 82) u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4028 u72 72)⟩,⟨⟨Z1236,(R Z5125 u124 124),Z1236,Z1236⟩,⟨(R (R Z2290 u76 76) u106 106),Z6747,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3250 127),(R (R Z7602 u52 52) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R Z4342 u87 87) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4360 u87 87) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1264,(R Z5150 u106 106),Z1264,Z1264⟩,⟨Z2300,(R (R Z6759 u44 44) u82 82),Z2300,Z2300⟩,⟨(R u127 Z3260 127),(R Z7617 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4698 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1410,Z5522,Z1410,Z1410⟩,⟨(R Z2505 u104 104),(R Z6996 u44 44),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3553,Z7747,Z3553,Z3553⟩⟩,⟨⟨Z512,(R (R Z4831 u72 72) u106 106),Z512,Z512⟩,⟨Z1800,Z5763,Z1800,Z1800⟩,⟨(R u86 Z2797 86),Z7151,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3765⟩,⟨⟨(R u15 Z741 15),(R Z4973 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2027 u104 104),(R (R Z5869 u120 120) u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3062 127),(R (R Z7276 u82 82) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4036 u72 72)⟩⟩,⟨⟨⟨Z35,Z4424,Z35,Z35⟩,⟨Z1293,(R Z5180 u120 120),Z1293,Z1293⟩,⟨Z2343,(R Z6838 u94 94),Z2343,Z2343⟩,⟨Z3325,Z7648,Z3325,Z3325⟩⟩,⟨⟨(R u102 Z291 102),(R (R (R Z4736 u72 72) u76 76) u87 87),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5567 u106 106),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2537 113),(R Z7043 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3613,(R (R Z7766 u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4866 u72 72) u124 124),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1859,Z5785,Z1859,Z1859⟩,⟨(R Z2880 u52 52),(R (R Z7177 u82 82) u94 94),(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3847⟩,⟨⟨(R u79 Z788 79),(R (R Z5018 u76 76) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2084,(R (R Z6339 u52 52) u116 116),Z2084,Z2084⟩,⟨(R u127 Z3153 127),(R (R Z7340 u52 52) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4067 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4496,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1312,(R Z5439 u87 87),Z1312,Z1312⟩,⟨(R Z2372 u38 38),(R (R Z6878 u52 52) u116 116),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3433,(R (R Z7686 u52 52) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R Z379 u24 24),(R Z4756 u72 72),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5585 u120 120),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2610 49),(R Z7096 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3680,Z7804,Z3680,Z3680⟩⟩,⟨⟨(R u79 Z659 79),(R Z4894 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1900 102),(R Z5832 u120 120),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2955 113),(R Z7223 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3876⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5046 u76 76),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2143,(R (R (R Z6641 u52 52) u104 104) u116 116),Z2143,Z2143⟩,⟨Z3200,Z7422,Z3200,Z3200⟩,(R (R Z4116 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4648,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1370,(R (R (R Z5491 u87 87) u106 106) u120 120),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6909 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3491,(R (R Z7723 u44 44) u94 94),Z3491,Z3491⟩⟩,⟨⟨Z471,(R (R Z4809 u72 72) u87 87),Z471,Z471⟩,⟨Z1736,(R Z5640 u120 120),Z1736,Z1736⟩,⟨(R u113 Z2733 113),(R Z7127 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3737,(R Z7833 u44 44),Z3737,Z3737⟩⟩,⟨⟨Z710,(R (R Z4918 u76 76) u120 120),Z710,Z710⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R (R Z5850 u106 106) u120 120) u124 124),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R (R (R Z7245 u52 52) u82 82) u94 94) u116 116),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,(R (R Z3992 u72 72) u87 87)⟩,⟨⟨(R Z1075 u87 87),Z5105,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2217,Z6727,Z2217,Z2217⟩,⟨(R u63 Z3233 63),(R Z7567 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4368 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1274,Z5156,Z1274,Z1274⟩,⟨Z2317,(R (R Z6776 u52 52) u116 116),Z2317,Z2317⟩,⟨(R u63 Z3267 63),(R Z7626 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4710 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1447,(R Z5544 u106 106),Z1447,Z1447⟩,⟨(R u49 Z2518 49),Z7010,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3564,(R Z7753 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4835 u72 72) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1814,Z5767,Z1814,Z1814⟩,⟨(R u63 Z2808 63),(R (R (R Z7155 u52 52) u104 104) u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3813⟩,⟨⟨(R u79 Z747 79),(R (R Z4977 u76 76) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2036,Z5991,Z2036,Z2036⟩,⟨(R Z3093 u52 52),(R (R (R Z7280 u52 52) u82 82) u116 116),(R Z3093 u52 52),(R Z3093 u52 52)⟩,(R (R Z4042 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4448,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1297,(R Z5185 u124 124),Z1297,Z1297⟩,⟨Z2348,(R Z6851 u44 44),Z2348,Z2348⟩,⟨Z3375,(R Z7662 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4741 u72 72) u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1506,(R Z5571 u106 106),Z1506,Z1506⟩,⟨Z2541,(R Z7047 u82 82),Z2541,Z2541⟩,⟨Z3635,Z7775,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z620 15),(R Z4879 u72 72),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1868 u116 116),(R Z5817 u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2884 u24 24) u52 52),(R (R (R Z7185 u52 52) u82 82) u116 116),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,Z3858⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5032 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2107,(R (R (R Z6523 u52 52) u94 94) u116 116),Z2107,Z2107⟩,⟨(R u127 Z3164 127),(R Z7357 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4504 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1324,(R (R Z5466 u87 87) u106 106),Z1324,Z1324⟩,⟨(R u102 Z2382 102),(R Z6884 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3439,(R (R Z7692 u44 44) u94 94),Z3439,Z3439⟩⟩,⟨⟨(R u1 Z426 1),(R Z4763 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5612,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),Z7106,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3703,Z7814,Z3703,Z3703⟩⟩,⟨⟨Z679,(R (R Z4898 u72 72) u120 120),Z679,Z679⟩,⟨(R u102 Z1955 102),(R Z5836 u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2965,(R Z7228 u82 82),Z2965,Z2965⟩,Z3881⟩,⟨⟨(R u20 Z973 20),(R (R Z5051 u76 76) u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2153,Z6667,Z2153,Z2153⟩,⟨Z3209,(R (R (R Z7441 u52 52) u94 94) u116 116),Z3209,Z3209⟩,(R Z4132 u87 87)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4658 u106 106),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1377,(R (R Z5497 u87 87) u124 124),Z1377,Z1377⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6914 u52 52) u82 82) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3508,(R Z7729 u94 94),Z3508,Z3508⟩⟩,⟨⟨Z480,(R Z4813 u72 72),Z480,Z480⟩,⟨(R u102 Z1757 102),(R (R Z5650 u120 120) u124 124),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2744 113),Z7131,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3742,(R (R Z7841 u52 52) u116 116),Z3742,Z3742⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4956 u76 76) u87 87),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1978,(R Z5855 u124 124),Z1978,Z1978⟩,⟨(R Z3016 u106 106),(R Z7253 u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z3998 u72 72)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z5110,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2236,(R Z6737 u94 94),Z2236,Z2236⟩,⟨(R u63 Z3238 63),(R (R (R Z7585 u52 52) u94 94) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4182 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4400,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1285,(R Z5172 u106 106),Z1285,Z1285⟩,⟨Z2327,(R Z6813 u44 44),Z2327,Z2327⟩,⟨(R u127 Z3293 127),(R (R Z7631 u52 52) u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z247,Z4718,Z247,Z247⟩,⟨Z1456,Z5550,Z1456,Z1456⟩,⟨(R u113 Z2527 113),(R Z7022 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3578,Z7757,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z551 79),(R Z4843 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1819,(R (R Z5772 u106 106) u124 124),Z1819,Z1819⟩,⟨(R u63 Z2821 63),Z7159,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3823⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4987 u76 76),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2040,(R (R Z6019 u52 52) u116 116),Z2040,Z2040⟩,⟨(R (R Z3097 u44 44) u52 52),(R (R Z7286 u44 44) u82 82),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4458 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1301,Z5189,Z1301,Z1301⟩,⟨Z2354,(R Z6865 u104 104),Z2354,Z2354⟩,⟨Z3394,(R Z7672 u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4746 u72 72) u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1521 u22 22) u32 32),Z5576,(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u49 Z2549 49),(R Z7052 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3642,Z7786,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4883 u72 72) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1885,(R (R Z5821 u106 106) u124 124),Z1885,Z1885⟩,⟨(R u49 Z2921 49),(R (R Z7197 u44 44) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3862⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5037 u76 76) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2125,(R Z6551 u44 44),Z2125,Z2125⟩,⟨Z3177,(R Z7382 u104 104),Z3177,Z3177⟩,(R Z4102 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4568,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1337 u94 94),(R Z5472 u87 87),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u102 Z2389 102),(R (R Z6898 u52 52) u116 116),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3456,(R (R (R Z7709 u52 52) u94 94) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z441 65),(R Z4767 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5625 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2701 49),Z7112,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3713,(R (R Z7823 u44 44) u104 104),Z3713,Z3713⟩⟩,⟨⟨Z691,(R (R Z4902 u72 72) u120 120),Z691,Z691⟩,⟨(R u102 Z1959 102),(R Z5842 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2978,(R (R (R Z7235 u52 52) u82 82) u116 116),Z2978,Z2978⟩,Z3885⟩,⟨⟨(R (R (R u20 Z992 20) u24 24) u52 52),(R (R Z5055 u76 76) u120 120),(R (R (R u20 Z992 20) u24 24) u52 52),(R (R (R u20 Z992 20) u24 24) u52 52)⟩,⟨(R Z2157 u44 44),(R Z6685 u44 44),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3217,(R Z7468 u104 104),Z3217,Z3217⟩,Z4144⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4672 u106 106),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1394,(R (R Z5503 u87 87) u120 120),Z1394,Z1394⟩,⟨(R Z2477 u44 44),(R Z6966 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3517,Z7737,Z3517,Z3517⟩⟩,⟨⟨Z491,(R (R Z4819 u72 72) u106 106),Z491,Z491⟩,⟨Z1787,(R Z5688 u106 106),Z1787,Z1787⟩,⟨Z2755,Z7136,Z2755,Z2755⟩,⟨Z3756,(R (R (R Z7847 u44 44) u52 52) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4961 u76 76) u87 87),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2001,Z5859,Z2001,Z2001⟩,⟨(R u63 Z3023 63),(R (R (R Z7262 u52 52) u82 82) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4004 u72 72)⟩,⟨⟨(R Z1153 u24 24),Z5114,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,(R Z6743 u44 44),Z2241,Z2241⟩,⟨(R u63 Z3247 63),Z7591,(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4320 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4410 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1289,(R (R Z5176 u106 106) u124 124),Z1289,Z1289⟩,⟨Z2331,(R (R Z6826 u52 52) u116 116),Z2331,Z2331⟩,⟨Z3318,(R Z7642 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4726 u120 120),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1491,Z5562,Z1491,Z1491⟩,⟨(R u113 Z2531 113),(R Z7038 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3598,(R Z7761 u44 44),Z3598,Z3598⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4861 u72 72) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5781 u124 124),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u127 Z2849 127),(R (R (R Z7164 u44 44) u52 52) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3830⟩,⟨⟨(R u15 Z763 15),(R (R Z4999 u76 76) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2050,(R (R Z6159 u52 52) u116 116),Z2050,Z2050⟩,⟨(R u63 Z3138 63),(R Z7292 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R (R Z4063 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4476,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1305,(R Z5421 u87 87),Z1305,Z1305⟩,⟨Z2361,Z6870,Z2361,Z2361⟩,⟨Z3417,(R Z7678 u44 44),Z3417,Z3417⟩⟩,⟨⟨Z366,(R (R Z4750 u72 72) u76 76),Z366,Z366⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5581 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2573 113),Z7066,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3661,(R (R Z7798 u44 44) u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4887 u72 72) u106 106) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1894 u38 38),Z5827,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2946 113),(R (R Z7216 u82 82) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3868⟩,⟨⟨(R u20 Z922 20),(R (R Z5041 u76 76) u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2134 u106 106),(R (R Z6591 u52 52) u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3195,(R (R Z7395 u52 52) u116 116),Z3195,Z3195⟩,(R (R Z4109 u76 76) u120 120)⟩⟩,⟨⟨⟨Z139,Z4628,Z139,Z139⟩,⟨Z1363,(R (R Z5486 u87 87) u124 124),Z1363,Z1363⟩,⟨Z2401,(R Z6905 u82 82),Z2401,Z2401⟩,⟨Z3464,(R (R Z7717 u94 94) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4805 u72 72) u87 87),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1712,(R Z5634 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2719 49),Z7117,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3722,(R (R (R Z7827 u52 52) u104 104) u116 116),Z3722,Z3722⟩⟩,⟨⟨Z695,(R Z4911 u76 76),Z695,Z695⟩,⟨(R u102 Z1970 102),(R Z5846 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2987,(R (R Z7240 u82 82) u94 94),Z2987,Z2987⟩,(R (R Z3976 u72 72) u76 76)⟩,⟨⟨(R Z1046 u22 22),(R (R Z5095 u87 87) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2189,Z6713,Z2189,Z2189⟩,⟨(R Z3227 u94 94),Z7478,(R Z3227 u94 94),(R Z3227 u94 94)⟩,Z4166⟩⟩,⟨⟨⟨Z194,(R Z4684 u120 120),Z194,Z194⟩,⟨(R u20 Z1403 20),(R (R Z5508 u87 87) u124 124),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2493,(R Z6982 u94 94),Z2493,Z2493⟩,⟨Z3536,Z7742,Z3536,Z3536⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4823 u72 72) u120 120),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1796,(R Z5702 u120 120),Z1796,Z1796⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7145 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3761⟩,⟨⟨(R u15 Z732 15),(R (R Z4965 u76 76) u87 87),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2019,(R Z5864 u124 124),Z2019,Z2019⟩,⟨(R u63 Z3037 63),(R (R Z7272 u82 82) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4029 u72 72)⟩,⟨⟨Z1248,Z5134,Z1248,Z1248⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6748 u82 82),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3251 127),(R (R Z7609 u52 52) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R Z4344 u87 87) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25367 ok25367)
