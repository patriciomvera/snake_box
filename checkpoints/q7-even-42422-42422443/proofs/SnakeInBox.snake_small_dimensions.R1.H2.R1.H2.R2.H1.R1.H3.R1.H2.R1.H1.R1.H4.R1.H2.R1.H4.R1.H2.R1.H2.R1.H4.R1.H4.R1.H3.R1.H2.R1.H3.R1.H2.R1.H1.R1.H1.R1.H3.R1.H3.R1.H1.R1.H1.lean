import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s31609 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277149) (lf 1044912086343516172) (lf 90117)) (node (lf 6778429477) (lf 136350381572208) (lf 990902976481296458) (lf 6778429477)) (node (lf 1663051) (lf 981879282807144492) (lf 1663051) (lf 1663051)) (node (lf 8255348851) (lf 909804096918732812) (lf 8255348851) (lf 8255348851))) (node (node (lf 11476787339) (lf 107212048007184) (lf 972875385979420692) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 79170474967056) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12617996332616565440534) (lf 837768491838160948) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8255332411) (lf 882806688410271800) (lf 8255332411) (lf 8255332411))) (node (node (lf 3422773267) (lf 107213927022636) (lf 909834881834975268) (lf 3422773267)) (node (lf 93694038668630720082395158) (lf 117653516124184) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2105565) (lf 102262098165818) (lf 2105565) (lf 2105565)) (node (lf 2105593) (lf 909804099670196236) (lf 2105593) (lf 2105593))) (node (node (lf 51131384569877) (lf 864793393975787578) (lf 7748515317645549535288) (lf 51131384569877)) (node (lf 68723570810909) (lf 85767007830044) (lf 68723570810909) (lf 68723570810909)) (node (lf 8121032777) (lf 117653516222540) (lf 8121032777) (lf 8121032777)) (node (lf 3309875) (lf 909828288926007352) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1335435) (lf 3457393) (lf 7231952416195958210572) (lf 1335435)) (node (lf 7046750245) (lf 981863889643962384) (lf 8707908158857985982556) (lf 7046750245)) (node (lf 42336231399437) (lf 981879284283686956) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528306045013) (lf 891794096455729172) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 81000834017453136196747268) (lf 98966985670680) (lf 972885281584218132) (lf 81000834017453136196747268)) (node (lf 12886327468) (lf 85767007469592) (lf 12886327468) (lf 12886327468)) (node (lf 1108003719927611542) (lf 1135006070465953844) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926889558077) (lf 12818743356) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 46732801187861) (lf 95668450803758) (lf 127551134302244) (lf 46732801187861)) (node (lf 35737953542169) (lf 7516880920) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990887) (lf 105558754000960) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 118757189025812) (lf 3457297) (lf 3457297))) (node (node (lf 990879889489084556) (lf 105558217064483) (lf 990899676335603772) (lf 990879889489084556)) (node (lf 11806208975238779568160) (lf 1134992876326518812) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906726059) (lf 138546787516500) (lf 15906726059) (lf 15906726059)) (node (lf 3408193) (lf 909834885995774020) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 882782500563746828) (lf 13221601413)) (node (lf 90068884532266470469812234) (lf 774698308261478416) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040714439) (lf 837765193303277614) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 107758515421220) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154255887) (lf 136350381572120) (lf 118757188861972) (lf 3154255887)) (node (lf 1089973376486105250) (lf 95665028186136) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 120410684874907) (lf 9298276004821570879540) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606910172) (lf 990900776048754758) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 5838921751) (lf 837768497676632116) (lf 945847188998209574) (lf 5838921751)) (node (lf 33539064487979) (lf 9150359765465805717532) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 981890277923520576) (lf 7315693637) (lf 7315693637)) (node (lf 3473693) (lf 129751499767844) (lf 3473693) (lf 3473693))) (node (node (lf 1564833) (lf 119859854393416) (lf 8117459212916736180292) (lf 1564833)) (node (lf 1728707) (lf 810742496027377708) (lf 1728707) (lf 1728707)) (node (lf 110016824881924623630434348) (lf 9127321660) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3457353) (lf 1062960571861532746) (lf 3457353) (lf 3457353)))) (node (node (node (lf 79174032212100) (lf 13086670883) (lf 1062926485658894348) (lf 79174032212100)) (node (lf 59927477723179) (lf 864770297587744784) (lf 59927477723179) (lf 59927477723179)) (node (lf 981902380672499858) (lf 927837186387722286) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775456473) (lf 990883183862710310) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1224996691971784716) (lf 107212853313564) (lf 97860561813540) (lf 1224996691971784716)) (node (lf 64325524332597) (lf 7516635160) (lf 64325524332597) (lf 64325524332597)) (node (lf 51132995575837) (lf 5637767222) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056439) (lf 127557845188703) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 107214866432054) (lf 97864319991858) (lf 10537361547)) (node (lf 35738222026781) (lf 85766739247132) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577798375) (lf 113255335444552) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 93467615658026) (lf 3162411) (lf 3162411))) (node (node (lf 1319069) (lf 1135020368882270286) (lf 8707854102468317904964) (lf 1319069)) (node (lf 47834057990151) (lf 1135001672419295276) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449731119) (lf 9127755871) (lf 7449731119) (lf 7449731119)) (node (lf 3342675) (lf 6124985642184786214924) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 155659) (lf 3162467) (lf 747674507984289804) (lf 155659)) (node (lf 3154436103) (lf 702640708586242064) (lf 1062968273408983122) (lf 3154436103)) (node (lf 99740291233317385855918146) (lf 927836086473424940) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7986896947) (lf 118756651819020) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624500363) (lf 981874338628845584) (lf 7748461254658811691028) (lf 13624500363)) (node (lf 11745452175) (lf 1134986279256686608) (lf 11745452175) (lf 11745452175)) (node (lf 135804250415315) (lf 9297996781644673400884) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599003) (lf 990893079467360312) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013707411) (lf 927848737165393964) (lf 1062957271447273508) (lf 12013707411)) (node (lf 1515577) (lf 113254932774936) (lf 1515577) (lf 1515577)) (node (lf 140752254075040) (lf 981886979388571706) (lf 140752254075040) (lf 140752254075040)) (node (lf 3187075) (lf 1044912088491556876) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280084) (lf 927843788759089210) (lf 8117477220718175928376) (lf 85837127663781805736280084)) (node (lf 95509714816837451367415836) (lf 85769423749148) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 136355080093924) (lf 117655261069388) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473719) (lf 1044936277747367992) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 8707691942095406694412) (lf 7158066364012550996100)) (node (lf 1333122668064718884) (lf 6346382602065745772560) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 59929625468997) (lf 810743594062610478) (lf 59929625468997) (lf 59929625468997)) (node (lf 112434676557187077582389300) (lf 118757188689940) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 86321394720901) (lf 107215269134360) (lf 7453376399873705295892) (lf 86321394720901)) (node (lf 12886311056) (lf 810742494416699416) (lf 12886311056) (lf 12886311056)) (node (lf 51133398278219) (lf 1116991671688069172) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 945863680263340100) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 99516339626117) (lf 878307492130979886) (lf 8560054953404329705510) (lf 99516339626117)) (node (lf 66524279119897) (lf 138546787516440) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925315) (lf 1135012667535720512) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 81372988211220) (lf 3277077) (lf 3277077))) (node (node (lf 270359) (lf 927848738507571264) (lf 111058459639868) (lf 270359)) (node (lf 11806492703664705568800) (lf 9298275991627431346204) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846250155) (lf 76974941528076) (lf 16846250155) (lf 16846250155)) (node (lf 3522881) (lf 1044942874817134660) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 8707773006888699510796) (lf 2617368583)) (node (lf 129205167038635) (lf 783705505637187600) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695889) (lf 864786791067549742) (lf 1695889) (lf 1695889)) (node (lf 16577880279) (lf 111057050353700) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 878296495806578716) (lf 8707908119275567382548) (lf 9731956871)) (node (lf 1482805) (lf 98960878764056) (lf 1482805) (lf 1482805)) (node (lf 990912328639266970) (lf 105557948629046) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1056887) (lf 118760812568650) (lf 1056887) (lf 1056887))) (node (node (lf 10330428900450345598996) (lf 107214463926324) (lf 1044928579018129450) (lf 10330428900450345598996)) (node (lf 94905178124558541550600218) (lf 783712102706954268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6778560549) (lf 963875880890449984) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 828753600028540966) (lf 3440927) (lf 3440927))) (node (node (lf 1237135) (lf 13086916684) (lf 8560199085085080240196) (lf 1237135)) (node (lf 46734412128261) (lf 8043591158634331406380) (lf 46734412128261) (lf 46734412128261)) (node (lf 139104127590573) (lf 108864470057030) (lf 139104127590573) (lf 139104127590573)) (node (lf 3293515) (lf 1062964969908043858) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9664798854) (lf 734172510832263184) (lf 882786895388770324) (lf 9664798854)) (node (lf 59926403915789) (lf 837748700628860944) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045651) (lf 1116988373153251374) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303956185273) (lf 105014769451050) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187983) (lf 89620667564060) (lf 97864319909924) (lf 1187983)) (node (lf 33538661720085) (lf 102259682131992) (lf 33538661720085) (lf 33538661720085)) (node (lf 12839352759550854397980) (lf 138546787287094) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2023615) (lf 1044956066809110620) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 10939367478) (lf 909824989048946738) (lf 14698111123)) (node (lf 68723570860085) (lf 7084387479601361141788) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911015) (lf 7516880968) (lf 16040911015) (lf 16040911015)) (node (lf 3391789) (lf 1044928581165973546) (lf 3391789) (lf 3391789))) (node (node (lf 1335331) (lf 10939662420) (lf 1062957271984472132) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 837764094328520748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911023) (lf 76972189581324) (lf 16040911023) (lf 16040911023)) (node (lf 3408215) (lf 8117234002149041668108) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 765688906493804556) (lf 1204357)) (node (lf 56628540203047) (lf 79168461275152) (lf 990907374527807570) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 1135001672419475500) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880243) (lf 1062954524816015372) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957921293) (lf 1116982327450206224) (lf 882786895388966932) (lf 24740957921293)) (node (lf 96218744414351) (lf 1116971880479064080) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415255) (lf 864790092018352180) (lf 135804250415255) (lf 135804250415255)) (node (lf 16846250203) (lf 107758515421244) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013756563) (lf 981891932693938220) (lf 118761349333028) (lf 12013756563)) (node (lf 66524279136309) (lf 7516815384) (lf 66524279136309) (lf 66524279136309)) (node (lf 942187) (lf 102262098264122) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 747678911131074580) (lf 3326211) (lf 3326211))) (node (node (lf 121506572230797) (lf 981891933633462330) (lf 8560280143281303289912) (lf 121506572230797)) (node (lf 516155) (lf 85767544733724) (lf 516155) (lf 516155)) (node (lf 7315742795) (lf 136347495825484) (lf 7315742795) (lf 7315742795)) (node (lf 3391803) (lf 108860778528828) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3342709) (lf 1062926485121630220) (lf 4630618117)) (node (lf 32438747504683) (lf 702640711807500304) (lf 32438747504683) (lf 32438747504683)) (node (lf 12249124504285601153092) (lf 810743596075876398) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 112434676557187076642734132) (lf 105014769303588) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 702640716170477700) (lf 113260637044760) (lf 8117477200926966628372) (lf 702640716170477700)) (node (lf 63225878470707) (lf 94563100622872) (lf 63225878470707) (lf 63225878470707)) (node (lf 104576584825608357357961242) (lf 98963563380788) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672121417788) (lf 1044942878508122180) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 98966046916740) (lf 95668451049518) (lf 801732000922091558) (lf 98966046916740)) (node (lf 8120639513) (lf 774704901438930972) (lf 8120639513) (lf 8120639513)) (node (lf 1597603) (lf 981890277923455040) (lf 1597603) (lf 1597603)) (node (lf 3408153) (lf 101164197019684) (lf 3408153) (lf 3408153))) (node (node (lf 221199) (lf 105564055928896) (lf 14496464956) (lf 221199)) (node (lf 1597507) (lf 783720898263105580) (lf 1597507) (lf 1597507)) (node (lf 68726792478765) (lf 9127583780) (lf 68726792478765) (lf 68726792478765)) (node (lf 3260741) (lf 990900778800218182) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208302727) (lf 3539325) (lf 1044953870201847820) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 7084360451406527102992) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 63228026200147) (lf 95665028399150) (lf 63228026200147) (lf 63228026200147)) (node (lf 70926621122665) (lf 120959097602084) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892706443) (lf 89620667088924) (lf 91263491948580) (lf 13892706443)) (node (lf 33538661834789) (lf 1116991671687872536) (lf 33538661834789) (lf 33538661834789)) (node (lf 1810525) (lf 1116998268757737526) (lf 1810525) (lf 1810525)) (node (lf 1007727) (lf 118761349439570) (lf 1007727) (lf 1007727))) (node (node (lf 1261038684137005078) (lf 98966986162228) (lf 990885384295252010) (lf 1261038684137005078)) (node (lf 138001260044443) (lf 6862999529118679597084) (lf 138001260044443) (lf 138001260044443)) (node (lf 129757943210180) (lf 9298276011418640646208) (lf 129757943210180) (lf 129757943210180)) (node (lf 3178789) (lf 909818393321357350) (lf 3178789) (lf 3178789))) (node (node (lf 2214830105) (lf 13087146060) (lf 8560235113882099269700) (lf 2214830105)) (node (lf 15302435010) (lf 837764092583657516) (lf 15302435010) (lf 15302435010)) (node (lf 138554371817644) (lf 115457848500306) (lf 138554371817644) (lf 138554371817644)) (node (lf 3408207) (lf 129756868706412) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2885787659) (lf 783715955024183312) (lf 1044916484390027284) (lf 2885787659)) (node (lf 11611234445) (lf 864770298930003984) (lf 11611234445) (lf 11611234445)) (node (lf 64327135158293) (lf 9298276001523035996206) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315186360) (lf 118758665084970) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10805715085) (lf 783720904101576748) (lf 101162854842404) (lf 10805715085)) (node (lf 101716973740181) (lf 105558217064472) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832853149) (lf 864793387868880954) (lf 14832853149) (lf 14832853149)) (node (lf 8658067569) (lf 666609719791747084) (lf 8658067569) (lf 8658067569))) (node (node (lf 8043618171440365453450) (lf 119857706909750) (lf 882806686598266936) (lf 8043618171440365453450)) (node (lf 35738221977645) (lf 837755300114546716) (lf 35738221977645) (lf 35738221977645)) (node (lf 9076870068535266164902) (lf 1135024762163740744) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408175) (lf 882803392626851890) (lf 3408175) (lf 3408175))) (node (node (lf 417827) (lf 138551552344148) (lf 990900777458040902) (lf 417827)) (node (lf 1035945575865442498) (lf 864785691555921964) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 70926084186217) (lf 860288693293219852) (lf 70926084186217) (lf 70926084186217)) (node (lf 3539287) (lf 747674506507878412) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 801717703512834060) (lf 1204359)) (node (lf 126455515504802) (lf 79169937670160) (lf 120960775520348) (lf 126455515504802)) (node (lf 1053962173196812426) (lf 94565516869676) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1126035163082014898) (lf 81370236092436) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 42334217805837) (lf 94568939094040) (lf 1062930883168141332) (lf 42334217805837)) (node (lf 11745468561) (lf 85765531074584) (lf 11745468561) (lf 11745468561)) (node (lf 1108004270019068102) (lf 927840484519903284) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2072701) (lf 120959097602108) (lf 2072701) (lf 2072701))) (node (node (lf 15944596496389) (lf 1116987273641484332) (lf 129756868476964) (lf 15944596496389)) (node (lf 3825655833) (lf 963883575726948376) (lf 3825655833) (lf 3825655833)) (node (lf 1990885) (lf 1135009369001164858) (lf 1990885) (lf 1990885)) (node (lf 3326221) (lf 81372987752468) (lf 3326221) (lf 3326221))) (node (node (lf 121506572181645) (lf 1135009371618508858) (lf 1062950674914705464) (lf 121506572181645)) (node (lf 1564859) (lf 927827290783072284) (lf 1564859) (lf 1564859)) (node (lf 7181262891) (lf 117655261069396) (lf 7181262891) (lf 7181262891)) (node (lf 3277117) (lf 120955406614588) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 972885281047347212) (lf 9463472261)) (node (lf 58827831894059) (lf 774698304369164304) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322920488879339913230) (lf 95663149203502) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121147479) (lf 101161445556260) (lf 8121147479) (lf 8121147479))) (node (node (lf 774704907479523460) (lf 117660831105048) (lf 945837293393559572) (lf 774704907479523460)) (node (lf 92487031319405306755432466) (lf 1116987273641295896) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139083) (lf 9150566944242804670516) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224653533) (lf 107764958265412) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3691192343) (lf 1116988376039227438) (lf 1062940778772791334) (lf 3691192343)) (node (lf 16644513972) (lf 7600833263271384809500) (lf 16644513972) (lf 16644513972)) (node (lf 7852597349) (lf 927847081992372288) (lf 7852597349) (lf 7852597349)) (node (lf 3522841) (lf 111059801817124) (lf 3522841) (lf 3522841))) (node (node (lf 86441664369572614215221262) (lf 13086851144) (lf 127551134302268) (lf 86441664369572614215221262)) (node (lf 680003) (lf 9150368781461153497132) (lf 680003) (lf 680003)) (node (lf 62129722466349) (lf 105015306944562) (lf 62129722466349) (lf 62129722466349)) (node (lf 3293511) (lf 945866981549686858) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 8707854071681992327180) (lf 11208417415)) (node (lf 33538124898341) (lf 8043591143241168617488) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438002440724053245970) (lf 95663149383726) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259515448) (lf 129749620613156) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1187857) (lf 89620667236380) (lf 118758664650788) (lf 1187857)) (node (lf 64324987412517) (lf 4832280600) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718605901) (lf 117653516124214) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105595) (lf 115461539659858) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 1135006073083625524) (lf 909824986230259762) (lf 6107144219)) (node (lf 1126004372998013082) (lf 810733700471226396) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7449927719) (lf 119852807848008) (lf 7449927719) (lf 7449927719)) (node (lf 3326245) (lf 1044926382142717990) (lf 3326245) (lf 3326245))) (node (node (lf 4362346521) (lf 963883583041880142) (lf 1044953873959944260) (lf 4362346521)) (node (lf 1630279) (lf 927836086473244716) (lf 1630279) (lf 1630279)) (node (lf 7584211051) (lf 127552476479583) (lf 7584211051) (lf 7584211051)) (node (lf 3539279) (lf 120955406811228) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9597722763) (lf 864780748316999696) (lf 7748380189865518874644) (lf 9597722763)) (node (lf 129753983303820) (lf 79169938063376) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327135043605) (lf 98961684086836) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058409375531192) (lf 118760075051058) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1204243) (lf 837764099630121004) (lf 120952453562404) (lf 1204243)) (node (lf 12148162708) (lf 1116998268757737496) (lf 12148162708) (lf 12148162708)) (node (lf 778331) (lf 9150449853951027707962) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 828739306377379852) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129237069837) (lf 136350381572150) (lf 990893079265771576) (lf 51129237069837)) (node (lf 68723839311917) (lf 864776895462899740) (lf 68723839311917) (lf 68723839311917)) (node (lf 7584161893) (lf 138546787516488) (lf 7584161893) (lf 7584161893)) (node (lf 3522863) (lf 97865662627890) (lf 3522863) (lf 3522863))) (node (node (lf 3557138469) (lf 119857707090010) (lf 1062968272872112202) (lf 3557138469)) (node (lf 57729259987013) (lf 9298023798844391161900) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657395039200723052) (lf 882810539720867852) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3490139) (lf 882782497342259212) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3342685) (lf 1062926485121433612) (lf 155653)) (node (lf 88255274414894044026257412) (lf 138549404860528) (lf 1044946172009840714) (lf 88255274414894044026257412)) (node (lf 50033081294923) (lf 94565516771372) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852679251) (lf 945860934504169484) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624270987) (lf 927848735286345744) (lf 801722105317441556) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 981863889644388368) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104422856248672278) (lf 837768492375031860) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255135803) (lf 909828286174543928) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570453523) (lf 94568939356204) (lf 118760409694244) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 7516782616) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810593) (lf 1135009369000837178) (lf 1810593) (lf 1810593)) (node (lf 17249018049) (lf 945832896689225740) (lf 17249018049) (lf 17249018049))) (node (node (lf 51131384569869) (lf 878307492936286266) (lf 8117450199120411656248) (lf 51131384569869)) (node (lf 68723570745373) (lf 927827290380369948) (lf 68723570745373) (lf 68723570745373)) (node (lf 136355080093924) (lf 119852807913548) (lf 136355080093924) (lf 136355080093924)) (node (lf 3326259) (lf 945857085945036856) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1597579) (lf 3482023) (lf 7453313345080875483148) (lf 1597579)) (node (lf 7046897703) (lf 79172353589264) (lf 1044956067614490716) (lf 7046897703)) (node (lf 59929625469003) (lf 1116987273641852972) (lf 59929625469003) (lf 59929625469003)) (node (lf 66528305913909) (lf 909808494965243924) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 81000834017453136398098436) (lf 10939187224) (lf 8117450179329202356244) (lf 81000834017453136398098436)) (node (lf 11678351504) (lf 85767544340504) (lf 11678351504) (lf 11678351504)) (node (lf 16711885015) (lf 98961684267060) (lf 16711885015) (lf 16711885015)) (node (lf 68727329366109) (lf 891820484734795844) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 83418980840614172431630340) (lf 837765199141748782) (lf 129750157590564) (lf 83418980840614172431630340)) (node (lf 66524816023605) (lf 136347495596056) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892547) (lf 981890277923422272) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 990873291009523732) (lf 3490065) (lf 3490065))) (node (node (lf 990878240020267148) (lf 105564055633984) (lf 1044942872669356092) (lf 990878240020267148)) (node (lf 11806492703664705601592) (lf 9298140883638609985564) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943819) (lf 1135024762163953750) (lf 16040943819) (lf 16040943819)) (node (lf 3440961) (lf 945863683014803524) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 972888579582279692) (lf 13221666949)) (node (lf 102816082665643) (lf 9150359758868735950864) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893165199) (lf 837765193840148526) (lf 13893165199) (lf 13893165199)) (node (lf 16712130803) (lf 108864469516324) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301739535) (lf 136352529055768) (lf 8560280123490093989908) (lf 5301739535)) (node (lf 1089970077883973778) (lf 1135002771930857496) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 138003407855771) (lf 864793387331960886) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105000063196) (lf 1062958370959122502) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 14429642899) (lf 864790095440904244) (lf 990883185271996454) (lf 14429642899)) (node (lf 33539064422427) (lf 9297933718055750565916) (lf 33539064422427) (lf 33539064422427)) (node (lf 7315693605) (lf 105560633147456) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 9127755812) (lf 3490077) (lf 3490077))) (node (node (lf 1269911) (lf 13087146056) (lf 7748542345840383574084) (lf 1269911)) (node (lf 1613893) (lf 7600869300864496861228) (lf 1613893) (lf 1613893)) (node (lf 110016824868412175078228012) (lf 12818907196) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3539273) (lf 118761349775442) (lf 3539273) (lf 3539273)))) (node (node (node (lf 79174032212100) (lf 107215269134371) (lf 801722100888141844) (lf 79174032212100)) (node (lf 59926403964941) (lf 79169937915920) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089988771729391762) (lf 963865983540953134) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775456441) (lf 1044926379995160614) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 149535729000462) (lf 927848736091652124) (lf 882803388063301668) (lf 149535729000462)) (node (lf 31339638464533) (lf 136347495350296) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718556701) (lf 7516815414) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 129756869156972) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 105564055535670) (lf 8560172053591711318066) (lf 12550643867)) (node (lf 68723839311931) (lf 85767007682588) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257863) (lf 113257214492744) (lf 15638257863) (lf 15638257863)) (node (lf 3244331) (lf 882798994580340778) (lf 3244331) (lf 3244331))) (node (node (lf 12953329809) (lf 117660831105108) (lf 990899677946413124) (lf 12953329809)) (node (lf 98531217821735768226848834) (lf 7084387488397454164012) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943823) (lf 860268902083624972) (lf 16040943823) (lf 16040943823)) (node (lf 3391829) (lf 7231790286609372577804) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260771) (lf 7231871351402665394188) (lf 77978150488493595035746308)) (node (lf 3691307015) (lf 774698303697911824) (lf 118761349611602) (lf 3691307015)) (node (lf 99739700883462732043010058) (lf 94563637755948) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255332403) (lf 990868890211549196) (lf 8255332403) (lf 8255332403))) (node (node (lf 7453250302387237781643) (lf 981891930814890000) (lf 8117396136133673811988) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 981863889644453904) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748119) (lf 864790089333997620) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980598971) (lf 1044940129259290680) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161191059) (lf 107213927120940) (lf 107759924707364) (lf 14161191059)) (node (lf 35737953558581) (lf 5637767192) (lf 35737953558581) (lf 35737953558581)) (node (lf 876645) (lf 102262098198586) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 1062926487001071628) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280076) (lf 927848738104918074) (lf 8707773031077955321912) (lf 85837127663781805736280076)) (node (lf 95509714830349899516968988) (lf 1116978477548503068) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16644907238) (lf 1135024762163740748) (lf 16644907238) (lf 16644907238)) (node (lf 3506487) (lf 1062950676256882744) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1089541) (lf 3228021) (lf 118756651532300) (lf 1089541)) (node (lf 162734700691494) (lf 6641530507245635469328) (lf 162734700691494) (lf 162734700691494)) (node (lf 51132458639373) (lf 6862999539014284247086) (lf 51132458639373) (lf 51132458639373)) (node (lf 112434676557187077582258228) (lf 990873288258060308) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 95118293082253) (lf 13086818328) (lf 7748524305053594992660) (lf 95118293082253)) (node (lf 1466419) (lf 94561624227864) (lf 1466419) (lf 1466419)) (node (lf 67626072694859) (lf 1135006070465986612) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419804) (lf 118760410701892) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 810733704834072708) (lf 107214061240366) (lf 801731997163995174) (lf 810733704834072708)) (node (lf 4362543129) (lf 1135043453861691416) (lf 4362543129) (lf 4362543129)) (node (lf 1925283) (lf 927847081589702720) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 91268592222244) (lf 3293461) (lf 3293461))) (node (node (lf 270351) (lf 107215269298240) (lf 115456506216508) (lf 270351)) (node (lf 12953526433) (lf 6641611587432091074604) (lf 12953526433) (lf 12953526433)) (node (lf 15772246187) (lf 105013293678612) (lf 15772246187) (lf 15772246187)) (node (lf 3547567) (lf 1062957273326649412) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3441021) (lf 972892977628856332) (lf 4765048839)) (node (lf 129205167055019) (lf 783705507516235792) (lf 129205167055019) (lf 129205167055019)) (node (lf 1687696) (lf 864786791604420654) (lf 1687696) (lf 1687696)) (node (lf 16577781975) (lf 115461539381284) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745239183) (lf 783715955829489692) (lf 1044916485195890708) (lf 11745239183)) (node (lf 33538930286643) (lf 98961147199512) (lf 33538930286643) (lf 33538930286643)) (node (lf 1126020867820241050) (lf 105558217064502) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1056879) (lf 990902975072010314) (lf 1056879) (lf 1056879))) (node (node (lf 1261025489527685140) (lf 927848737702264884) (lf 1062942977796046890) (lf 1261025489527685140)) (node (lf 102816351084699) (lf 783712104586002460) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906709733) (lf 981890279399964736) (lf 15906709733) (lf 15906709733)) (node (lf 3473695) (lf 91268592402470) (lf 3473695) (lf 3473695))) (node (node (lf 1564823) (lf 117660831105100) (lf 8707773037675025088580) (lf 1564823)) (node (lf 97926681079912863791333380) (lf 810742498443296812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 138554371817700) (lf 111063493312586) (lf 138554371817700) (lf 138554371817700)) (node (lf 3342667) (lf 115457848672338) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9664798852) (lf 878287698908119056) (lf 945837291111481364) (lf 9664798852)) (node (lf 59927477723149) (lf 837748701165731856) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995624981) (lf 1135002771931168814) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303956054201) (lf 93464864194602) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 9731940489) (lf 107212853608476) (lf 101159096746020) (lf 9731940489)) (node (lf 64325524299813) (lf 102260219002904) (lf 64325524299813) (lf 64325524299813)) (node (lf 12839492372788973043740) (lf 136347495825462) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153058960071049406) (lf 1062970465587028060) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 12550627467) (lf 13086851126) (lf 8117513246216660074546) (lf 12550627467)) (node (lf 33539064438813) (lf 837755297430192156) (lf 33539064438813) (lf 33539064438813)) (node (lf 16577781959) (lf 136347495596104) (lf 16577781959) (lf 16577781959)) (node (lf 3440941) (lf 1062942979675488298) (lf 3440941) (lf 3440941))) (node (node (lf 303139) (lf 7516880963) (lf 8117477228414757322822) (lf 303139)) (node (lf 127008023109831) (lf 837764096207568940) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040714415) (lf 860280996711710732) (lf 16040714415) (lf 16040714415)) (node (lf 3424599) (lf 8559955859918876213260) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 972870987395973132) (lf 1335429)) (node (lf 56628540137479) (lf 837748699420622864) (lf 1044950570056351826) (lf 56628540137479)) (node (lf 1053962173398212802) (lf 927836086876094508) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846315731) (lf 1062926485121916940) (lf 16846315731) (lf 16846315731))) (node (node (lf 42333143965709) (lf 1134996725959720976) (lf 118757188403220) (lf 42333143965709)) (node (lf 131403384971407) (lf 1134986279256981520) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116164807) (lf 9150449850652492824628) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 111057050353724) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161240211) (lf 94568939651116) (lf 990907372917112868) (lf 14161240211)) (node (lf 4362543159) (lf 136347495530520) (lf 4362543159) (lf 4362543159)) (node (lf 106994141370981130044981282) (lf 1135009369000935482) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 765693309640589332) (lf 3178765) (lf 3178765))) (node (node (lf 88521223348365) (lf 102265521045562) (lf 8707854095871248138296) (lf 88521223348365)) (node (lf 516151) (lf 85769423781916) (lf 516151) (lf 516151)) (node (lf 7315742763) (lf 138546787516492) (lf 7315742763) (lf 7315742763)) (node (lf 3440955) (lf 111059801817148) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 76973599064076) (lf 2483200005)) (node (lf 32438613270539) (lf 702640712344371216) (lf 32438613270539) (lf 32438613270539)) (node (lf 12249124504285601153036) (lf 9150395804158429397038) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2023543) (lf 93464864047140) (lf 2023543) (lf 2023543))) (node (node (lf 774698310208405636) (lf 113262784528408) (lf 972892978165727252) (lf 774698310208405636)) (node (lf 63225878437907) (lf 927836086473162776) (lf 63225878437907) (lf 63225878437907)) (node (lf 104576584825608357357895706) (lf 1116991671688134708) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852565098911132447113276) (lf 1044942872669577284) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 810733704834072708) (lf 107214061338670) (lf 828753594928267302) (lf 810733704834072708)) (node (lf 136902151184565) (lf 7084324429206577840156) (lf 136902151184565) (lf 136902151184565)) (node (lf 8929278100447367282850) (lf 105560633081920) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 9127297060) (lf 3424537) (lf 3424537))) (node (node (lf 188431) (lf 107215269527616) (lf 1062970465587003452) (lf 188431)) (node (lf 565315) (lf 7600842279266732589100) (lf 565315) (lf 565315)) (node (lf 62129722662989) (lf 105014501638182) (lf 62129722662989) (lf 62129722662989)) (node (lf 3293509) (lf 1044943974328762438) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355786375) (lf 3359103) (lf 1062968268711362572) (lf 13355786375)) (node (lf 8633913990596238000266) (lf 810727102596153360) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033483997203) (lf 1116988373153153070) (lf 50033483997203) (lf 50033483997203)) (node (lf 66528306077753) (lf 120952655151140) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222791) (lf 107212853133340) (lf 1044926379994693668) (lf 11745222791)) (node (lf 33538661834773) (lf 1135006070465789976) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398294605) (lf 1135012667535654966) (lf 51133398294605) (lf 51133398294605)) (node (lf 974959) (lf 990907379560972370) (lf 974959) (lf 974959))) (node (node (lf 1261038684137005076) (lf 107214464221236) (lf 828760191998033970) (lf 1261038684137005076)) (node (lf 855786745484361882) (lf 7084360458003596869660) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892455) (lf 113254932774984) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 945847190340386854) (lf 3227941) (lf 3227941))) (node (node (lf 2214830097) (lf 136352529055820) (lf 8707809066472044118084) (lf 2214830097)) (node (lf 13222035588) (lf 864785690750533676) (lf 13222035588) (lf 13222035588)) (node (lf 1135037413930598572) (lf 14496628831) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3440975) (lf 14496628852) (lf 3440975) (lf 3440975)))) (node (node (node (lf 5033271307) (lf 810737552788455440) (lf 81371645378580) (lf 5033271307)) (node (lf 15906218155) (lf 864770300809052176) (lf 15906218155) (lf 15906218155)) (node (lf 64327672045637) (lf 837768490630168628) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058410315055288) (lf 990885382885965866) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1187981) (lf 810742501865848876) (lf 107756703416356) (lf 1187981)) (node (lf 12349513906) (lf 927847081589604376) (lf 12349513906) (lf 12349513906)) (node (lf 139103053766813) (lf 864793388137316410) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067521) (lf 76974941044748) (lf 8658067521) (lf 8658067521))) (node (node (lf 1286173) (lf 119859854393398) (lf 909828284765143096) (lf 1286173)) (node (lf 35738221977629) (lf 9150422815860589019164) (lf 35738221977629) (lf 35738221977629)) (node (lf 1908841) (lf 119854284357704) (lf 1908841) (lf 1908841)) (node (lf 3440943) (lf 118759202291762) (lf 3440943) (lf 3440943))) (node (node (lf 1368227) (lf 981902379597906006) (lf 972892981789605962) (lf 1368227)) (node (lf 963883583311200390) (lf 864785692092792876) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13577380161132323242088) (lf 828739303625916428) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3359067) (lf 765688905285795852) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 972875385442549772) (lf 1335431)) (node (lf 1035923583015338118) (lf 927820693310210064) (lf 1062977069904658536) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 1116987273641623596) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528306159701) (lf 105013293056020) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 80999653353768227677749252) (lf 107213926793240) (lf 81371645575188) (lf 80999653353768227677749252)) (node (lf 12953444497) (lf 837755296490422296) (lf 12953444497) (lf 12953444497)) (node (lf 972895731106496662) (lf 98961684234292) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 68727732084845) (lf 120952655151164) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 29139004497941) (lf 1135001675037114412) (lf 14496464932) (lf 29139004497941)) (node (lf 8120639543) (lf 1117005965339246616) (lf 8120639543) (lf 8120639543)) (node (lf 1876163) (lf 9298276008120105762874) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 882786899952435220) (lf 3375377) (lf 3375377))) (node (node (lf 720662262378037388) (lf 1135014320964337722) (lf 909834881834975292) (lf 720662262378037388)) (node (lf 1564847) (lf 981870486714220572) (lf 1564847) (lf 1564847)) (node (lf 16040960235) (lf 119854284357716) (lf 16040960235) (lf 16040960235)) (node (lf 3326269) (lf 127552476479548) (lf 3326269) (lf 3326269)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 8117450174931155845132) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 774698305577123856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 95665028251694) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 12818284580) (lf 8121147447) (lf 8121147447))) (node (node (lf 1171471) (lf 119859854393368) (lf 990910675210174484) (lf 1171471)) (node (lf 102816485367955) (lf 1135001672419213336) (lf 102816485367955) (lf 102816485367955)) (node (lf 121510733373595) (lf 9298140896832749518900) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606910172) (lf 945864779774967878) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 5838675991) (lf 1135002774548742190) (lf 7748515307749944885286) (lf 5838675991)) (node (lf 16644571321) (lf 774704903452196892) (lf 16644571321) (lf 16644571321)) (node (lf 7047258181) (lf 7896134310629814681664) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 14496628772) (lf 3375389) (lf 3375389))) (node (node (lf 1319067) (lf 113262784528456) (lf 129750157590588) (lf 1319067)) (node (lf 1614019) (lf 810742494550982700) (lf 1614019) (lf 1614019)) (node (lf 68726792233005) (lf 97865662455858) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342663) (lf 118760812904522) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 990868891620835340) (lf 13355901063)) (node (lf 24741897609229) (lf 810727105280507920) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020455122562727954) (lf 95665028431918) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872496543863466164280) (lf 12818743332) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1224996691971784716) (lf 107212853280796) (lf 1044928579017981988) (lf 1224996691971784716)) (node (lf 64324987412501) (lf 5100716056) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398229021) (lf 7516782646) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105591) (lf 120960776134748) (lf 2105591) (lf 2105591))) (node (node (lf 3959644179) (lf 1135006070465912884) (lf 118759201669170) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 810733702350274588) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986798631) (lf 7516815432) (lf 7986798631) (lf 7986798631)) (node (lf 3375401) (lf 1062940780652232742) (lf 3375401) (lf 3375401))) (node (node (lf 4362346513) (lf 981897981551394894) (lf 1062968272469459012) (lf 4362346513)) (node (lf 47834058006599) (lf 94563637575724) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584211047) (lf 129755190984812) (lf 7584211047) (lf 7584211047)) (node (lf 3162451) (lf 1062977064535949416) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10403029131) (lf 878307490117713936) (lf 747678909788897300) (lf 10403029131)) (node (lf 1433647) (lf 79170474934288) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879364) (lf 1116991671687888948) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056315) (lf 105015708975160) (lf 2056315) (lf 2056315))) (node (node (lf 1543675923) (lf 878307491996762156) (lf 127550328635428) (lf 1543675923)) (node (lf 12349513876) (lf 1135012667535654936) (lf 12349513876) (lf 12349513876)) (node (lf 778327) (lf 9298023806540972556346) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 76974941241356) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537319477261) (lf 136352529055798) (lf 1062950674377441336) (lf 33537319477261)) (node (lf 68723839311901) (lf 864776895999770652) (lf 68723839311901) (lf 68723839311901)) (node (lf 66528037642313) (lf 1135043453861691464) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162419) (lf 101164197052472) (lf 3162419) (lf 3162419))) (node (node (lf 3020201989) (lf 119859854573658) (lf 118760812740682) (lf 3020201989)) (node (lf 180324806475844) (lf 94563100852268) (lf 180324806475844) (lf 180324806475844)) (node (lf 1657395039200723048) (lf 882782499154460684) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3539291) (lf 909804095509135372) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 76973598867468) (lf 286725)) (node (lf 1368103) (lf 138551552344176) (lf 990910679370924114) (lf 1368103)) (node (lf 58829979623499) (lf 1116987273641525292) (lf 58829979623499) (lf 58829979623499)) (node (lf 7852679219) (lf 945832893937762316) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476885643) (lf 89619862028304) (lf 828743699323617300) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 79172354015248) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248573974) (lf 837768494254080052) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599027) (lf 945860937456959544) (lf 16980599027) (lf 16980599027))) (node (node (lf 10134659219) (lf 107213927055404) (lf 990899676335603748) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 136347495497752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2105561) (lf 102260219150394) (lf 2105561) (lf 2105561)) (node (lf 2105537) (lf 118756652154892) (lf 2105537) (lf 2105537))) (node (node (lf 85835946946058649289785356) (lf 102265520750650) (lf 8707746009480191049784) (lf 85835946946058649289785356)) (node (lf 95507501207548606221221916) (lf 85767544700956) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 136355080093924) (lf 7516880972) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359031) (lf 118759604944952) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3506545) (lf 972878683977482252) (lf 1335443)) (node (lf 7046897701) (lf 1116971880478343184) (lf 1062970466124005468) (lf 7046897701)) (node (lf 51132458688525) (lf 1135001672419770412) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727329169461) (lf 945837291984273428) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86321394720907) (lf 13086670872) (lf 8560172037099036901396) (lf 86321394720907)) (node (lf 105564794618000) (lf 85769423388696) (lf 105564794618000) (lf 105564794618000)) (node (lf 16644776150) (lf 981883680853688372) (lf 16644776150) (lf 16644776150)) (node (lf 68727329366077) (lf 909834883244310596) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 83418980840616371454885892) (lf 878304193596047406) (lf 6567806593440074252326) (lf 83418980840616371454885892)) (node (lf 3825639449) (lf 138546787287064) (lf 3825639449) (lf 3825639449)) (node (lf 1892515) (lf 105560633049152) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 1044916486538067988) (lf 3522833) (lf 3522833))) (node (node (lf 990879889489035404) (lf 105558217089088) (lf 107759924707388) (lf 990879889489035404)) (node (lf 96718788228421268288241696) (lf 1116978477548830748) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943787) (lf 1135043453861691504) (lf 16040943787) (lf 16040943787)) (node (lf 3473729) (lf 118760410251332) (lf 3473729) (lf 3473729)))) (node (node (node (lf 882786900221427845) (lf 3375485) (lf 8117477196528920117260) (lf 882786900221427845)) (node (lf 96218878664843) (lf 9297933711458680799248) (lf 96218878664843) (lf 96218878664843)) (node (lf 16040714383) (lf 9297996778346138517550) (lf 16040714383) (lf 16040714383)) (node (lf 16712130791) (lf 108858027065380) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301985295) (lf 138551552344088) (lf 8707854076080038838292) (lf 5301985295)) (node (lf 8929061900174174208146) (lf 98959670804504) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003407790235) (lf 102259682132022) (lf 138003407790235) (lf 138003407790235)) (node (lf 140754468831452) (lf 945866978798223434) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 14429642887) (lf 107214463893556) (lf 828755793951522858) (lf 14429642887)) (node (lf 67623924949035) (lf 783712101901647900) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564549) (lf 1116998268757901376) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 765703205245239334) (lf 3522845) (lf 3522845))) (node (node (lf 1269903) (lf 136352529055816) (lf 972888583340376132) (lf 1269903)) (node (lf 46734412161093) (lf 810742496564248620) (lf 46734412161093) (lf 46734412161093)) (node (lf 110016824881924623227781164) (lf 107764958429252) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3162443) (lf 990907375869984850) (lf 3162443) (lf 3162443)))) (node (node (node (lf 79174032212100) (lf 89619861536784) (lf 828743699055018004) (lf 79174032212100)) (node (lf 33538124849165) (lf 79170474786832) (lf 33538124849165) (lf 33538124849165)) (node (lf 1089990970752647314) (lf 981880382318870574) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775325369) (lf 1062940778773078054) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 149535729000460) (lf 107212853379100) (lf 118759201587236) (lf 149535729000460)) (node (lf 64325255864357) (lf 138546787041304) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718491165) (lf 138546787221558) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056383) (lf 129756868477023) (lf 2056383) (lf 2056383))) (node (node (lf 14698127515) (lf 107215269134390) (lf 882803391284674610) (lf 14698127515)) (node (lf 33539064504365) (lf 85767544553500) (lf 33539064504365) (lf 33539064504365)) (node (lf 15638257831) (lf 1117005965339246664) (lf 15638257831) (lf 15638257831)) (node (lf 3326251) (lf 891806193835098154) (lf 3326251) (lf 3326251))) (node (node (lf 1319057) (lf 119859854393428) (lf 8707908145663846449220) (lf 1319057)) (node (lf 98531217785703672605851654) (lf 837764093523214380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943791) (lf 666609717040283660) (lf 16040943791) (lf 16040943791)) (node (lf 3424597) (lf 7748299120674179547148) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 8560036924712169029644) (lf 1106053)) (node (lf 6912663591) (lf 783705503086870544) (lf 8560280157574954451026) (lf 6912663591)) (node (lf 99740291179273090748661770) (lf 94565516804140) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7718199347) (lf 1044940126306500620) (lf 7718199347) (lf 7718199347))) (node (node (lf 1155085) (lf 89619862257680) (lf 8707691946493453205524) (lf 1155085)) (node (lf 11745419407) (lf 79172354080784) (lf 11745419407) (lf 11745419407)) (node (lf 135804250415303) (lf 864790089602433076) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315739) (lf 105015709433912) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013723795) (lf 963877534184423468) (lf 990902974870536228) (lf 12013723795)) (node (lf 3825655861) (lf 117653516156952) (lf 3825655861) (lf 3825655861)) (node (lf 942181) (lf 1116994970222952506) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 76974941700108) (lf 3293443) (lf 3293443))) (node (node (lf 86322065875085) (lf 107214866645050) (lf 8117513249515194957880) (lf 86322065875085)) (node (lf 1564735) (lf 1134992876326420508) (lf 1564735) (lf 1564735)) (node (lf 16644907236) (lf 119854284357708) (lf 16644907236) (lf 16644907236)) (node (lf 3522871) (lf 101164197511224) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409392645) (lf 3277173) (lf 990868890009960460) (lf 1409392645)) (node (lf 162734700691492) (lf 7084252365015470014480) (lf 162734700691492) (lf 162734700691492)) (node (lf 59928551661581) (lf 7084360467899201519662) (lf 59928551661581) (lf 59928551661581)) (node (lf 112434528969722038816768052) (lf 1062930883168428052) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 95118293049477) (lf 10939367448) (lf 8117459186528457113620) (lf 95118293049477)) (node (lf 32439284441139) (lf 864785690750451736) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033349713947) (lf 9150512901047276126260) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658419772) (lf 118760409915460) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85771907383428) (lf 95668450983982) (lf 7453286337776762372134) (lf 85771907383428)) (node (lf 8120705081) (lf 6420241642551826022428) (lf 8120705081) (lf 8120705081)) (node (lf 1990851) (lf 105558754033728) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 93467615510564) (lf 3326229) (lf 3326229))) (node (node (lf 778273) (lf 963877535526600768) (lf 120960775323708) (lf 778273)) (node (lf 17248559289) (lf 6862972516317008347180) (lf 17248559289) (lf 17248559289)) (node (lf 1941613) (lf 81372988039188) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 107761267277892) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597689991) (lf 3473789) (lf 8117513225325939146764) (lf 9597689991)) (node (lf 6862972516324592599178) (lf 9297942718657935556624) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 95662612480046) (lf 1728595) (lf 1728595)) (node (lf 1117028513516142806) (lf 14497079332) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 13892722831) (lf 878297595318222876) (lf 765703198936973348) (lf 13892722831)) (node (lf 31339638579237) (lf 98961684070424) (lf 31339638579237) (lf 31339638579237)) (node (lf 1126020867820175514) (lf 105558753935414) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1056863) (lf 1044946171204460618) (lf 1056863) (lf 1056863))) (node (node (lf 10330428900450345598996) (lf 98961684193332) (lf 93466273480746) (lf 10330428900450345598996)) (node (lf 138001260109995) (lf 9297942725255005323292) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638241477) (lf 1116998268758130752) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 882796795557085222) (lf 3490079) (lf 3490079))) (node (node (lf 1564815) (lf 119859854393420) (lf 972892981386952772) (lf 1564815)) (node (lf 97926681115941660810297348) (lf 9150395803058917769260) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1135037413930598572) (lf 111059801989194) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3391821) (lf 120960775684188) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1138699) (lf 774708755769425936) (lf 118757188206612) (lf 1138699)) (node (lf 11068532865973856059428) (lf 864770298124697616) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 64327135158341) (lf 1116988373153480750) (lf 64327135158341) (lf 64327135158341)) (node (lf 136904835801273) (lf 882798991828877354) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 9731940489) (lf 1116999920441557020) (lf 118759604289572) (lf 9731940489)) (node (lf 64325524299797) (lf 1135009369000722456) (lf 64325524299797) (lf 64325524299797)) (node (lf 12839492372788570325020) (lf 138546787516470) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 2105473) (lf 120959097798748) (lf 2105473) (lf 2105473))) (node (node (lf 14698111115) (lf 113262784528438) (lf 118759202127922) (lf 14698111115)) (node (lf 68723570860077) (lf 837755297698627612) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577781927) (lf 138546787287112) (lf 16577781927) (lf 16577781927)) (node (lf 3506477) (lf 828760197098307634) (lf 3506477) (lf 3506477))) (node (node (lf 319523) (lf 13087146068) (lf 972892981521170502) (lf 319523)) (node (lf 118211393151111) (lf 9297996777246626889772) (lf 118211393151111) (lf 118211393151111)) (node (lf 1076488969238724782) (lf 860285394758287372) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3473751) (lf 8707529812508821061644) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597573) (lf 3260781) (lf 8560054939110678544396) (lf 1597573)) (node (lf 127005338427527) (lf 864770297587499024) (lf 1062964968565866578) (lf 127005338427527)) (node (lf 981897982089117834) (lf 927836088755142700) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846315699) (lf 105012756643852) (lf 16846315699) (lf 16846315699))) (node (node (lf 42334217707533) (lf 1135014318145765392) (lf 990873288056471572) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 9298275985030361579536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164759) (lf 9298023803242437673012) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846119099) (lf 14497079356) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 107213927350316) (lf 115456506216484) (lf 14161436819)) (node (lf 35737953558553) (lf 138546787221528) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 9150566947541339553850) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 801722106659618836) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682645) (lf 107214866874426) (lf 990893080876646456) (lf 121506840682645)) (node (lf 516143) (lf 1116978477548535836) (lf 516143) (lf 516143)) (node (lf 7449960491) (lf 1135043453861691468) (lf 7449960491) (lf 7449960491)) (node (lf 3178813) (lf 115457848393788) (lf 3178813) (lf 3178813)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 7453367388276404027404) (lf 4630683653)) (node (lf 58827831877675) (lf 9297861653864642740240) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 9297969756748374245422) (lf 1695823) (lf 1695823)) (node (lf 8121147507) (lf 105015306240036) (lf 8121147507) (lf 8121147507))) (node (node (lf 774704907479523466) (lf 13086916632) (lf 8117513229723985657876) (lf 774704907479523466)) (node (lf 92487031319406406334308386) (lf 94563637493784) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 121510733439179) (lf 1135006070466052148) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792886373586534460) (lf 1062957277017636932) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 98966516703364) (lf 981880387217866798) (lf 882796790993616934) (lf 98966516703364)) (node (lf 12886417588) (lf 774704902646890524) (lf 12886417588) (lf 12886417588)) (node (lf 1876069) (lf 1116998268757835840) (lf 1876069) (lf 1876069)) (node (lf 3473689) (lf 107761266884644) (lf 3473689) (lf 3473689))) (node (node (lf 778263) (lf 1116999922857476160) (lf 120954064437308) (lf 778263)) (node (lf 581699) (lf 783720898799976492) (lf 581699) (lf 581699)) (node (lf 68727060930637) (lf 91268592689190) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342661) (lf 1062958372838277190) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 118756651991052) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 810727102864588816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618214931) (lf 1135002771931070510) (lf 50033618214931) (lf 50033618214931)) (node (lf 13872528070710259515496) (lf 127556167467044) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13892706439) (lf 837759151358033948) (lf 828755793682972708) (lf 13892706439)) (node (lf 64325524299827) (lf 102258474139672) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725718605909) (lf 5100863542) (lf 68725718605909) (lf 68725718605909)) (node (lf 909407) (lf 990907373118521426) (lf 909407) (lf 909407))) (node (node (lf 1269787) (lf 1116991671687872547) (lf 828760195756130354) (lf 1269787)) (node (lf 1126004372998078634) (lf 810733699665920028) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047274567) (lf 5637767240) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 118758396985382) (lf 3260709) (lf 3260709))) (node (node (lf 4362346525) (lf 138551552344140) (lf 945863681672626244) (lf 4362346525)) (node (lf 125357547602052) (lf 94562832269356) (lf 125357547602052) (lf 125357547602052)) (node (lf 138554371768492) (lf 120955406639196) (lf 138554371768492) (lf 138554371768492)) (node (lf 3457359) (lf 1044956068956667996) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2885804043) (lf 89619861782544) (lf 747678906030800916) (lf 2885804043)) (node (lf 130303739125901) (lf 9150449830861283524624) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132995510293) (lf 864790088797044788) (lf 51132995510293) (lf 51132995510293)) (node (lf 1121531562716496056) (lf 105015306321970) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1187977) (lf 878300894926897196) (lf 111055640952868) (lf 1187977)) (node (lf 101167217918100) (lf 105558753935384) (lf 101167217918100) (lf 101167217918100)) (node (lf 16980353181) (lf 864793388674187322) (lf 16980353181) (lf 16980353181)) (node (lf 8658034801) (lf 747674513084563468) (lf 8658034801) (lf 8658034801))) (node (node (lf 15944730714125) (lf 10939662390) (lf 945857082320977976) (lf 15944730714125)) (node (lf 68723839311925) (lf 9297996768450533867548) (lf 68723839311925) (lf 68723839311925)) (node (lf 7584161895) (lf 1117012562409111624) (lf 7584161895) (lf 7584161895)) (node (lf 3457327) (lf 1044932979212484658) (lf 3457327) (lf 3457327))) (node (node (lf 1400995) (lf 117660831318102) (lf 8117513259410799607882) (lf 1400995)) (node (lf 1035941177349128326) (lf 864785693971841068) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13577380161132323242088) (lf 105012756185100) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3391835) (lf 828739301008506892) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 801717707270930444) (lf 1597575)) (node (lf 126455045701766) (lf 79170474541072) (lf 127557845287016) (lf 126455045701766)) (node (lf 51132458688581) (lf 1135001672419541036) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727597867093) (lf 882810540257738772) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 81000834017446539126980612) (lf 95668450738200) (lf 7305793440084505690132) (lf 81000834017446539126980612)) (node (lf 12953428113) (lf 864776894657298456) (lf 12953428113) (lf 12953428113)) (node (lf 1108004270019068054) (lf 98963563282484) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 68727732084797) (lf 127556167467068) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 46731190542357) (lf 1135014320024813612) (lf 120954064437284) (lf 46731190542357)) (node (lf 66524279136281) (lf 117653516222488) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876131) (lf 105558217130048) (lf 1876131) (lf 1876131)) (node (lf 3408145) (lf 891794099207192596) (lf 3408145) (lf 3408145))) (node (node (lf 8117288054694580748428) (lf 105564055601216) (lf 945863679390810172) (lf 8117288054694580748428)) (node (lf 1581121) (lf 85769423847452) (lf 1581121) (lf 1581121)) (node (lf 16846266603) (lf 1135026961187029076) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 129751499767868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3473785) (lf 8560172032700990390284) (lf 13221568645)) (node (lf 90068884532267570048622626) (lf 774698305845559312) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 16040714443) (lf 1116988373153005614) (lf 16040714443) (lf 16040714443)) (node (lf 7986896951) (lf 6375833636) (lf 7986896951) (lf 7986896951))) (node (node (lf 1140973579) (lf 10939662360) (lf 1044953870738718740) (lf 1140973579)) (node (lf 133603213615283) (lf 95662612267032) (lf 133603213615283) (lf 133603213615283)) (node (lf 138003542139035) (lf 1116991671688364084) (lf 138003542139035) (lf 138003542139035)) (node (lf 140754468946156) (lf 118760544919622) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 3691175955) (lf 1135014320159031342) (lf 8117450189224807006246) (lf 3691175955)) (node (lf 136352328261812) (lf 7895981168451274506268) (lf 136352328261812) (lf 136352328261812)) (node (lf 7047258149) (lf 9150512907644345892928) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 120955406614564) (lf 3391773) (lf 3391773))) (node (node (lf 1319063) (lf 13086916680) (lf 7453376426261984362564) (lf 1319063)) (node (lf 1630403) (lf 6862999537914772619308) (lf 1630403) (lf 1630403)) (node (lf 110016824881924623630630956) (lf 105015709597752) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3375433) (lf 990902977823473738) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 8707908114877520871436) (lf 13356032135)) (node (lf 59926403964965) (lf 9150395787665754980368) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605361377491) (lf 1116988373153185838) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259417144) (lf 801731999512805414) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1224996691971784716) (lf 85767007526940) (lf 1062942977795899428) (lf 1224996691971784716)) (node (lf 33538930286629) (lf 5637586968) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718605853) (lf 136347495497782) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 120960775348316) (lf 2105583) (lf 2105583))) (node (node (lf 6107389979) (lf 1135014320561684532) (lf 990889780730888242) (lf 6107389979)) (node (lf 35738222026805) (lf 9150395794262824747036) (lf 35738222026805) (lf 35738222026805)) (node (lf 6912794663) (lf 136347495530568) (lf 6912794663) (lf 6912794663)) (node (lf 3424553) (lf 91268592861222) (lf 3424553) (lf 3424553))) (node (node (lf 10805813393) (lf 113262784806990) (lf 118760410087492) (lf 10805813393)) (node (lf 56630151028807) (lf 94565516623916) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584211023) (lf 129751499767903) (lf 7584211023) (lf 7584211023)) (node (lf 3277139) (lf 127552476577896) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11476770955) (lf 107212047974416) (lf 6789203541226405904404) (lf 11476770955)) (node (lf 25841409253391) (lf 79172353982480) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544308438262509764628) (lf 1135006070465806388) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389615707) (lf 101161445589048) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422724115) (lf 94568939323436) (lf 129749620326436) (lf 3422724115)) (node (lf 30239992635415) (lf 5100863512) (lf 30239992635415) (lf 30239992635415)) (node (lf 778319) (lf 102259682246714) (lf 778319) (lf 778319)) (node (lf 2105597) (lf 882782501905924108) (lf 2105597) (lf 2105597))) (node (node (lf 33537050976269) (lf 138549404860470) (lf 101162854875192) (lf 33537050976269)) (node (lf 33538661785629) (lf 864776897878818844) (lf 33538661785629) (lf 33538661785629)) (node (lf 8121098345) (lf 113255335444556) (lf 8121098345) (lf 8121098345)) (node (lf 3227955) (lf 882806691161735224) (lf 3227955) (lf 3227955))) (node (node (lf 6778363941) (lf 1117012567442522202) (lf 8560280153176907939914) (lf 6778363941)) (node (lf 180326886875206) (lf 927836086473392172) (lf 180326886875206) (lf 180326886875206)) (node (lf 1657395039200706664) (lf 891789698409218060) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3178845) (lf 118756651335692) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 6272640659568023879692) (lf 90119)) (node (lf 3691372583) (lf 1135043458626453624) (lf 1044953874899468370) (lf 3691372583)) (node (lf 50032947060747) (lf 1135001672419442732) (lf 50032947060747) (lf 50032947060747)) (node (lf 7986896979) (lf 118760074739724) (lf 7986896979) (lf 7986896979))) (node (node (lf 13624369291) (lf 107212048072720) (lf 7231952420594004721684) (lf 13624369291)) (node (lf 11745452199) (lf 1116971880478769168) (lf 11745452199) (lf 11745452199)) (node (lf 119311441748167) (lf 9150422829054728552500) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599019) (lf 118760075100216) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403094675) (lf 927836092177694764) (lf 1044942872669356068) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 138546787188760) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777825) (lf 963872580610654266) (lf 1777825) (lf 1777825)) (node (lf 3162371) (lf 990868892963012620) (lf 3162371) (lf 3162371))) (node (node (lf 85837127537679366701088780) (lf 107214866579514) (lf 882806689819557944) (lf 85837127537679366701088780)) (node (lf 95509714830349899919687724) (lf 981870486714122268) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15638249700) (lf 138546787287116) (lf 15638249700) (lf 15638249700)) (node (lf 3424567) (lf 990893082218823736) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3539313) (lf 8117396131735627300876) (lf 1597587)) (node (lf 162731479318564) (lf 1134986279256260624) (lf 1062977063193772136) (lf 162731479318564)) (node (lf 59928551710733) (lf 9298276000423524368428) (lf 59928551710733) (lf 59928551710733)) (node (lf 112434676557187077582389332) (lf 118760074805268) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 95118293049483) (lf 102265520603160) (lf 882786898610257940) (lf 95118293049483)) (node (lf 12886327440) (lf 1134992876326060056) (lf 12886327440) (lf 12886327440)) (node (lf 1794139) (lf 98963563315252) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 945863686705791044) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 99516339626131) (lf 864786796906020910) (lf 765703200144965670) (lf 99516339626131)) (node (lf 8120639541) (lf 136347495825432) (lf 8120639541) (lf 8120639541)) (node (lf 1990891) (lf 1116998268757803072) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 1062930885047582740) (lf 3178773) (lf 3178773))) (node (node (lf 270363) (lf 107215269232704) (lf 990902974870536252) (lf 270363)) (node (lf 11806492703664705601568) (lf 1134992876326748188) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250187) (lf 14497079391) (lf 16846250187) (lf 16846250187)) (node (lf 3506497) (lf 990899679288590404) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 3391869) (lf 8560199054298754662412) (lf 1105927)) (node (lf 102815948431499) (lf 783705505100316688) (lf 102815948431499) (lf 102815948431499)) (node (lf 1071970524325265550) (lf 864786790799114286) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16712130775) (lf 111063492804644) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956875) (lf 774708756574732316) (lf 990873289667346452) (lf 9731956875)) (node (lf 1089973376418857106) (lf 864790088797028376) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1126020867820241098) (lf 102260219002934) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1056891) (lf 118760813355082) (lf 1056891) (lf 1056891))) (node (node (lf 117657878806662) (lf 98966985867316) (lf 118758664798250) (lf 117657878806662)) (node (lf 94905178124558541550665754) (lf 783712102170083356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564517) (lf 1135012667535818816) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 801732002264268838) (lf 3359007) (lf 3359007))) (node (node (lf 1564827) (lf 113262784528460) (lf 8117477227315245695044) (lf 1564827)) (node (lf 55531042086981) (lf 7896017206044386557996) (lf 55531042086981) (lf 55531042086981)) (node (lf 139104127639725) (lf 107761267105860) (lf 139104127639725) (lf 139104127639725)) (node (lf 3260747) (lf 1044950571398529106) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9195012228) (lf 107212047581200) (lf 81367887282196) (lf 9195012228)) (node (lf 59927477723173) (lf 1134986279256506384) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132995625029) (lf 95665028497454) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956185305) (lf 828755796300333098) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 9731956877) (lf 963877533110681628) (lf 990889780730806308) (lf 9731956877)) (node (lf 64325255864341) (lf 864793387331960856) (lf 64325255864341) (lf 64325255864341)) (node (lf 12839492372788973043788) (lf 7516880950) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2023663) (lf 14497079412) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 13086818358) (lf 8117477217419641045042) (lf 12550627475)) (node (lf 33539064504349) (lf 1134992876326273052) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040911047) (lf 119852807913544) (lf 16040911047) (lf 16040911047)) (node (lf 3375405) (lf 118758665420842) (lf 3375405) (lf 3375405))) (node (node (lf 1581217) (lf 7516880931) (lf 1044942873474957380) (lf 1581217)) (node (lf 98531217821732469624815622) (lf 837764093791649836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911055) (lf 105012755988492) (lf 16040911055) (lf 16040911055)) (node (lf 3359063) (lf 972858892767887372) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 6789167508031340363788) (lf 1138821)) (node (lf 30239724199943) (lf 810727101253746704) (lf 8707854110164899299410) (lf 30239724199943)) (node (lf 99740291233316286277107722) (lf 1116987273641558060) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577880275) (lf 1044912086343999500) (lf 16577880275) (lf 16577880275))) (node (node (lf 42333143932939) (lf 107212048302096) (lf 828743703081713684) (lf 42333143932939)) (node (lf 16040452263) (lf 1134986279256752144) (lf 16040452263) (lf 16040452263)) (node (lf 119311441649815) (lf 864790090139303988) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315707) (lf 107764957872188) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161207443) (lf 981879287706239020) (lf 1062960569982205988) (lf 14161207443)) (node (lf 31339772813337) (lf 119852807847960) (lf 31339772813337) (lf 31339772813337)) (node (lf 876647) (lf 1135009369000869946) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 81372987555860) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230805) (lf 981886984287633466) (lf 945857084602859576) (lf 121506572230805)) (node (lf 532543) (lf 927827290380402716) (lf 532543) (lf 532543)) (node (lf 1925227) (lf 1135026961187029068) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 107761266884668) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3309941) (lf 1044912086343712780) (lf 2483134469)) (node (lf 1400875) (lf 702640711539064848) (lf 1400875) (lf 1400875)) (node (lf 59929625468941) (lf 810743595270570030) (lf 59929625468941) (lf 59929625468941)) (node (lf 112434676543674628493180980) (lf 91265840758820) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 6346382602072256233604) (lf 13086851096) (lf 972888580119150612) (lf 6346382602072256233604)) (node (lf 32439284424723) (lf 94562832187416) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357961290) (lf 981883680853753908) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658288700) (lf 990899676537126980) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 98966516703378) (lf 107214061273134) (lf 8560090982201348735014) (lf 98966516703378)) (node (lf 66524816023577) (lf 6641602571436743295004) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990819) (lf 963875879145537600) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 97865662087204) (lf 3375385) (lf 3375385))) (node (node (lf 221207) (lf 981891934036115520) (lf 129756868476988) (lf 221207)) (node (lf 1153027620231119008) (lf 783720897994670124) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129722712141) (lf 12818907172) (lf 62129722712141) (lf 62129722712141)) (node (lf 3227973) (lf 118760544469062) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134560903) (lf 3506557) (lf 945832895347048460) (lf 10134560903)) (node (lf 8633913991695816810658) (lf 810727101388193808) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 50033618231379) (lf 95663149350958) (lf 50033618231379) (lf 50033618231379)) (node (lf 2039929) (lf 14496292900) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 878300893853155356) (lf 801731996492808228) (lf 11745222795)) (node (lf 64325255864371) (lf 98963563118616) (lf 64325255864371) (lf 64325255864371)) (node (lf 1126020317460381850) (lf 105560632983606) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1007735) (lf 118761350226002) (lf 1007735) (lf 1007735))) (node (node (lf 1261038683667218452) (lf 981891933230809140) (lf 1062968270724628522) (lf 1261038683667218452)) (node (lf 138001260109979) (lf 810733698457960476) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906676933) (lf 1135012667536048192) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 891803994811842598) (lf 3522847) (lf 3522847))) (node (node (lf 855771900466610318) (lf 10939662412) (lf 8117513256112264724548) (lf 855771900466610318)) (node (lf 97926681115943859833552900) (lf 9297969755648862617644) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307833233580) (lf 115461539823698) (lf 130307833233580) (lf 130307833233580)) (node (lf 3359055) (lf 127557845450856) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1006739467) (lf 878296495001272336) (lf 990873288056274964) (lf 1006739467)) (node (lf 11068532865973856010252) (lf 864770298393133072) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 46734814781461) (lf 1135002771931398190) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315186392) (lf 118760074985514) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10805715085) (lf 1135014318951071772) (lf 990893079265738788) (lf 10805715085)) (node (lf 64324987297813) (lf 105557948629016) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980353243) (lf 1135043453861691446) (lf 16980353243) (lf 16980353243)) (node (lf 8658067577) (lf 1062977068226936936) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698373275) (lf 13086916662) (lf 990889782341763122) (lf 14698373275)) (node (lf 68723570860061) (lf 837755298235498524) (lf 68723570860061) (lf 68723570860061)) (node (lf 15503777959) (lf 117655261069384) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 97865662169138) (lf 3359023) (lf 3359023))) (node (node (lf 352291) (lf 136352529055828) (lf 8117513257211776352326) (lf 352291)) (node (lf 127008023044231) (lf 864785691287486508) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129856946281) (lf 801717705861644300) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490135) (lf 666609718449569804) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 8707628891700623392780) (lf 1138823)) (node (lf 95668720124038) (lf 79169669234704) (lf 1044956074325377116) (lf 95668720124038)) (node (lf 1053955576127045770) (lf 9150512896649229615148) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16309182643) (lf 105013292859412) (lf 16309182643) (lf 16309182643))) (node (node (lf 42333143932933) (lf 107212852920344) (lf 1044916484390223892) (lf 42333143932933)) (node (lf 12953444525) (lf 774704900767711256) (lf 12953444525) (lf 12953444525)) (node (lf 135804116066455) (lf 98961147363380) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298289549712696230074) (lf 14496292924) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1220629) (lf 1116987276527599660) (lf 127557845188644) (lf 1220629)) (node (lf 66524816023607) (lf 113255335444504) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925349) (lf 1116994970223247418) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 828743704423890964) (lf 3293453) (lf 3293453))) (node (node (lf 121506840682637) (lf 1116994973108994106) (lf 8707908139066776682552) (lf 121506840682637)) (node (lf 1581247) (lf 1134992876326453276) (lf 1581247) (lf 1581247)) (node (lf 8255266859) (lf 113257214541902) (lf 8255266859) (lf 8255266859)) (node (lf 3244349) (lf 14496628796) (lf 3244349) (lf 3244349)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 7748515293456293724172) (lf 4630814725)) (node (lf 32438747488267) (lf 6641602564839673528336) (lf 32438747488267) (lf 32438747488267)) (node (lf 12322920488879339945998) (lf 95662612332590) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121147495) (lf 105015708942372) (lf 8121147495) (lf 8121147495))) (node (node (lf 774704907278172292) (lf 117658683621400) (lf 8707809040083765051412) (lf 774704907278172292)) (node (lf 92487031301390908245950482) (lf 94565516541976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139091) (lf 9298122882434240004148) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180253) (lf 1062957271447494724) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1237015) (lf 95668451278894) (lf 1044926379994873894) (lf 1237015)) (node (lf 136352328261812) (lf 774704902915325980) (lf 136352328261812) (lf 136352328261812)) (node (lf 7315726437) (lf 1135012667535753280) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 108860778528804) (lf 3490073) (lf 3490073))) (node (node (lf 778255) (lf 1135014321366990912) (lf 1062977062656868412) (lf 778255)) (node (lf 614467) (lf 783720900679024684) (lf 614467) (lf 614467)) (node (lf 68727060930605) (lf 105014770073642) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162439) (lf 108860778905670) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 8560280119092047478796) (lf 13355835527)) (node (lf 1417261) (lf 810727103401459728) (lf 1417261) (lf 1417261)) (node (lf 102158438020456222141603906) (lf 927837185985052718) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 113643749955258445950943288) (lf 129755190755364) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892968591) (lf 878307490923020316) (lf 93462515236900) (lf 13892968591)) (node (lf 29140480991253) (lf 105557411676184) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398294557) (lf 5637734454) (lf 51133398294557) (lf 51133398294557)) (node (lf 115457138689183988937637950) (lf 1062964968028889170) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959660571) (lf 1116991671687995444) (lf 882803388063383602) (lf 3959660571)) (node (lf 1126004372998078618) (lf 810733699934355484) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047274535) (lf 117653516157000) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 990883186614173734) (lf 3309861) (lf 3309861))) (node (node (lf 2214797329) (lf 113262784577614) (lf 990910678431400004) (lf 2214797329)) (node (lf 125357547602052) (lf 94563100704812) (lf 125357547602052) (lf 125357547602052)) (node (lf 1957999) (lf 127556167729256) (lf 1957999) (lf 1957999)) (node (lf 3490127) (lf 1062970467466182748) (lf 3490127) (lf 3490127)))) (node (node (node (lf 5033517067) (lf 837759150552727568) (lf 7231871355800711905300) (lf 5033517067)) (node (lf 15906218125) (lf 9298023783451228373008) (lf 15906218125) (lf 15906218125)) (node (lf 64327672045589) (lf 98960878780468) (lf 64327672045589) (lf 64327672045589)) (node (lf 9445854497302006923448) (lf 882803389875388466) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319057) (lf 94568939175980) (lf 14496006180) (lf 1319057)) (node (lf 101167217918100) (lf 105560632983576) (lf 101167217918100) (lf 101167217918100)) (node (lf 138553297944732) (lf 864793390553235514) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034753) (lf 765688911594078220) (lf 8658034753) (lf 8658034753))) (node (node (lf 33537051025421) (lf 13087146038) (lf 118759604322360) (lf 33537051025421)) (node (lf 35738221912093) (lf 864776895194464284) (lf 35738221912093) (lf 35738221912093)) (node (lf 8121032807) (lf 136347495825480) (lf 8121032807) (lf 8121032807)) (node (lf 3506479) (lf 1062947377721999410) (lf 3506479) (lf 3506479))) (node (node (lf 1466531) (lf 1135024766928781398) (lf 1044953874362597450) (lf 1466531)) (node (lf 1035945575395639430) (lf 9150449846254446313516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1657386792662171752) (lf 76972189777932) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3440987) (lf 76969840771084) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204363) (lf 3441009) (lf 828739301277106188) (lf 1204363)) (node (lf 3825524773) (lf 963849490866044944) (lf 129756868542572) (lf 3825524773)) (node (lf 59928551710789) (lf 963864885774172204) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727597867061) (lf 882786897200971796) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 81000834017453136398098442) (lf 107214061027352) (lf 7748515297854340235284) (lf 81000834017453136398098442)) (node (lf 105564794618000) (lf 85766739034136) (lf 105564794618000) (lf 105564794618000)) (node (lf 1108004270018969750) (lf 1116991671688036404) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 70926889558125) (lf 129755190755388) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 46732801155093) (lf 810743601377476654) (lf 1062977062656868388) (lf 46732801155093)) (node (lf 4362543157) (lf 119852807913496) (lf 4362543157) (lf 4362543157)) (node (lf 1925351) (lf 927847081589669952) (lf 1925351) (lf 1925351)) (node (lf 3440913) (lf 945837294735736852) (lf 3440913) (lf 3440913))) (node (node (lf 990879889489084564) (lf 107215269199936) (lf 118760409694268) (lf 990879889489084564)) (node (lf 35738222010401) (lf 1116978477548601372) (lf 35738222010401) (lf 35738222010401)) (node (lf 15906726091) (lf 136347495825492) (lf 15906726091) (lf 15906726091)) (node (lf 3375425) (lf 9127755836) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 8707745985290935238668) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 774698306382430224) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893197967) (lf 1135002771930923054) (lf 13893197967) (lf 13893197967)) (node (lf 7986798647) (lf 107764957872164) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140973575) (lf 13087146008) (lf 1062968269248233492) (lf 1140973575)) (node (lf 837768498751226002) (lf 95663149137944) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 138003407855819) (lf 1135006070466281524) (lf 138003407855819) (lf 138003407855819)) (node (lf 140754468946140) (lf 118760544133190) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 3691175943) (lf 98966985687092) (lf 882796794214907942) (lf 3691175943)) (node (lf 1531963) (lf 774704905331245084) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 963875879145603136) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 127552476479524) (lf 3440925) (lf 3440925))) (node (node (lf 1319055) (lf 117660831105096) (lf 7748524331441874059332) (lf 1319055)) (node (lf 1663171) (lf 810742495758942252) (lf 1663171) (lf 1663171)) (node (lf 110016382146554406048989228) (lf 101164197339192) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3424585) (lf 1044946173352017994) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7305658333200028598407) (lf 95668450910254) (lf 1044912087149379596) (lf 7305658333200028598407)) (node (lf 33538124898317) (lf 9297969740255699828752) (lf 33538124898317) (lf 33538124898317)) (node (lf 1089990970954113218) (lf 1135002771931103278) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710125199416) (lf 882796792805621798) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 149534722342924) (lf 85767007789084) (lf 828760191729549348) (lf 149534722342924)) (node (lf 33538930286613) (lf 119852807667736) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718556749) (lf 138546787188790) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105535) (lf 127557845901416) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 102265520603190) (lf 1044932977064640562) (lf 10537361555)) (node (lf 35738222026797) (lf 9297969746852769595420) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040927463) (lf 138546787221576) (lf 16040927463) (lf 16040927463)) (node (lf 3457321) (lf 828755799051796522) (lf 3457321) (lf 3457321))) (node (node (lf 12953329821) (lf 1117005970372755534) (lf 8560280149878373056580) (lf 12953329821)) (node (lf 43435608825863) (lf 1116987273641377836) (lf 43435608825863) (lf 43435608825863)) (node (lf 7584210991) (lf 12818907252) (lf 7584210991) (lf 7584210991)) (node (lf 3293523) (lf 129751499833452) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13624254603) (lf 89619861962768) (lf 801722101559345172) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 1134986279256653840) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1761367) (lf 837768491569725492) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 882810542673657912) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570207763) (lf 94562832375852) (lf 7785119780) (lf 5570207763)) (node (lf 65424633258023) (lf 5637734424) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810649) (lf 102260219117626) (lf 1810649) (lf 1810649)) (node (lf 17249050817) (lf 891789701160681484) (lf 17249050817) (lf 17249050817))) (node (node (lf 51129237020685) (lf 138551552344118) (lf 7453367412465659838520) (lf 51129237020685)) (node (lf 68723570810925) (lf 9150449837458353291292) (lf 68723570810925) (lf 68723570810925)) (node (lf 7584161865) (lf 113257214492748) (lf 7584161865) (lf 7584161865)) (node (lf 3277107) (lf 891813890416492600) (lf 3277107) (lf 3277107))) (node (node (lf 3557072901) (lf 1135026965952036954) (lf 8707854105766852788298) (lf 3557072901)) (node (lf 180326886875204) (lf 94563637723180) (lf 180326886875204) (lf 180326886875204)) (node (lf 1990771) (lf 909832137485139980) (lf 1990771) (lf 1990771)) (node (lf 3244381) (lf 990868890009763852) (lf 3244381) (lf 3244381)))))))
set_option maxRecDepth 524288 in
private def p31609 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48d61df9234a5ef07d497b45318a624c520d2c1f7034917060f985c0a6730474659473390761cca3aec83b0eb91fbe40387ee8f0f20ec3c3533784860d4a99ac163033541ee3d9882ea0ef41dc83d5333851202041285331a5821d6a997c72b105d4cb62b685650ce14cae0fb868b0d0a0b1a994c0d3019e00a21e6c3b307994c9e291801d04354c06980847108da4282980d0b308f2473283cd07906564c0254cc32b06262a6289dc68909e61afa83ccaef06323322231c3c108c541de83b907908f244ea83bc47108da41da992c1d506c2055c0c4532382da031c0e753218a9616223a2c7ab0e894c7e0ae8683089e12c298ec68b06a920e641d8838a6370cc418d832d15ad4c6605581a2a62f350c6a4844f1a9545068a093170302060c77853179e4605f478351419e323bec0bf8f9899a3431c8f1846f2421118e30b846295f3334457c507ba0f64504237913ea357426c8d5846f2349118e08a846280d700fc138806aa62b148c00e821c86af0e641ab53138b2601c4289823f101e1d963ce876499a30cac18c8cd0a6233d2c788817d1de92be6571831315f14c3e0858464a61b005400e8060a617006403053098ada15a437542b783e20ada983c3c10216118a982c68b06ad343669a8b9506c234321d7c6ff075d4c0e1e08462a6032b641898aeea5ff00ec033525583e6159410c476fa4aa1dba97ec0c105090d661cc8358a5f70e643458358a5f3058c0d052f78b560224129423b83de01c411d52f58bd21794299504583de01c4120503f94f22e040488bfaa077411481f903b083e416281fd04525ea107481f52f5884641168249045085240d2188c31125ea4bdc63a832f18f54bde18a831d19254bd61888ad1158a0c5c56346778dc21b6433b52f3884a10848f052f180624bb2977c1ef00ee0902976c541079d1ece40287b28e572014395472d8f3a1cb27eccfc51fb211b47d352eb885210ac78552e9a5d211dc2358fcaa5d33f142388fd8a5cf147c2908696a5cb145c28c8696a47f15bc91f52e382420622970c54b0aca02e210ac6e50dc6085414a52df872e1c140f383aea5bb177c1ca80c105054b6e378867d0b6a136435892d98bf24b5e423884910394b5637983a48d8b02ac05386c500aa00a2969c53f0d4a170a968c5430b2607bc038928f047e4b3e9288750a59b02e437d86eaa597198c33486eaa5930a5404180d7082d4b1e03b823e8ef7210c3bd51e9a58e151c2a191e8a58f442429f910a860b0e4c18252c582ca058420a52c38baa00a40af81cea58321543b7473d90921cf2953c63b254d4afe92a87ce81731a1c3428532816b02d400780b8843707cc10d52bd80fe105a91fc1f3247d4aee1cb83aea57306c407052b78d1213cc36052b582b212ca959c5df0bf54ac62ef820705094abe03f8418a55b167c2e752ab8e064aa634286bca54f0e4c10385df050a06cc18352a58d0605741a343d580860f520d2c617022a0b0a0d1c1a303760692951c2db08f203f409252a186560c64665529f85d6099c101529d81e602ca33cc0d9054519d633c86db0ce94a6e4098752a5331f9c42a872ea52f1a8c21785c2a52b1c243d652938a3614541fa52918d4611dc317528f83d600bc1348202a51b07ac175825904054a2e352850aa51302bc0c68193039d4a1e3d788139066204a942c2eb25031a943174761a5021d8293cc03924f11c2e385882d0c5d4a0e07a80648f8b1f14940c8430f5949fe00b800f00c949f63e288430ea149ee00b800f24f303b40315277833204b293ac545006a11e41e7527388e203fc09252718a8e0bbc101526f824a1d54394c8190e5149b63e288430e2549ae09d863902a249a632e92678e6e201c41f5265872604e431d83070cba1e1442a8834826b1a24265412f826a0044097406b80fa02ba034c06b001a01a2931c58324bf198433386ea8b8b0efc92f45c18aca016410e450b8b8a142c2e05261a4b204aa92fc5ab0112105a92ec69306a9496e03e828704a149660838105039d48b62f584468d8b06340c980a7039e041491646c38d861b64362522d83e602c4014818d032648b23dcc8050f71495e36b85fb10a6495642a881a8f6f210c3e247098e121eda929c10902614946421876087af153c1eb4005800a00042c9823e8fbb1c2c3ee524f8aaa0f92926c10b0259492e00f812c8eff1c2c3bf43d387760f4a924c5c30f8a210c40852478de217ea3e4c3bb07a91c3e38787c8a48b1df43b1c8330ec5490e08581328e43208c39045d58286051401445d18baa145c2e8524182ca132a91fc05d04390e9e1c783a6a47b02041448254a4770bc408482c2862348ec91e832906222b5a91ed23b19a20c3c57c523b86460c2c1908ae2a4730d9467a5237837a070c0d0517fa2fe460c2109188a2ff1094215917ea46b05840b28418a31748d48c5842d22fd48d62138421230906560c78195039d48c60df81c5034143be8ca82eb21dd45562398467231d40b68169031085646ca816c42d085240b27d7c3f91f5d437e16590df22a9406680c8ff705b240ca86fd23121fe0b348b042cba1be0b8416582dd21d148ce22789caa4630b3c17290e0a2ab48c486fd15505aa0bac86f5155a1e20b448aa5231a1d6454c16c917ca45f0154916c059039d48ae01f8132a45348a4787802f1de148a601680331de5) (ReplayFast.packedGroup 6 0x4de60ef92f8a6a748d4223470f881a1c3c3a653498062028299cd2c125b94bf6349835892ab4be41b18c8684131a2427786c081f72d746549353197a29745ae80fb0412324c37c81d312aa255e39087a526f20ea24aac1d32691082652e8b5d19520a5c5e685b9193e074c2bf85f725a24d2208cc0e10e4620942fb857f193d03ee97e8cc1197a29745ae8ca90126074c61980c101c21c6c38e92c10e7a4b7411780fb19264edc64392fb02aa061c659811d15a103ee6198cbd14ba2d7465492fd19820a8c96f830903a6024c06080e10e364b0496e822f0bbe216439188250e3a1cf438f875d0e42255c4aa825704122b4464f857f256617dc11686cd0b6603ec64392fb02aa4ce40c340fb872a055c11b81870e9603ec08c87070ea2080a97eccbd14ba2d74654809303a61bc42da93b918664eec14b8c9306f64bf49b853bb995232f42da869914ba2d740498bcd016a17441c19030a77303042ef92d4a76f055c1b0818aa6e30dec9b853b58f7e0ff29d9c6e705294ec60ab867f06914ebe2d0824ea75b1bcc9d5c3a70d624ea641687a0a74f1fac24253a5a74203929d1c04107a54e1e37c9386a74305449cfc7330e3d4e763ac87b4a7374b0438d53998d06100c2595397874a4e569a78150a727031421c53918d2a133a9c7c11d02994e360a08484a71700fc05853898bbe4e1a97ed3870f421b4497e5387a6be4e169aa85f8a70716d437884e502b219f420186b126ca12ca9c0c6b10e8b1d14428537f82ba1a0c1a4474183161d04070537d82ba12ca9bdc22d26f30cac56853778aca086a9bac54f07a14dce9ad83a6a6e31bcc1d3536f82ca13329b6c5dd086d4dae2b783f6a6d3056426e93678cfa12ca9b2c79d109d4d8e2a185fd84d24a3c94d85c28297052c39c87fa8bef17f436585f6a6c30f14659535f83aa4d7637c83a6a6b71c8c3d35359904217ea9abc5dd07b610e29aac7a9104d4d4e2708cb2a6a302642dc826ea69f1cdc3d3534d87b60ff29a5c44f09614d26072809319514d1e2248cbd195a4d162bf93438bba17ea9a0d2d101c54cfe07a8068a67b15fc95953378bc20a1298fc0e325a217ea3a0c7210e814c6e3ee87b0a62719f425852fd905a1ac2979c7650e9d4bc6026804f039d1c36386874ca5db4ae40c552e18372203a96ac0e10bf24b463928826a59319f441952c78186038a95ac1150c2e0b12953c00d003204ca951c73302a11b1601f86c4a51300fc944529783de4c4a948c3bf25914a3618d92a6a4cb0c7493252858a7e4a42938c5472509496e29f9296a49f0e6499b4af989f24c7a42ec42725e5216e21692f090b30e5497e4857a6362be242ac1f325c121261c792d4908f0ecc976484384d24b4241dc599258d20ce27c92b490470ed49274807806649c2402c54725191fe601a92a28f5707d492d43a9871e0ea2141c395050508f60f7823c848307bc120423f83de08fa208c3b708210f8e1da83e287cf0ed41f3430787260c1a142c395050909fe1ca827e881b0edc206430387260c0a180c39306010a061ca8280840707ac10142b983e20ae215ac1f105690e961c783a487470e3c1d143a1871e0e821e5c3b307950f3e1d983ce88b30ee422c43e5876a0f921f4c3b507d1115e1dc8456896713e4259443789fa10da257c4f9095d1d263d587488f531eac3d4478d8f561e323bcc7ab0ef11ce63d587388e4b1eac39241b9900e06e23a1c8070e851f5e40387d68f3b201c3fc4723900e1c8a39bc8070e6d002e3ce800a8f371e743cd47598f3a1d6238cc79d0e311e0e3ce87828e1b20143864717900a1c5a3efc8050fbd208641188208fab208c3ea47c190461f023bac8230ee91d7e411875e8fcb20ec3f247eb90761faa3dfc83b0f7d20b642488468feb21243fa47e390921f8a3e6c8490f991e4642487908ed321243b4480b90aa202a388c8550e211fce42a87f28fcf21543f347cf90aa1f3a3c7c8550f1d1e1642a8784903320644164801903220023ccc8190f311ffe41987fe8f2f20cc3cb471590661c52404c84310111c1e42187068fb7210c3ed46d790ba1b5a429c8570dad203e42d86d6901b216436b480b90a61b5a289c80b0a25202640485128e9f203c289474d901a144a0dcc74d03711d2e3a581b88e931d3c0dc47478e9206e2388c7470371002e388800a8e1b1c3400547078e0e002a94fc1eb0a7e4a7a1a3c391068d0d261c88348896313e4258448389f6120a240c4fb0901121627d8484887313f421c440b876e102a207c3b7081d10261db840888b70ee422d533383ea4cca1ebc3bb07ad4c761cc931c875f0e5c1d7530587324c12987c3c1261d4bbe2cc92ee842b034c10a52c5877e4b12957c3bf255d49d61d99274a51f150c94752a587224a9295ec3bf25790f561dd83d4a67701043e4525d8732497298ac04307a50a561cd8294849b07d4126425183ea0942127c1f5049d0f461dd83d088370efc20d4415877e1052209c3bf082548ee0fb923a88bf0f0422f435b87320d6a1aac39906a90d4e1cc8352843b07cc10e421983e60862129c1f504a548f60fa923c857f07dc15f42c383ee0b0a230c3c108c1085e0f9821687ef0ef41fb42c783ee0b1a160c1f705810b160fb82c484ab07d412a43f5877a0fd21f8c3bd07e10fce1de83f2882f0efc20b4419877e1062232c3c108c9)) (q (ReplayFast.packedGroup 6 0x2b56573831315a9154ea4885531b7214f429d8e3e9b733ac42a48e548aa736cc2a994371bad36de3c387468aa736cc2a994ae9047147c2e545539b6652442a994371bbd154ea1b8dc5006e0ecc0f583990736085c10c94372952154c00b851f1b7209543028db729761d4438488090b32208aa5dc399073609546db88051b8552e61cc94b782120b1aa5ac0ed27c9499e933814ca9671a9c31754b1872e215c19d8e36a95f50dc6d754ad896a117aa55c00d003204c2a54c3990736085c00c82c70a420862a47c07d04a93726038809c9047523c1cd8217043250dc02380170a3e37246e5841707f210d44114553a91e0e6c2a98555043601446e454a781e60a9aa52c3990736528e2d5808904a952863f7880ea92336cc1cd94910a2a0862a4fc593101152763958124a937166420654998a3e105aa48d4911b65525e27e80c50371525621a949381b2112aa48c39b0f92003410b548f873652362b7805d0435194e7438ee70ca63b7aa45c39b24a952262cf92aea90f018ca42c0170161520e5e68188a90315541f1547f896a4abaa3ec073014151ee1b0837b1a2551e61cc839b0b420f5c0078254a8ef1e2c39b814ca8eb1d54a39c8190c5151c612b82a0a8df15341e8546d8c9e0ceaa35c39928d3045430b82c6a8cf167c2e55465822e0bea2dec8130b79518e38a809c9b6750ec6d9546184e65152a2fc39b072e0a9aa2ec81b0bf5516e2ef828128b31de436b54578c76504437a878c853f03ac14f544987320e6ca244bf797ee0c545ef545587320e6c9d75453862e0c54091932f0c59334e669831915f5514603880a0a89f0d042c990448e2b1c543a9544d833248aaa25c19b02fa2d4c5a8836316bd512603e824c866f193c19b5447890e4c1aa22c56307ed510e306810308b15106101862d287f20643aa543d8a9a0f52a1dc39b072e03d41535439872e0cd2a1bc39b00a2085aa1ac5df0bf150ce1c8867f101531fe5aa8ca106de31fa308c6150c2150c633f86b0a85f18e432a53b7818a4edaa16c42d214112ce0d884b2a85705bc34a84caa8531c043395427818e032401454258e02507aa11d35b075150860ab867f068d507e0f08508a83b19040a08306a7630e0c11893b0a83704ec31c84828f271e1c3c9541989ca4e02a0bc7590e9d4e061b79380a82b17742fc54138da217caa08c31d027218ec18353438afa4d0aa07c6390cb1044e81d885d238e10b48ff410f8226043c0e751f9a3f2414c21091daa81b16e42da8c26a81716e4594540983424be40b08252a80f07641ba86f306420e92a02c6f30cfa13649d554038732058c0e7540182c60d620bcc14102f14ffe16493e321bd4ff60218130a7f70d243c887a0a7f301f49fbc5a104a14fd6341937ca7e7058c98253cf89ea078497c4ad183a61bc40498ad08b1b202c9e7458b8b1614542c652ed83a61c8c3a192eca7e3090c1ac474b8e9603829f7c7470e6605229d2c1d727494fb606b844aa7d706bc1a453e9823607440c453e78cfa1ac29f2c03b00c54f8e08482be8f1b1e3436b53e187820efc26453df82c6067a0bcc64106090376390817901b94f763128121218d4f6e37881d30b6e024496a53a7a74e1f4a9ecc7490fb11d163a2818aa703055c33f938103154f5e0ac84b082b7056c1a353d18e321ed29e6c6e50d814f069ca83a8a6f701041eb42498d2609241ac536180764bc40145347a362424c23c919e998300ec9788060997b00f41e94cb98e661e8c1d44cad8ad60fda654c16509e2068264fc8210bed324e08e818698f7075c0714c33874e062c5e6c7430f4d2d769ce83cc95a316d49dc40fb95a203ec0798cbd18f6324c37c8449195a177465481e518662f342dc85f9104e1ea49ae837706f20d7c9e08b5c986732f463d8c930df203ec2248cad0bba327c14c8c33018a15fc9a3881f1036209c3ae92c10f520a141d4821f26f52b4663d8c9303b22b4263dc0fb195211246568c9f197a0a6c14e8c33179a0e54062857f0b7217dc40d92c1256231ea054c0a9258532ce2ef92b10ede17e2643c15f02c200a252ec13902a1255e0b281a081f729749e680fa92ab1c943e140fb995232f452e80fb0df2324c4ab80c118660a5c4aa4957997a32a452e8c9f0afe038c38f87bf26c20ffa07dcca9197a297407d8955979a02542dc8c9f023315fc2fb92d101c903ee6548cbd01f6078452e93d118660a5c649811912ae02ec0618cad0bd6327c2bf895519821bf4643808d014e09dc07292b70d821c7c34387bf08320ff41ec8446990f078465481a102ca32e46598c9315a20cf4034832b1f0d25562da85f7104a209c39187a901ca4d74046895492af4f446198297192629744ab80e282334f44619829719260e6c6548cbd01f6078426884f109ea32e466085b50cfa4eac1b18c8702c6493c12183590d1e046405d81cf021a0b0a08cc0fb09ea33049e88c33052e324c2788cb90cfa13446548cbd0b6a4eac1b18c8702c6090c1ac868f249e078452e8119011a066c9eac109058532ce2698cb28e971c843a553d38fea1f429e8ccbd0bbe297406093cb193d4f3e40d85f8a79b075c56853cb8afe4c7a9e4c16325f54f1e12f91b6a78b1b6c37086c0a7871c6440b53c1990e330427a92f8a77f042c09853bd8c921baa9ddc403276f178421b46118c221baa141c5e10505) (ReplayFast.packedGroup 6 0x116c25384191f8212a4734cfd109fe3f5a728c2ef0c0603fc728928f0ea21d5c3aa87db0e56206422d92730c5e4a1425381730d3213dc7e6482f85da39ec0be882f0e5649ca72dc68b0d79395e7868fdf00563d0c72b80ff1e864a3c3ab872b024a05f47cf4e5785d23e7a206c4270819392e29a8e4b1cae489c890905f1cb60ba48dc4e5b81fe00ac94787570e5604940be91b89caf3f3c7ed85351e123cfc728c60301fe07ac13482ef100e1d443aa87db10321164316847f0c9e1292725d0c9219641c47f58e511c9642f2728c2eb212d392e301928f0eaa206431786a31c8f13fc8614e43885a0f2a71ac6e10db61af2718c5170a2a10ec1fa8e1b802e105a70bc0370405380e0398591084e4924206479784060e243cb87529bf300bc77e4df1848e05ac1a94d1382060b4415c8d13040537ae98d83ce9bcf0ae43fc836f0c5d378e00f80b29a271dec3a84c738aa6087c1108e7f1c063ac2106c1ed041608343864c3383aa30ca616c0f3016930ae081860d08b51df63b180030efa39d47478e1b1bea00dc2a482d70f021d5c3d98c2d1d3e30ac42384291d3213fc74a4c2b9856386a616c0370a9239d470d82d70f021d441d994b11cd20be43ef8c2b88f23a823efc55303da0e641cd8c79190630c41588df08efb1d8c00181c1038e52bc6fc8ded1bc6066c01b854905a21f7c10187510eae1d6439582f90ef92da620f85910b85083e2a981ed07320e6c107477d81fa0ecc7218b690efa0d046158dea8efb154c1cc877c9857154c0f6839907360e5c1588361185a083e108820f0e9e1c1c2c7806d04a92da63fc8e148fbf095c12c82671bd65154708400980120ae23c0ce8504051d8e0018e3b1c6a1d8c16a8e5a8ec70e6471d80031c6a38fc6f38763298238c41a08c730aa61df61cd820718551d8e71d8e3505923ad470b8e5b0a8a181472587631c625294a2494b11db2391c12b8e570b1e107c35292d30c5e206440a47639cb6392c2a2803f059238ec37283990dbe0d043b180f90efa04b40cc86bf1a251df61cc83970d4e39440cc8b6f06f633d23b1c3410c0a0ae43c0877d0ef61f7c3b1882916d1392e01f846d08e6392c728810b24ed2da631786990d4a1a9c72b8e5103322da49778e472912129c25a845b1c953ad608b82f88f070ae43c1874e99f707641d44bed8dee19644208bd18f520ea25d6c6f707512dd65e8820717592da61cc839717da2dd41bc8b6897db0e641cb8377070633ea03ac37b17d901262148846801707b403a80490015390e1cc839718e631d41b08b4e998b2d8c6658361198936ce18482f2853f03b46e24003853e000c72d482b84ee02ca3a6c36f19e9000e14f946b1d6a379c3a682c91c7e000ca5c8e1707320b1c00880f9003e0064725846d0c0620ac6d9862c905700d42368603076620a441788190fb61cac22c812508fe05cc05b882b1d7209dc72b482b8aa607b42c7851f0a260fdc2ae8e428e4f1c1c39340038006395c29385190c4f09dc2e740038a4e3b6471885190a4251ac725846d0c060b241d9855303da164c41580031c761a94317862710521ecc40483cf0aba107c7218e4701e610ec225482b8a4e3b6471885930a321484a358e4b08da180c1648e3b0d4a0984317862710561f7c409845b1da64b4a75cc6031dd91d36a358399057e4f8c160801101f2007c75c46278766154c0f6882f0e9a189c2ab864f0b063952776c46f0fbe1ecc22d92751da7129c20f92af1c8d3ae672d8e4b1c7e385c23780350bfe38ec1768ed31d723bb472b4ed38dca1b7c34c86bd0c5e09dc41780b70e5605cc9394eb988f200d41cc839705da1a9473d8c89192a20bc1b0949c9d6b0a7c75a85451c7d3ad672d829f853e15242a38eb8853f0a7ca2f4e8b843e3a2a2dfc5930b7d3a9e00b80b29d1b148428c85889b8b00e4a434dab8022007c058429f8aa6087c6e2829f298636aa701c3971b9f19b419d4dab9b9e378c0758daa9b9f154c01b946b03da373c7018e851c2a0bbc75388069b9f3a341778dce9d1b03ac6ef4dcf806e51ac742820301d63a9c6e74e8584ae38761cd83970541371614f8df91c3a3a346e28e849d4f180c23880ff0ea21d5c3aa87db0e56206422c9273024618b431781d10dde49aa6e2c0eb1b893a361778eb89d0b3a3475a8e851d1d3a361cd839729753a16019946b1d4e099c101875510323ae473dc4710c064a0214fd4c30aa60e649f182f1053e087c73f4df1842208e4404429f87324f8c17882c90aa60e6c1cb80371cf620c43ac8203043e531412b829f1be139ee1cc93e305e2154c73d821f1be139ee1cc93e305e252e4084946b1da63a14746864f072e3bbc42b8e7a9ddf17fc164862f0d32193c93885190a423bb42c48eee9ddb14642938eec9d1b154c10f8e8c9db30e641cd948e9d0b154c10f8e849da700fc76c803f08da11cc93b8ed29ddb09dc2e94ed99db2119c93b8eec9d0b0e649f182f1059252e42ff8e8d1d0a18b2a62c553043e36f296ac5b525a93a161cc93e305e251ac746846d1d09530e1108552a98309c4a2454bf8022007ca5ec0f3016152ee13b82a4a9630e641cd85a1291d52be079945ea4b7164c92d529ba53616fa6ffcdeb294a37faa45c05127c936ce32794b08aa736cca458552a923149c12a54378f721d326ebc31d065e2f4a6dcc51f0ba5))) (q (q (ReplayFast.packedGroup 6 0x55fe06293a782824e9aabec61d0c3e2b32abdc62501f54e9e1ed8641274d11f626f83c5023e189423e814caaf316041ff555f8dde1874aaf47e389fe19ba23ec47d0fc61cc2abbc4f326dd499e9338658aaeb024c59a4c01a7763002ab9c141090554b6ab9952d16b555ce08d811d196154b608f8b9caa2754b4a898b2eaa5b046c08e8bc4969f2d3c08e8c789d6b3ad4a9655718e6e20fc051541d872619043c6941caadf3cfc16c8f74a74f4e9c21c556d89a6100c8e354d983ba5362a94c139063a54a405147f1878a0ffa3f6c14308c91f5609c83db0c8212143f687f10faa1ce49ab81ab02a153be09c94eeaad713342638169260555a631c8484906f20b441b556782720532aa6d54d0e5d559627784ccaaa315ecaa85563a4b2051aab0c63b063a1972aafc4df0d69557608881cea317462c8149021083e408aaadc6a90d4a465234dc69b101555667ed8fbf084e3c22aabc55d07d1555620f8846aaa705bc0b38464aaa31bd4932554f8c3a197a2dec5bd0ea555363c28306aa970dec424554988063eeaaa3c7f50f4155160878464aa8719b42a8474582b21d149f355418cda162a75aceb51e520b5c7bc553f8dc61b7435e553d8cbe054e41f8737029f054c0d4814eaa7706bc0c4553985de11e493b539783b24e5a887d1092006108488755379b0a16dc6c355358b6e34daa99c5b70b72357aa98c16f06b554be02c821ca4d318ec93494f8aa5b3ad47a14faf9f9e3ebc7d24fb79f6e3f741fc8facaa571964a94c83f2a4f1cdc0a8552580b6123c1fb50cb8b7202642019048a14b4294a6f90caaa47003c00b8066aa431bbc31d813925c1547e1ed934d090a1f9c3de551d862e2aaaa8dcbcf0b6a2f02a8cc6412a2f0f6c2425515aa1620f2a89c11f1675028e31d865c813f028c000809eaa230bc40cd550f82c60d5aa86c839103d542e41085f2aa13542488084271ff15426216841f1ff5541e03e80b2aa0b30445f3836317e11c9e3938124aa0707740cd5501887a4af2a7fc05307e953f600b8250a9f7146428a821d00320b1a362c1f30d89344e3068d12a52f098c94b4e7b85da39ea73fc02f1cfd20be29f882ea9f3075c52e53898df24e229eec4e327b94a461cd9290a9cf157ca7352778a9249da940c03125013b4e0f58ed29d3f00b474f526f806249ba5b4c54116d1525e1ca9496a89f0984a2753bb818a4eea9ccc15d27314ac61ca92b0a9eb1524a7a423f84c608faa7bc37726bd37e601b8df8a8430dbca10537183aa4dc2654c1e11951216e1d9885a907707bc41d480783d6201a3d5c2710f554fe613a93f8a9eb00dc1e5524988e2492211fc0710b2608faa79c4b508314bfe02992fea9e3157c2b086eaa9df18ec18254ed84863c32078c01f002203c40cb80b0a9d70b8c1738f42a9d3148c28d85828837168c20d54e78b36152c29954e58ace0fd2a71c057039d53860ee80c9039d537e239847921855376178819e9d17154c1108e8aa9b7184416254d9819a073aa6bc1d9029922e60f983bd0ade02e245bc8b7117214caa6ac1d503b60764504519ba33610a420f91a6a3374684211919a96a72d4ca6a8c8f02362bd2a6ac121023a2b1a5a9ca9d16a6047c5bd54d39e763dcc1688f96a9a3113c26b90b4a99f030c3d3872301c553362f18532a99716dc37885f8a993079c3828508a98f021c25d8418a4ef00dc93b54c580fa094aa61c6dd0dc61aeaa60c6fb0cdd52ee0ef92baa49300cc1779248a963181415b47b98f721d5a028c05124f1527e161949d80320872929c2f124a55256178948f8212521e01f81309d1f119c20e8e8ea8bf07bc29b949ea7b3023413c53d18f6a1c646e453ab879e4f4405053a98f6e1032985c0f500764c2c098536b8b42094a22ad3d1079510de9ec843687c311541f08706a6b30424162532f895230aa70bc5491c2d49ce41c880ca493180c9249272a4d70cc49354db98a2a36e2942c54f07a94a0621083cea4ef0f3c9ce8e16a4b7098c92d526f88560f3a924d32f0c5d0a0e0628282a37343241d451218df20e8a864d3590f49425e9d486aea0e3003428a87c8a0bf014497f4feb8216118278ac59f08253c4e37e84f5283d3c3634a816f06b12b9e1bd836f15cd3bbe379867d27553bb602e936a9db3043c9814ed384d2201a75cc25b1ed53ad675a82d905b63c3a75acf1505de3cba758c56307e939fe1328e7e9d430bac13282028a27144c1e84e9f85da05f49394e998d12131a747c4a91b053a162d085ce9cff0ba40be926f040539d62cf84168aef16ac20c4513808200f4021800d089a153c2a685130aee11c49748e5789fe3f4a723c26720650276206949500e6109c04e45778aee432c85e84691c8d15de28a8f271e1e3ca4778857704423c4410d827b050e210c7894e5182ca133a725c6f725c1144e72585131ca110360398591081939467938f0f1e523bc43018577251e1d5440c92711e3115de1758f188a27145c29a85150056003c0068e570a263d04779882f1e65144e30180ff077207ac1778e511e1615dc22c845b08fe129c1fb84191dfe3c042aa85910952144c78388190e5218bc93986990b6305cc27b457785de07ac3f087dd0fb61d6441488070c5e18b42bb85b10a25394617781eb0c0639443f087db0e5a1d644149273100e18b42c080991aa93946728860301fe) (ReplayFast.packedGroup 6 0xaf2a29c6892aed25362d195008f070c2ca29443789fa10da1f0c3b507c107c60f887828fbf25343ef545b872a516a659c395196559ae37186dd2c421af2b34c5eb0541599e1958bf099bb337418d832d1991337666e83131a4d539622094e4accb0cac1968b22acc75994b318d34accb0cb41988af0a7a34f441e5566386562c4ab03cff32c0d59862af854d0b0d597e115875d0f45342e6998d0b06c22e4ab27c9f513f6113c4f64ff39fe6593ab2ec5a3082558165f89605166d3fce135826104ce3fcab27d64f1fee0974808564f84d2593a2f6c55f0bd91d7e3af8734aaa3081caa855e982a24d3c1d047ff89ce1ebe3ff87ae8ad303d42b455d788e240da866cc4318960d845a44ff19fe2097c86655c384ca096480382212029566e87a8ff6a34744d48798221234544fe8f38221227d402e8058ff9044240f289ed13d220a08848ef54f5ac2659322b4d5c329ea0a6422495c52b4a5684aeb959b2c6a15a4af4953eacb70754b2055c3a9ea570c22482992b8a569437394c12cb30a7419d56578ad20862b24d6492bbd333e667831915ed4bce2cc92f310755906b2095de97a31be40ec8bd1104d53d6a7a953eacab3c241118ef4aa770474a9d56539e823e2c10f8f5a9eab3f3c7aa82211e75593e131826b21ad584eb279612aca3210c7b3564f84c609a4796564d9fb63d041108f5aa9eb5934b1094f52c6959362cd94cd0a2a570c22485ed05361b9cb1094c10675592e2b384410bd959269aa95f0a6bb59049ae4eff9dfe0fe478456478b0215fc6cf56458eb2080ab21c5810afe2c9ab20d3552bf1526e03b949aa00f099412c9006ac3b004cb0e4ef784b23bda87ad0f3084243d2b1fc47308ce3f2a7abcf571e7a08847ea563d83c60ebab0bd6171de658ee12f8f2cac2f444c12d9626a2273bd41108f08a0df444c8378471223953d62b4961696bb385c2a4803716b94226843908f08da42229cece17273a53d2b1cc2fb2bee0bcab1bc53d244d58d6b168f3f1e56088c798562dac5a089410f8f58ac5b58b47c456339f5208847a656318a8214ec88f562f8a7a150c2a491e4ac5b08847a4518fac5a11e4237918eac5b461c23891808097012c0f680770e1958aeb158f1b1e3e11b4794562bac5611e42378fcaac573eb42388fa2ac5300fc92656279ed208847a256258c0618bab11cf9b1e6608847a556218abe587e2a58586ac3b00940fb961b825a0be2b04c3612c11586668e832b15f9585e1478218ac2b16042bf8d90ac273bdc12e8ef29d733c2c75c8f40ac231b743738672ac1f09648d7560da3b6487c23692088653185c194560b80663c6a864c54123d12dae5b58b7717de0dac6784bf797ee2ab25f2c6f921924d7a5b5cb6b06ee0d845f24b6b966a0d7c5b5560982ae30caa8ecbf72a3a2ae2933c11d03a20c749335607a062452c12d90fcac0b0d841bb8be6ac070dac6795601821e1182affc013004202daafec57b0bf5230ead388c2abf742d423690a2abbf1be41d455a7abbe0cbcad355f98df217e2afbc109025957d618395ed050157ce0e88c92abe31be42fa559d8dba1b9c338503b8df217d49aa935c9a374c74ace930492f70b1c17c48c392f6230a5b9cd1b06c60dec5b94d1b97520d8468d447b883e11ea42ec5a3087a104a089d03b02262174217842b239557be2da9430a6df13c49b755ed8eea1e226cec4e509b613846ce4a2d83b2074451655eb8b36172aaf4c59b14eb17242994329822a1192191d5e9064629d41948a1486470c841918a24abd303ec528832f141d555e0259556abcf00e403155e587da017aa42c00d290956ae1b48b6a969f56ac5a755e3824e066aaf0c37b0e89577ead38317114925ee4da831512f5577620e842b208d54460b1951106ad576e123808aabb30f6c69755d78a4a14ac2f655d586c62db2ae9c139060157461b18b6aab9f16d491240c98192017aae6c56707e1572e0f28508ab8b1454ae24cf79a9e2df41b78cf699b304ec09c8cd8ab931bdc37c8d76ab8f13fc8ef55998a965662ae2c5170bd934560ac81571a29566e291959aab871b8c36e95c189fe1afaadfc5a3082d56f68f1922307f247c203cc07b00f2073aaddc5a504a105e61568178ab7302140e755b7831a02da952c2ab254956d60068017016d56ce01f924b016d543e18e950e8e231c4439755b1878250ac4ff55afaa1a196aad6c377023a135ca9d550f8dde543aad5c11b023e2d92ad4c5b70b7232aaa87c1d1023a187493342bd857a543aad3c8a9063a2592ad2c55f0b0d568e1038f588e23056438855a18a42149c2f6485389fa4e643418852aa770744a9d83a4ab3f04740ec837b09c62124a9dc7a30f4e1ccc3a1953aa4cf04e431d9266830b06240c28425276d56760b58250aa2b1bd430f85b52a2a195aacdc5290bd94b8e0ab836725c555c6ab8814caa7754ec0a648538fea214aaccc55f0b0553362cd85ce8bcf179ca665597967e0dec61255958dde187432c5593802a008c05b559186c60d22ac6c57b2b19563e01f812c9baf0f041de849897ef375c5fb489b9132226c299558d862e028aac5c2ed223550b616d90e48cbf42fca168fe68cb7197c364865aab130d8c33f95878c3a1aba83bc20720ed1fb624f87ed093156160408250899f4c0c26755839af635b43118ca0ab034e649e9d3d32775)) (q (ReplayFast.packedGroup 6 0x2c942dd8257157e077c1849333159a5a6c56e8b23040e18ec377879115d61e4c34987890eea4ac459047938c76081c0d983070f12208459085df2df51e461b6867f04621e440d881b306921e4c183533383f21d9c592837f0b76095c2e890fc8ecf077c9998acd2b72287414e829b156a2afc5909721161616e4b9185df03f20d94136876725820a041038adcae4b4afc9dd572395d613d4a4752b782ca514c27992b7033e20ae41581a0ae4308bc11893c915d55c7e06b95458c1e5512adccb212666077c1d784f51e26523caa08add15d62bfc06c8acd0dfe0ab403486bf0afe1a141608f74a667077c1d783092d362b74591863b26660a5c55a8b210dea15f432e883d104217dc2dc8b0aa6675a6c5918add157e4ccc14e8a1d0ede2c82999d5b9157e1bfc0ef83af26662bac55a823115ba081cb4d8b230c760c241cb8b210dea15f42ef95f5050204dc960881b0bea54447f955b9957e1bfc0ef83af26662bac55a823115ba081cb4d8b230c760c2404680f3143a030413f87730eee1e1c391830703520382a88c24d27d70204adc53338d164f24a8893f90d791a4e0b18303060e0aac09b835706a6500c34993328f230db4118867f04fe1dcc3b887870f224fac183571dabda0c0a9cdc2070182177c42c918fa736038a15ac60506820ad2844d18f211149961039264ae370c9419880faae33269c4d18028915f22bc4568028ae2f15f41155715829e32e60ec8cb8ae270eecb858eaaaac7167c20c541b83b2506aa8ec5dd274d480eab181cea02f14ac28e85d2a007400c12c901697ef274c4e489d113aa27342be861d24052f9e5fb8c1106c62f9a5fbc37906be343a38ad51d17ed026e01782030e2a026ab88c54b0b12172ab87c5b90b763682a06d40d184616ec6d2570d8a4a14742c2570b8a52146c2e5568583ea5a12970cc8703353aae27f81128d430e2404d83850d42076c970433788e20cdca204e3f840e2eea639ce3f18e63aaab84c02d02fa0282b83c36f19e55c161cc82f1057d54761ce951ca41342fc8ed846f241155fe2f0957e94eb29d435e45c38b26170a83dc46d250241ecb12445b81fe11c4301845aa827504c356570382ca0784278819eae03135457c548fa7e6058c97c948f033d4f5e26b93d68feb191c24c44838d921b1c227848309621fa63fa87e8adff0ccc95d47118e2205322f4c39b0bd21baab7ec1dd01560682b78c56307e105b60b696f0ada300e4b6856fb8afa17d2b7cc84b10725652b7bc30925bd5bd60b7869506ad5bce42887a9074d16fe40885beade305a401456efadc23b72934c31d24d15bb65e683a4ad1f5a3c29956eb80764932b74c1c909414e462b184a08d2305bc9c8468d8d1a1a44299524b801e492ab73c5610c9214cab72c4731db95b8e40084e8adc311dc71456df84ee37a2b6ec0312d961f141e556db85d649dab6cc4fd09f201dc2cc8410adaf147c2e756c7ad9a5b1cb6756d58c8e19bab69c01902594a2e135928a905701fc01f882aad9713f427c96caad9f13e4b67445789f213ec3018456ada301fc014531b89f213ec23686032636211ab67c6a309cd4c6e98d8456ad9b13f427c85910811520627e84fb29015b2e039840aad9305fc27456c78f6e1ff2a2cc10b00510ade30682b6a5e70314a2c41ef83de4bca935c1d724d55b1637c96888aef02242bb456f80ba15bab61c6470ce1378e0088de2ad83004c01080b2ad7f4c540ce5575812a55d22b7c56f07e95af679f8fbf1e123da42a3802f10764b3c10156bb9e7e3cd41fc8f36ad73107493b449f8c96127a2c4c51f0a2e1622b5bc6110581560eac1957b1936187c6b554418a8e5102abdc61d2af5183e309860f0dd55ad62b2821cad67074c1c1809103155ac695786930b560d62b57c67d09aa1aaab56c1db2d570de41d356a9824e04a49945337818a4cda743ce87039d5a9e1038858ad4b1b4c32e5299823a053494c8482ad47062439e87a107415a8632286430a655a7e1d481b30f461cccb4c569d83b60c5465c94f894eb171c53a569b8e060ccca5d542383b6508c071541b827618e437b83a90f461ccc3f5883929ae506c2388658aad304ecab4569983ae05429a7d34f2bbd5a5e36483a8ad2b1bec35d476f8afa1bd406092b30ede4ac2b49c6d30bf55a4628593c3013d5a3e0108418ad1b154c72682211dbd09be0fc826ead17191c24f56898bbe03049e5568787e257342b5c56b0dd5484e233847324255a160f98294ad07076c9ae56818af656bcafe567f80ae0fcab3ec5df2bf954360ed83a6a85f15ec2ef950d285d59ee2ef82850ede57f2901d203244612a490956718bbe17e43b78284abfb1bd4afe54598bc24edcb388284a47313f41ca85e128b20a1241bc8370d5942ae85591ef08ea46fa5f4d2392cf62f141ae8be8acf70dc41af8c82a4732fcc91c8c8ea70b17749ae5373a6e60392480c5dd270923f647e8901005159e696f82a8aa1b54342fd5677837e071405595032bc604a4a1356758b4e104a932c58124c959ce14193b72ce31f5c3bb53858df24e141d1566f8a96147c2ce92cb0b093a161398e84acdb0d8c5d3563188f22d72b14c57f0bed49262a392489cf714fc73d482f805a20baabbc5492c6155960cc9628a19316b48644a2d83ae28b2a80c6892ac953be18e94eea72717849c942bd8d1e) (ReplayFast.packedGroup 6 0xaac08081cd05f207b60058c73250a09e499d854d2d19073608081cd005e09c470341cd87360e64a518ec703da3b8c2c881cc83db09cc08041cd876e040412b82ab0592002c639855303da150c10187591dce0be4302874f0aae50f476f41019d2a0b241cc839b020239bca2a94a3049e51247718ec70b1e381c2a184270bfa1a9477341019d2a04042a9839907360d045ba410184ce096477194551cdd01b606c82a6801739340e68e79006e15240058ee31b4e154c1c68ee705b2181403681f11d2a0bcc13287890ea21d54928877b10321e6415b86990c520cdc3028341056a411411d82b907120e1c17e82ff0b2a165c13e810102f6392a15bc03704ca073473c860505b20e5c15b946d28810ade0058ee3056e0cdea308e6e856f152401b87890eae1ecc1088edb0eaa1e6438b87510ef6494413281cd1cf2181416c8da70aa60e340388341056a411411d92ef05720bf417f85950b2e09f476381010d424b8c2d842138a96172a108c47324dd07c67268e071d2a002c771839b27f239bc0e68e790c0a0b6401b854904b220141a087510eaa344c92888191d9e4bbc763859f291251fc97194b31db501b672681cd1cf20b640058ee307320e6c0f8806d1c0e4fe47378e9504b20d0413b8bbc80db3a54108846d1d9e042c0e68e7905b200dc0058ee307320e6c13287890ea21d5c928877b0e2e084c73794a30b420954763800f00da108409981730141084e2a98341056a081c11d4211839a39e416c80370a923a54132878924ee1d442108ec7294a1f7c73741f19c9a073473c85490786389c3be847901fa07c20e6c3991dce073416482ef27c6389a0e6d46b1d9e3b9c301846d0786000c01b854903960e640e681c1038e0e6c1cb821127c60b0415f8e270a4e03e400f8c79191e09543c18e6f1d0e096c19b4211a8d63b3c773860308da0f0c001803700163b8c36f86e9042252e417885210ce63a5413294412642194a108d46b1d9e3b9c23683c30006152471380ff03e339fc74a400b80163b9a091d44f05a249443a8928e80173a547268037001611b4767946b1cf2048c30285410b5a0ecc2a981ed0dca0e6436f839b0d4a099c94f86bd0ea21d4c3bd881316d23b1ca528e6f0b260d0415a880904223112091c2d51d29002e2a083b307320e6c0058e6f29463b1c2c8841f03e2381c018885b00e61eb43da87b10f6e1cb440c840f081a0adc713812305da3a52091c7db0b22154c0f68da7071a084c73c946b1d9e180c07f84592c4a12ac1f088090c5a048c31c95690d3e1564a5042138ef607b430280fd10121c1c10994b0856f1d647268399251e0b2416c933283e3512412b8e952db63932005c00b27f610b420f84291c0e3b1c76d803f00fe0664a5e400b801610b49fd400b9c4e164c2a083c30766369c2a9838d1c0e000c73c860501fa0b6c0059275083e10a40f88ecf056e20a473d8e94856f07b43bd87db10120adc15c8c2b288615742ad834526fa1fa49c6400b85b603f43028035076607b43d687b50f621dec404872d00162064a5882b90ab21fe4091862d0c5e055c1a281d12a4107c616d80fd0c0a164c2a083b30aa6107c2148ec71db601fc25a841508763af42ae81f106823a529fdce4d0732097493b82c905de0b647139333a7c639e2971c46d08e63b3c25a8edaa5ab18441634ea18de24b52591c4e125c52bae28c85ca8f13151c750477588ce152493740e58076516206fc0df035603923b8c6f50f461e9441c88212d2619723a4c39302721d22349c6f302b21374619434786c24d7c0ab93fa836b06d4590426d8d9e0d1a0dac771156a1a4c55181b5143a074c14b8abf01822b7495887770e4609b40704771961606d450e8693154602440e985b902322bfa136c093161506d63ba829b04da2c8c0da822f0d262a8c55f823115d63c345908b1f0dea177c3c48b250ee20e0c2db93e7109a15f4a8547899642177c1368b230dea06d411781e30dfe1a2c98e83af15ba0aac18482070c761af42be83030b5a542c3c4426d83c61c0cb7f829b159a09b4592829d156a07e43498aa306fa06d41178abf04622bac97d931d02ce0b0c56e8521040e0864868426d84da1dd2982c6f12bdd09b6590930504da53f2982c5b70de22b343498aa307021dc40da822f28624f9c5758f0d163d0a0638181e3257509b62ef884d1042532a0dacb2104da2c9414e8ab50dfe2b740f181b52dfe2b3418681f9260a4ccc36995b929fa081c1409331045156e62bf8afea60b1bfc0f196ff159a0a7415582ad15d61a2c982931d010a0a6c9fb86bca66709b459281b515ba1bfc0f196ff159a0c3499994fd85362afa999c5df040e5c7414041b5964609b459286f515ba18ec37f829b157e177c103857d063657d414081b52582516c40d867b0bea16b435e426d84da1dd614e8ab48ee31a4c3ba8aa284db2c842db869315460e0c3788add03c60a6c55f82070bbe0a043b892c10ed2206c13685f503f215f45668b230f271c0cb7f477589ca2c2a349c69316411d9e10c82170a3e53f2349c77516465a6c5668767164a2c2c34985b5052e2ad42e8837f03f243f23c8c70329751dd696f8775156a2c842be8767164a16dc56e83090dde17dc40f883901451dd614b8b0b0d272afc3b38b250d262ad414e8a1d1642030437885b519662b72349d2df0ece)))) (q (q (q (ReplayFast.packedGroup 6 0x5c4c04c9052a09321bc2ee851b004614a41dd8015077e13d427888810ba602cc44a888b0b6a2dc496d840304ca4122743c5b728612fde2638bf71d0d42061dd83bd122a254c4e181f92d7541ee1cd828d20c754bc0e75045ac9a3d5c35496229def058c1634ee783be0eba5fbc29717ee14a428d85cf0d852fde14b81df004600545fb80b325f13b8e2db964c97ef005401181df004e14b41638bf7016606825fbc51b0a52173463e83bb077e0f04771969b05f206340898bf69dc705cc3a38027002a04c47714bf7a9d22fda771c01d07760f040d192792c553a1e2638023002a3a1c14b80ae9dbf4d04b144edb86fa07e47fb4ecf86664b7a763cefb1dee3bca75ec6f50afa49aa74fc3bf07823a62743ce87052e3a5628d85290b9d3a1e1dd83bf022623840138015261a04b48a04e7f8806253a73cc0c30bba4f6a737cd1911c9259631d89649cb70f144d54dd789e231f2454c6470946375a263ce4d135221ec98684c7136626dc37883bb077e5c2c4d385b51f563f04a0a84210fb3209439180de898f0efc1e087d9135e1a2427784c68fb321ec4d98e4d1352030c72d936d0fb21c9407181d71151396e013801d0046005420197189c9b17ac1de83bf01ae111a725c3bb078236da703c3bb0782381c713d1cf08e2428a703c3bd0782381c1fc91ef08de42b2703d20d08de430a6dbd20523ae11b490c4d19803a0eec00a806313e632ec7d3846f1e4532ee23584671e3527ce1dd83c11e3e3f1423a8fa293b70eec1e08cbb078a34644f989db13b2134c22791ce93e70f141dd83bf07b655b44f94d1987760ef41e091c1237e11ac84e4cbb87760ef41e089cd138e272c22783db215532de1dd83bf078226ec4e084d3080647d48e3846d240131f60b293e08e970f143a54af589be134c4ff474b87763e9a3a3c8e5095b1d2c25688b503ae076444389ab053a2bd2256c4ad038a27b465d874b02ca27940b1898d072205543a388870892272457a89d7080631f40628299126531f665b84368e8f12b40aa8163131a0e440b289e509f21d2c0d181c513da32ec63e85ad0c4e32dc08b81b90e8e209439995f913564b7c184814d116932ee1de83bf0bae177422389d698fb0eec1df811313912bd628d852907760efc57a89c88e9703cc256888718fa26ac3a58cb79b4e22d23a5c15503b6058c4c68391038a189c0b289e509f202343a54c7d895a0714313808d02ca279427c8163131a0e440aa8c7d0e96075c0da4c7d9b4e06d2313c3bd077e03040618c7c895b32dc04688b51b4e12b44d592df061203cc9d28886895b27249f089e5196e189cb8589f10de622d40ec838f1b4e023427c83bf0782136465d888713da16d49dc920f23fe24cc25684030e96275c2f58d188c4f32dc361851b0a52189a6d3c13912dd34661de83bf0176111c4eb8403139133de06b922c997727c428d85292dfa242c4e485d306f216ec8d94cb783c20682644c54520f531f64eb922d1265311617590e4986b057c093819e9857473c9ba920e979f184c22f4b75a7465afa5b8d509221d0b4e16982eb056d0b4e169907305aa418a169c2d305da43a225fc6eb097e103a5a8c6b90d6e1baa57ac5cf022505ae0b595da94bb0d8ca184a3b94763fec0189100947700bc01b903487f70f141fd485b8b36167437547f9a18241b416c90808fbf54b45528121159d1e0e67b878316e20dec68c478386c259b23c0c1430c591df6b179577221214dc88340cf8736033c04381ce8e8b050c24e472d8dfe396a350d0bf08f2487a329d04b08da4152316c647093917f61a0912e818f033406384168b63029c9254241836a2bd2004c341001209022cbc51307a509d62d082752989165696b85f48ab755d451d45598b4e12e420c4459887615ba207c60f08c90f86041843f08290e3625c9674871315942c343379c6210ec3e4800d001e52641fa42ff896a119217ec2d905d60bbc83f42b7856e0b5c1749160856f426c1689082856b46d423c91a084fb076c1bb809126e5083e9ad80de83e304e46db94ee83db074c04993b8839b0d849af418b862a5902091c15706de062a080c4dd0e8900b618a8a5c80173a540808e27005a0e641cd8ee705da3934019854700161e043a887550eb220640918ee30d4a39ec644895b18fa30d4767946b1cf203f430283410399048e0808e271dce0bb4005827d0245002e0058c730dca1b7c35e854f26761b9436f86bd0d3239340808e271dce0bb4016800b18e60e640e081c71c0e066c0be8b5124923b3ca358e7928f20d0473741238202389c01683990382071c1cb944b1c0d040672686df038214240058c7302023b3c0858ee70a8e0e6401693e31cf2181416886e50dbe0e6c942944d1dc61af470386a5191200bc3c4812312b631f461a82af0ea21d640e6c20f1cdd04067738399005a4f8c73c82d1001631cc0e586e50dbe1ba41cd8397089a12749428ee30d7a1a941338c89192a32d465b8bcf06c2113c0f68b5f1976528c728402d9d2a3b9c0808e7928d63b3c164800b18e600b477186a503e2389c726860308e20732016c02d04fb002c9bd8c72805b3b9c0808e7928d63b3c0058c731c0e09f477192851c4e00b474f87290eaa1e24726427d9dce040473c946b1d9e002c639882f1c4e07c6a5c851907a907362a380330c5e50fc3c041019c9a) (ReplayFast.packedGroup 6 0xefc1e086e10dc6114a32cc6590cb618ec4b340cd877a0efc066489f8532227a76dc5df0bba227c72688b29d434a74089486b83a2075c435496792ce15ec4bb49d9916604ec4ec48fb87760efcb8988fa9d2b3aac4414e879d0e008c00a83bf053a232405897129d0f146c29483bb077e174cac98eab119139fe09c897e9cf318ec4bf4e5b8c76234a6f5c7010a11324e34586be97ef075437c95e08d270dec3494bcd80460054a5e42b98c1a0ae2066c0cd088d26de37994228c4f02ec31349b587b64e4a4d9c22f04f126be37c85fa90c7030c0608862935b10848d449ab86f64fa45e694069353075c9cd49a7a90654324cfc027003a008c00a88ae91870c2446149838de60e8a4b2c1d502b206224aec67d0de61aba4a9d169203a10848b2494f804e0054096494b84d243da4a4c0370a922522329c6532071252620e8deb265d24a608089328573040c1a082b9248a4bba48ac16306a516fe41d841f24a216fa461d2bb118524460f585430b22505c101486f87760efc43791dc92170bac17490c091f75c2c441d1f91106471421390389107107c44148d788424142464c8c9119f03d429848c9a61a14c2441c42d208514c629888831ea9222e7e782251e75220e28d85230b0d21ee7d28fbb083e3f42437d055084247ea433c5df0bba218e4978e4d138d1f661dd83bf0782471423691f28fa31b8436c86728b671bec33945af8df2220c43385dd03b246e2263c1d90656577a228c2a905460e74080443187760f041efd30123ba4304237920a82471b8435e408f933e131c09189b7012e26bc1ef89a7020224a422489b31352100c9dd87d10f9a114446b84db011e16b472d843088a3131c09189b7012e26bc4d3810112524f3c4c184512b01131e07983de88a75ba4223445189a626aa1efc101054d0f769dd84030fa21f3421941238246269c34c89b32e1616d427f89ab07ba235c1dd83bf078248240cc91f88247269c34c89b32e1616d4091808d07ba235c6eb89af09b2040449483bf23fe100c4d48449136621ec37887d928690f7634c970b134e040449483bf07820f741b789830d220f7c4d489b315a2112443d43df935e269c27281011252100c9e992c887bb269c4d9810112522b4443d83dd089226a21eec101125216d42ef86f109ca0eec1df83c109fa03149c189af0d22260c982884f108a21343eb943310424e4c4b285f3136a267c9ab83f9135a128c8ed41019c9a040426383dd053626a446b89b71366177437883df08a2260c4d384e50b6a4b64982445187ba0404263829b136e26cc1e083bf0d2226bc46b83df003a005401380231c9a26a49c1971887bf040426383dd053626dc46b8383053223ea1eec10105360f74080851b0a520a642e743dd898e235c72689a90202269c04b89af0806136c1ee89ab134e0eec1df899f078a13fc8e243dd877e048c0768fbc812f13bc74f408f90c60ec41dd83bd077e0f0409184ef135626bc1e28403237a472c8e1903507be0f742d785b308a2114c04b808f0e19131e080829902020a6c4378e4d135207744458163098e148c83d488b91f626dc4d986f10bba260c1b689a729964b6c40e89af105a31f42688e8690df040414d88fb1c9a26a44d98e95077e514c4d780f5134e16e42018fc0898f26cc47d851b0a520eec1e089b70b9a16dc07a964d2ca653a4336960d1355048e1dd83bf0226269a080ce4d098e2fdc43781010246222c464894b12a6233c412829712a6252c2ee88f5299613d44ae48cf81861f5c9b684f11cfe2522464c023077600541df84f52e160a5c05988c903f22dc44e889d5139216dc312912291935c2c1dd83bf0782247448a890b120a253cb89960c912f0bf415b488b8246008c00a88cf052e232405781f90a3614a41dd83bf11c2173c5b84123911621bc726889703ae244447188ef11d61bc496f8123066623b2488c86f1c9a0074291969b052e4c3410e891129d2146c29485cd03ae59344a789e10e82281a4a7c5b70b6a2412488d4e9003a148c10e851b0a52173450289152c9a16ec4e848979116225cb4d88bf118a14b400e851b0a52148c14b85cd11364c3410e94e91dc5242677b819a911713d444b886f03ae1bfc72684f511c623ac0f396ff11da1d0637a8123818617742be931e8203131c5fb888b052e21bc080812301262412091ce4d1212030c48e81d3122a177475089048203146c29485cd10de02440b98023002a02bc0e984d11c9a0efc1e0810113ba281406180e10e3a1cf4b59812302b2265434889fa820321bc04881d309a23934080891113c2266c061815706d61d02488c09103a61bc42db93811cf2262a080c3c1077e1a44437809103a639340808911070627844ff80c301c21c6c3e7936d08062752488c86f0122581c7fb828725be0ccc98694e92225040604881d31db625744a786f10b6e0e0c080488b898e2fdc0b9886f1c9a008c00a80b1052e13bc28d852907760efc2e7888b1212244448284030126324a445c4ef07760efc048888b13f627744e8840319273aac821488b812213bc0e984d1004e00740118015111616e44e489cd138e056406180e10e3a1cf464988ae911713fc829486f9c9a146c0118529002a0efc441888f052e21bc824886b015e420c27788810b9e432c445508390de223c28d8529112a17342db8881077e)) (q (ReplayFast.packedGroup 6 0x1afa1e3c0b711da0eec1e083c7086227244e389cb1c9a24bc4e894e913721bd42bd942f23a2481c23984ff24190f1e1e38431816e272491983b0878f02dc1e389b8880b407405b89c90762135c0b98027003a008c00a83c1115e04b408e90b4878f02dc1e383db13950f1e1de83c1094a47b21d8c0b700960efc1e089870d22273218bc3b1062e02dc02588ed07760ef41df83c1130e2754348861d139a2744a7484d50af6487427f95bc876302dc4dc4317816e2722081c38f072a24a205bc1030762277418b80b707820efc02589950d2227ec269801d002a259c4e143b182060f041df804b132a1a444fd80b708060ec43ec91fa8763270c27f8fb0862f10d405b810307820efc02589950d2227ec26988e28207407405b88ed07760efc081970b0226101418b83b10b72247413883bd078202dc20283c70096266cad8844f13ee14b401383bf0862058ca0083530dc21b6422982c3094227840de8403118653748c44431877e0eec5e68112880b1d2c26f885311dd0f268bf90268207040c34586fd0d7d040e74f804b1322040c36143c787760efc1e091f5239e107c9074103816e134c29680270a3614a42d685cf04ee095c1e382c702050f1e1dd83bf078247d48e784212099040e05b84d311da1bd402583bb077e25841c9863b0206459c8e391a7221a28ec1e38d12820713e4255840313163934081892487630eec1e089c4862f1874ae741eda3be40f421291c8816f02dc4f886fd00962634345901d0d7d02de05b804b131a1a640f683c1077e1a444f284d902e61abc4f68bf71d0e023a05bc8c909fe1d1a025c85110ce012c05b81ed8b6a27b205bc86710a2012c05b896f11da1bbc4728dd713ca136427c867f072207b49be87f30f3a21144078a5d020224cc2ef89ec83db23946eb89e509f219fc1c8840313ae393449989ed0207177c2c6404b90ce214426f88ed0c3a02dc0f68317009610c4725404b91da07b405b885110ce0c5c6eb833f004e14b416384df0c3a0074011852907620eec29183bd077e0f04202886f0202095410d84ff240248448f191f122de45448a1860d02060f1c1e4855d0b32012a202c4df0c3a18e431a86370c7625cc43084ff080921be26f86ef073a562442588392b4e565218bc4df0dde396c4698e87011e0c5cb7c9588886321bc0cc8430880b0ec41dd83bd077e48048f191f1080610141e383c5286e0f8a466c30925be023a433c9c910a223344768dd7139a25ac31d84f90dde19fc1c8899f063a565441a880b10ce2742466c8cd0776214447680b711ca187404783630782253c8d548cd804e005409680b7073a040446688e5003a0eec29183c111a6086c83b4895861252ea429c4d118fa2bd2428c0b703da23bc4f88dd713aa2bd40f680b711de375c4ff88ed072221444bf889513c2275473c8a0507221bd4429489589f239e4726893d140a23ac37a86d70e7223142248e7f063a5a6444a48eb8bbe2812428c3bf078219ec3418e5113fd1abe04688fa816f07b4357867f016e2752357c1ed0e961aba05bc1ed0e9623b405b88fa8e971d2c27284e113e11d2e4ea84e313911abe0f688ed0e9627544e486ef06de1874357884510a24b043c787a926e20404047892f2762241414e888113a2218c958896a8e9723b405b81ed11f502de0ab81730046005404680b701620a7404786f706c230ca0f6c097072223b44fe84f90d0607b4013801d004600544e889b90dea219c2bd896b115e18ec93995608cb31bd42bd926883db27f432c84db0e96238c2258e4d1192008c00a81730162136c47683bb077e3aac2d688eb12da221c49981ed13d925b600e801512cd23ae4e1892b10fa07b637a81ec91c723b41dd844929d226ec4ee89d70af60f14ae388c88e9727f432c84db086a100ca7483bb077a0efc46484ff238e47ac8fe83f9196e26f232cc9fd0cb2134426987468cb327f434184f9072223b43a586590202023c4718e5b119a23ac46d86f50af6177c92b48e389ea1feca749327053a13d49868f568ff7146c0118529077600541df85cf1d411d2e47284f50e8d196647686f7073a27f40ae8683003a005447184f519f61fec4208d19273212c409b95a712da1e8c3998fbb0892018c32c874b08e2535c4554fbb916607640a8496d91da1bdc7dd8cb712da56344ee4fbb91da1bdc00e80151f7533ee47686f7073a007400a87a92b4e33ec7ddc44900c60ea43a581d9115533ee1ce88ed2b4e1ea437b8cb71f6233ec4594d1989ea27f437e83bd07821fec57c8d1909423b8e37086be9a3334644df4e0783b2577a68cc8ed07760f041e291cf2c9e53a42bd91de91c727f40138015025a4074703840311c6112468c4e0787760efc1e091c723ea11bc8584a078dee0cbca9d496f92de23b2429c5dd10a527f64e689fb13ca23b41dd83c1119213fca7489c1078a15ec8e891df13df11a48f349dfa00e3fc24e9c44f2ae525be31d896e92e718ec4b949c5a41e4784236922491db27bc4e294e91f76281c4e989fd1bae23b4271901d004e0eec00a83bd2b7a04b470349d3938a27bc77189df203a274a7ddc09713fa3b8c4ef8fbb203b13fc4644fbb812e27f44e289ef13a7274c7d8c3bb077e134c20183c5238d3bde7d38fb107f23f52771c9c513de007400a844913a6134c4b3c0630a6213fc3a54453877a) (ReplayFast.packedGroup 6 0x28c86f815385e6247a051c30903ee09b448f82f90666045c49c889d124224dc37a857d02a6028a359c89d027224e417e89230036147429281f500260a7443880610d5e1cbc3c294ef28220d0479682210b0a3da2357c1d7029109b613682fd12460d9417582d511e20a740fb801b00260184797462783f20bf449181f70d5d09b6136891f05fa248c0fb8627053a23c40fc86af92420ab4870462784da247c0fb801b0026189c16c80611edd189e00d801300c23cca136c26d1196006c28e81f30a4a004cb4d85310b5f24e40f981f5053a24dcb8685af0a5909b60f981f504da24e4296855d053a24dcb8685af91e215f4b11914904b603ac817455d803614740f98525002614c603085852c4514b649c89372e1a15f487d42f782362272136c9310a52247c17e8923113a09b40e88b23125909b639d878f0e7e1e1c48f82fd1246055c0b980250026227409582f70612248409c82ad04da0c12294c1f706660bca17bc1f705ee248448f830f055a046c83e42fd83ee07d448a88cb05fa0d4c0dd83550db24aec44e89210a4624ec19989392a1e24c217ec1f703ea2454465891f263a0d4c49d81bb038a0e0417e8529056f07dc15b90fe8a530e5c009926085fb232c48f838103ee0094009889d0256046c17e9066804f05bc013452383ee07d498e451b89c624c2256c6b50d8e1aca21cc3db0f9e1f9c21c86d32a2d12a608e811f16ad114e2438eec886b0a1c15043c1959e16dc56943a380fe4e2a1add4b501da49ec027804d2511040623a846f2319037637386dd0cdd02de3228570812f1bcc84b83a2811f30ac826842723e9012e16c9440804f07dc0fa869506b5008e37c91b8803b3e3c1fc8f9a802b025c04780dd119214c405b804b004e00740118015020223f445489bf115626f409d81d92bbe1e8c399814d022e04741e088da8203012c4548101011e14c405b852d0a3614a429184351db622cc45b84532bbe06ac9d388a488a703740258101086a22cc29485231152146c29688b707b6157404b87a70fae4e4c44f44358a6202dc04781d92bbe1e8c39980dd1192012c45480970df25c540a881170276369c486811d11ce0f0627f93188203112404bc531011e1be405b80971c9a040443e89bb0186508a1ded4cf2bbd040604b8e4d011e14c405b81010afe16ba080c04b115214c404780b703b6577c3d194cf0e662764b4c88b2812f023c1ce82a6811f0404047804b1d9e005400e80650a36148c29885871192025c4a2857f09fe0ef2080c08f02024c9c14e851b0a46161c06e80970096007400a88f5066610d21dfc6f92e290eee0ec934f29ad03761dd80dd04ae13fc3fd89b8877b0efc79f43bb877a146c29185310b0e0eec00a801d00ce5aec06e84ff0afe0efe296802707760efc1e08fc71f7e3ea47ea8467095225244f28f750d220b1a228cbd1135d040e2a283cc81bb095c4678450812f025c00e801500cd025e464804b09fe22a404b8dd7002a009c164813101ba12b41dd811f13e632ec79140dd8a5a146c2948523116a22dc45d844f13e5025e00a804b004e0b2409884ff115214b428d85290a460f04357845301ba22d445b812129a222ec04b93dd1189037602588a9016e21ac08d87470206278c6d3888709f6053431387351e4603749f7474787760f04b1546af802a009c164813109fe1abc45589bd11b626e408f84e11e451abe22480150096009c164813111521d1c35788b48e8f112400a804b004e0b2409888a90a5a0efc1e089db0d220b1475a46af87760ef41df89d71392278c47283db023642b4854841d213918de2bf8f248a63270c298888f12ee02dc025801d002a019c45f86af027218dc04781d902a222a4224872f13ea27743f395188c6f146c29185870a62223c025829d06664202298c977002a007406c80650a46087405b85310e8e3d24103892b0c6e04023a3c015003a03640328523043a012c29680270c6e0404047892b0666081c16189451eba3cac16c8f468c6f005400e80d900ca02dc025802707760f040ed88a9115626fc4de8cd902a21904b15872f025a1f9c6eb89d3138114c600a801d01b201942988523043a012c1dd83bd0c6e19b47db874b0e8e3ecc7a782211e6d1d2e298804b0cda0eec7d48f4d04423cd23a3c3c107f23f1c23689ec8c6f005400e80d900ca148c05b851b07760ef431b4711ad760bac7db46af816e007428d83bb0a4600541de89c300ce18de2c386359efa3dfc1fc8f88880b19044e940b7816e232445a8405002a0074033851b0776148c1e08587117e15fc27f85999f523f1c2338fd48abb14b428d85290a46226a255c5df2e4a57e221ac0672c69101605b88aa878f1bec33843b1ac263ae218bc6e30d7d0336301846d288102de19588cc80c713e4202404b816e009c00e8023002a22bc03183bd07820f1c18b80b7009623b44c389c9076225ac345843509f20e4c31d8139063a23840e8811d02b205349f7872f0f0a0c14155931d06ae070c25086e7019a271c062892f0202090c37b95ad1209018e18b80b711da018c27a89c9076225ac440886b11c213e41c98139063a218c202c11d0e21018e00e801500c6101418b80b70096009c1dd8987139210d40968453197604747914453804e00540968e6e880b0c5c05b804b130e10d420288e0886b1a2c218c6fd09ea))) (q (q (ReplayFast.packedGroup 6 0x4ac43b9878700ce081c06c801b00260184450886b0682574a095c02703ee07d498e8177004a004c4a0812b05a505de96f830903a6019c06080d903ee07d4013931d072a006c0f980130a520184434895f132e229c31d820702720c1c6da878b0e4606e40bb80da90d3036400d801300c214a40e9806703ee07cc0ab886912f221c6103886b06823d1a434c0d90036004c030852910d225d4b86886f8afa1ad2434c0d90a5221a41a0801b00260184435c06703e607d41038f4490d3036400d801300c2019c0fb81f310d2081cb8688bd0afa44ba434c06701820e540fb8dbb03e101b6033827b00d9218e4d1829d10fd21863e4913490a323441b3893e909324fc8a485858a5216123c6c1f506d64044048809910fd1d1e0f9878c804f009c033827b0e8e0a823c6c0f52c451d1e013806704f6147429581f5054e172c079827886cb019c0fec27b054d03ae0189450804f019c0fb802503e607d400981fd053a218401380eb1236081c3788365122a0d54463867b0b2a1d1c4798381023604ac83a436590c207f414e80eb12361bc40338027040e07dc0f988f90cfe16541b288f3055a44aa2cac067040e177c1ca81f30a525c3448b88990afa18eca088e630f1903ae013851d0a5607f414e85cd00ce07cc0fa820710c6019c01381fd040e07d40f989df01d62122013c06710c2177c28e852b03fa0a742e681f703e607d44288027122a25c4468897d11ee13741c186f10b6e44e487e82210b292146430851d0a5607f414e85cd12fa23dc42885b710cf07d4b0380eb1f39218628e852b03fa0a742e680671406244c42f81f703e607d44308993122a23a41c18863a24e434412e913890c3019c0f981f504620db4893485f840e25d22cac59527cd214e0ef895690a325f41b6895e909307cc0fa8f2b04b23d123a3c52f0a3a14ac292889a83fb07f4424891b0a5a5b0480b8746909307f4449851d0a5607d450185cb04f2023403380c101be1c6c96092b112f907f60fe82328abb081c9589331045507f603381fd0a5221242ae88a112a226a449f455d83ee0094009855c909307dc0fa887306d20e0443b891510d107f600d801300c2019c0f9970d109207f444688910afa3d6410388749093019c0f988bd118215f47ac8207114507f6b86801b0026018496f81d70672587403381f703e607d40fe88490d6a21444ba82071e8e0d047a2485180ce15f49cd89788d6b07dc0fa86b49093019c0f98993132e257c2be95a286cb0d94479894106da25621b2c36506d20dfc47c436592360d944cc483b83e6588a298c01b0a3a07cc29280132d3614c2407c6f32d591fee43c887706c221a23f4c5dd2c811f66af8935522411e560ec832b00451d2e2bf8022877b076c1de474783ea0ec2359c1db2bbd1ac6b5e8fdc874b327c41e426d865a15f4011406780ce09b41d2462783e616be8898ef285fb1774b2d426d84da0bf22aec13105a514b600d801300c108ce00d81f3002608cc291c51d0a4a161a28dc1db270909b6295826d0042105c14c80f30a5614742e780130f923a521d2c0670a3a14ac0f9852503ea0e9414c85cf120603cc07a858729e90e9603382fd84da112a17bc32b284509b606b85eb2d09054e3f48af88147147429585ce80cf054c05188cb09ea09b400d851d03e61494009858700ce3d5a157d1b521f20b648ae426d82a6028c465892d1262134c49a86fd2275028e0a985231246028c49389370df207dc0ea826d06c20be4179811706120aba136c91f05ee054c29189230146249c48f837303aa24dc37c826d055f0e943d38743264a13440a9892d09b624d437e82358d121afa0a9c0a3124e24ec0a988cb06f60bf448f82350f4e1e7c3a1878f0a3624d4013892328420abc08b82db056d146e051892702b213744d5889c85fb24ec051892702a6232c1bd81d503ee0834aa587a70e860be408b82af1246009c49a84dd12c90abe05189270a364c92106c1f71b65054e0fb820d0612054c136c0a3124e0c8444e420d927607f4491867f0146249c1b189370df2083444e893103b221243d0882d0d62137c49642358146249ca03889c83fb07dc0fa8914814707f4478829d124209b405182fd124607dc8b082ad123e14a42ae423380c2588a106c5b5125907f644e892104da0bf4491885f06321acc0fe826d0666189c48f41fd84da14b4136801b03ea004c0fe8f610b5e01820fec1fb03fa217c17e892304da248411a82330e8e08843a582b1055e08323a5c1f70a3a14942c2915e8e8f09b400d81f3002616bc0308f4a8d6707dc0f981f521d6454c8a286b322651cee37885b70d591ace11a823305620abc0fe81fb041909b649082fd124609b448f836511e2006c009829d00c2028c0fb82ad1ef109b6136830905fa248c199889d12421cec465836b11e21acc08e89308e7709b44908333127218ec44e830901460bf449181f303ea1cec4788747126e5c3437a857d0cae20d43c294ef0682436c7b480eb2b851d1e151873b802a1cec49d81df02e61bfc136833312720b241ce852f00361474295852503ea004c12b829d0716018495b89372e1a5a3c3ca857d1f7e494441d8f688e7709b4199893905fa248c0fb801b03ea004c1b688f1053a018449b970d0afa1ad67b483411ee909b60fb815305fa248c1b3836911963b9c49d40a383ee) (ReplayFast.packedGroup 6 0x88471d470d93be449c804825b21a11b16ae88b768d6b2b9c54d836315391a46199963c8c5f181429f86a50b2618bc41492510ef60022299cf0d058d050e299814309350d5e0b786951e1a0d5c04481a50d211a3637885b52869195632386728c9316d4b20463f880204e421b46279e0a13fc78345fd8bbe008a2f3c05b29c516ae0b786952856118c1ab4089811216ac12845d588920aa22cac5dd0b724d7216dd0ff05b643822c2c0d5005115ae05680a7040114ce24c8649058501ee03d95b68a631bc42da93e68a5f075c296d3412bf914ae02193be82a7159c2b540e582a6101200ac01501c914a600a96d08a4b005453a451d802a1a32279c0152dcd05b600a816c86d7005497040a9802a02a21b2c015190d0d1600a967686870054b504303802a5aa2180c0150bcd0ade00a94e684730054a134237802a4bd2119c01526c108c600a86c48447005442a4211802a4b32106c015258502e600a80b8840300542ea4029802a00a20ffc0150a6507f62bd85f30da619520fbc4f12991012e302804a83eb589c79641f383b257a20f8c5531caa088c71b41e9838e1baa0dcc379130505de21096dc827f076cb62413d805e1e22095c545042102be32194c081470424b82406d802a09ec0339328804f13eca0e40258dde553a010c31d29f1006e0af95e28027009c051801300da02ac0fa82790b5a0084057806712c625d44b486f92ce206ac09e401380da009c05180250156008400d851d002604ac7fb89690f9243d2095c0a300da009c05581f504f216b401080af0036087c110806712c625d42ef87d8804302bc033827b05420084033813f046e04ac01380d9003601b40b981f70a3a07cc00980ab040e44ac8689009055a026c2a48860827f006c03381f303ea04fa095c0af00ce09eca3840af8042006c03381f303ea04ac0578231027f081c89340af825602bc013829d0042006c03381f703e607d4103912722560d1415688f30a52165437a89168257009c14e80210036019c28e81f30a4a07d447b8231224e435c11081f9109102be013829d0042006c03381f303ea244c118885f224d009e013806d06ca3b9c00d85311e260ce4034866d10750086057806703ee07d4013931d132604ac4c08985003601b428e80210a56004c27a8449082e26243e49453233612ac4c7412b83ee07d4013931d1326261400d851d0a560a7447c85cf0b72219a00dc01b014701b401380a300c313d4361401b80c2006c09580f5027a009c036802528a627e40f984f50a463d5c26989e8827b01b405580f5004e00940fa8279053a14740f98013027a13d42918f570c4e26743e48425085615fc8e4413d80ce177c2d6964106560c7c10688a08257006c03680610156009c0fa82790b5a03640fb931d00ce261443189cf06ba177cb20820d128d009600a802700da14bc28e852b0a4a48d4b4784f32df9006e030829d03ee07d4013931d003626044d8852301ea04ac4ce401b80ce076445e85df03b206ac0368061015607d413c85ad004a006c01080132bf220943eb88af00da02ac01381f309ea148c07a84490c4e3d5c212936d116104ce201967280c30184057c06703ee07d4013931d10ee03044c9895f25621ddc3918c7b114d0186013806d06ca1bfc0ef92b70036004c057852900c25c3409e813310de25e2099c0670bbe0e5410381331112219444884f90d06515a099c067040e177c06088590eee1c8c0998c7b118104f600d801300c2019c1ca888d13f222f44ba8a01018213e40ae81d703e20d0443540af815e04f44ba806703ee07cc09f413d815e019c0fb81f3027a21d409fc2ad040e433c1759130827b0d94057806d004e1bfc0ef92b7027a04fc0eb88a2827f006c0fa8013027e018416883411e5904fe03680270dfe077c95b813d00ce0304773830903ee006c00980611146038c797871f05d21ccc0a7413d802a019c060852f0a4a1474295968f004e01b47738309055a05dc1568067072a07dc0f481f303ea081c9588e5d224a433c89687730eee08e411b8343040207fc1db878703720c0c09f813d0c7e18f4386417780ce0304013806d1dce0c240d48207256257b418041338ede019a057c06710e603044a8802700da0d94773830910d224fa036c52300da1d1c03681f30a5a588a036c0af03ee07d4013931d00da235447480f511b204ae2bf86b4815f01b40fb81f5004e4c7446a806703e614b443888d080db07dc0fa8027263a019c0f9806d015e21dc446812b026614b441d836710e614a443a8891040e15f42fe91288267019c05781fc825702bc036817710e604ac0fb802500262214099812120fe419c16c82b682ef019c057827b054e14742928584825702bc03681f703ea009c98e88770a3a14943fd83670b0a21ca057c0af03ea148c14e802703ee4c743a3961d02ed02be0578233025611244834233804e57fc0fb81f5263a019c0f98ff304660dac4ef820712bd0dae28e852b03ea173cb03423380ce147429581f504620dac2e7914a8257240c0fb81f5004e4c7447c80670a3a14ac2e7878d121e136cac040af80da07dc0fa8027263a019c010801310da21dc057812a80db01b406c82328f1b1bf4104412b84621e32036c12b00d905de0bb898106e625020bbc36106ce250a095c06701824b7c184817702560d9c4a8885110d3)) (q (ReplayFast.packedGroup 6 0x5a4253ac51f0a2e161a4d7c9af17a60c645564a5d805e00cc7f14a4fa20e458c02591e6947715a42b88210945f058c4d84a058dc21b643374a038aee5bd4a5143018dce1b8c30c83008c9b1934375446788ce482a500c9c3199a0c6412049ff86f633c24fec6fb125927ee5b78ba106c62dea4fcc3c71b7127de2bf8581174927d66ae857d1ab527ce8f3847723bd27c628a96d693db149c57549e99a1a15f468548d7a3ee235c8ec49e593ca27a488284251ff127a620e84211ffd27967fd9101085644324f1c1bd033518be16a862e831707640c5436b80260daa4eac1d113a92786ad4951a90c7150c431453189b214c24efc6f92689277637f8c9292fb18544be49db896a145c20c801f0a3211924c5c2051315276619596a2934f074c4d3406383a2018a4ebc0f51ea9062e2ef818a93ab04ec94c45bf8dea4d0a1dbc5410b7d07be1db81ee8b37166cb3749d39a6a34dc30e8d2c93a30ba4175908e939f475c8ee847721410c6eb328ccd063635124e2d2a11389273617582d521cd272e1958ac8923b11ac48e91d493930cb41958b1a938f183c24e49c595e20c4c56d49c386560c4c56e49c19efa10b47c549bf85760d4a43cc42510f126f6377861f0cad26ee1b08d02916b109c45a49b993723c0420f8f0a937310b42108fc09363021412a48af99a222bc71341cb83961282325c64b0dd5021e04384149253059449440a9828a02a24d7c32b06262aaa4d5c1d50751268e1b78be280eb0d8403a499f83a24e3a4cec127025200a2494c1c703d2058c494499b8276054421c872e93333ccc9ce8f8e932f3ccc10f8f4a932b3dec7cd8993844a3cca4c8c47908e246724c7c5531b7a087c6d745bd8b7a080a4c6c2050432262e2a9930892230edc4884989802606840d1803b06c905b60b684c8930f096c7b04985a2ee43b4132902493070d94901498186be0ddc5b6497fac2e588a4bec34f02220b1a4bcd01f21d6096c8a244cf8d2a133a4bbc8f7039d25d600f8e7492e7031491c490992120be24b8caff1a42335c09c81f292df4964096496d840e4cda4b5c32f283525a603f85588ba7149c2e9495192a231324b3c399039d25667a089591ed5258e131914892c3258479682611e65258612e82671ec1257eb03900304be099486e48b39ffa22cc815495984b23e724abd60f229d25461038cd4929f16a437548b1a35e22c488c49499df23cc41348f8a919b179c46681ce928f065cb619686928b086cb1a4943843241c410b4941ac465934133826b1de524fe35a8aa686db095c5f38cf306da34da49ec05f06c924ee30882f89273185417949378c8e051a49ac13928ee5042499c4771f4d124e24986ea9263021412945cd8a961732497c54b0b9d197637a865c8a9315142a490c9224501ee01f807a893f158c24f492d868619ba2e6c85b0b9902a605280a892571a54a98492990b61a5a47bc01711ed249e307930290eb054c43a47dfaa5a1f7c5904925a45e085a491c1dd0339248677f8efc923f4c2410e4143834a050a48ec475112122be448847919a1192e9de864b03fd1fe63fc88af285a446a48dca51141e0c5452745d38a32174a326c51f0c99245e2378479209d244e3078ed8921f3f8c7f7846d1fc924362dd940a920f241c23a8477230d241e8c1847923292416239908a920711e423b91d691fb054c1fa48fb9e4a3c6c1fc8f1c91f3094c29382c68b4f169c37546a18d42476a326c5270c9923de00f81468923124437548f58c2248ea479c6650cd61baa24bc05b092d236e42d85cd0ad2236a478c43b258923be7ed8fab07f23ed2476cf631eca0fe47b448eb868619c2474c099012a28ba473c01d1f21239646c86e1078d238e34588d891c315b410e48db919e173246cc6fb0d7923568cc919308ee42320cbc6e10db219c20c8c1970322073a469c0412a0d23468be82ef2109233e1a18210919b123c1f948cb85ce43fa464c0790165231e03f80b281df03bc07381ce918b23144638a0f02422822463c11d023e28aa462ca1d14ae046c51948c3821a051a437c26910dd230617791b0917f184416144c3898607a21a8c35104a522f6b2f83a8899b147426648bb86a2095245bc68902e122d6039886e9167099c458c26520a522be3fc82ef05ae45b2455c1670051125e24b8cac9153152ca3348a7a9c256d244bcf0d06510b6e44b82db20cd229621c945c9147075c19588a1a72a1aca44fd3e726ca4c4a44ec6fd09de142234ec6ef0d9e1a7432b489b80da0a5244cc01f0261224e0c681ce9123224444990b908e6427a449c46708d2429a448d5fb218d223e2be83310cb5223606185dd279522260ef9334910f22046018bfb0b6a301a442c2ef2c612206a998d5b0b7635e2265c417082a169c265487f8dde561a43ec1d506c25bb499248799f7a3e842158f008ce70d0c3394877831a498243ac5e707e921ce38084a32da921c6132809a90df4a3c017946290db148428c858690d70a1c13c486981b20aa2433c60328bd219600f8252861728441858a1490c709742e14861864a0c7c577485f850e09c415146c58d8a2e3229dc53b006a0f3a42ac00d2da5019601c8ea700c9214629385190b9d21260068ea6907709c4a8347fb88ca1a1435f47d987a60f4400692928f1317ac1cd971e8ee70894aac41f19d1607c23a3c5531d3a) (q (ReplayFast.packedGroup 6 0x3dac1534d3da47e085c14c8eb888cf119c2398d3c88cf119c8ee5023852a0a9a7f1cfe32bbd40868d88473233d40764f69306a02f44ec3fd46139e1a0ca41aa83530c26554a15ac2b5212940462be85f6a01b477c82b842123f9402e2be92b2a01305942645007a95225f2451c1391145400e34596b69fff086449282172cae15b44be85211252003400c961a912f0bc444b88909f7b3d5c7de8f4308e63cd2261d48d04322494b2b856d0386071426184a09ffb04bc44849cd86523c3495a42af939a0aba4bec219124a25f44c5468f922a0d541a9812f0d1e554c4484ffb825e4be49f14ff985a20bac7bc4f2f9e860b547974ff79ed6112a7f9c09301bd3fc6103900c9fdf32ac5ab836f19013f8e9aa85f69f7f568449d4fbda73a44f489f91a3201604f435381830eaa3eee3cc838a9f6b069416949cd939a4474168916e988b3ed47dd82d518893eee8b682d122353ed68d8915b05b243da7d9c6e10dce1ba4325496792ce0b0a7d8c29d00d13dae73f923f19ed34f623491cc912f225ca344b9f973e2e745b28b490ede28ca642c32905f12d6e2be91d093932d6c65f836f19090b3e4e48d3d06620b3a464c19311913d1e10c898b0d1622de10285530432085c492898b002e006445b4e4ba5d63eac2178efc86a302141a848658b520d3443292d485eb3d1c17a49178baa0fc2487c90f122e575c82049819302580c5bc4d819b02005c00c8e4a9ecb51a434a83289e9f0424a6d455b8ab640fa185c30b12353d2e47789211e9310bc77f4e1b87e20fcc28f8e1a95175734251885691d328cc54584dd151d156e474855a9e8f118c84444bf891212fa7a2c8ef11da0974b5d4e378c8a38da79bc43f039d3cb654b83151661330eaad91990d4e464a56acad506560c64661495992c22562795c5a3255d03560a280d49e3b121cae64dc39b86377c3528dda9e0351cc40a493992722bb2604c59318113bfe2168fa6920f3c8423c8fd281ab0354af24905920e421c482908e929f51244a794c49383270477c49c7938e3bfc215842d23253bfe8148429204d3b6ea008f0d2ce90db61b695049a0b00dc7984745858e51a43a240b180f202c24e3d185230610bc810449f972234b41b08d0483ff127c0ff84f3138d30262a1929b04052bee7c682ef1e2d2bce307845e859f272457942cd859a0b941678f2e859b3de41668f4295db0bcca5b82fa930b049c118493f801a0fda35ac6b5127e2bec1b08aec897312e44c28bcd0ce9261696f89850e2a3e1225cc4b9111505c648f801902e12f462bf8c22897351bc2c58701130a4b7c53a82a92c221124ae580f309722f444418adc97a3462c5e844b98e0238742e28417082618c400b84b9123d2f465fd8bf1181a2ac46048bd113bd3a763528c1c8e8330343a08c08930b261433a8bcd1d39334e0798e9e96372c6c6694eb999ee112a753cea7013202545194ea7972202445404ea18b521a5a74fc1990169261696f885713093a7674e88b0930b261474ec0f32cf13a2e08682c29d0f130c0e74e7f8bd639e271bc64707ed222e4458f8492af38dc4ab826704ba451a71bce37223139e606b82949cdf595477c4767850e1d9a0b8c01702e248ba731cb230ba1234e07988d2960b2c0c2be8b049cbb2c442db8b149cb754d4699485f81e6217a72ac25f21a9394608682c69c9b492c1294e4b82e2179a091c5b30df6048a318c2a90c620a823a0c1d70e8118c607482948c5703cc4af450d8c6214343154e3ba73e1aba45cc8b90dd531d603e8ac5851656ea186c30d18ea2b1c1898ac498eb0cac18c8c749c6f436413090f69c4f1e944108dd6864f5c6c58283271591126e91f8499093615b4a974dd78b6e17da6dec37f0b6e1cec96b85f69b7715fc7c44d51ae362ae41938aa88ac7158c2c34cf99e623dec1338f8a91a3234487542c5821a0b125bfd2d5058e1464af54b738f062dcc2be8b7f19f20dbc6a84a5da59e29726dacd270afa34924fdcd0f1a6e0d845cb474d9b6a27ec3a68d469b0336041fb494b8b6a58a2299d5630a66519a459cd211ada0dec5c248b19162252c4594b738f0615f45b94db5a8f627ea6d9c85b0425252e135894a92bf3fcc4af4da78242047c55042db85b60bac168916485b7442c16a90e285a70b4c16d4b7f96e62dfa52eca5d04053606973815293c7070c4f145338a3214ca6a6c6e90dbe19ba086c10d2ab9247657a85d0915f49640984891915e224423b891c9a33360462c8d7d2afe3382643c6e90dbe19c21e4d17f0792321c20e90229a2730142be8c0299f7168c20942ffa9e6149c17f44c3898655124b3c111021a259c1604cd181f616042be8c9c93eb58544fa4cbb8b46106256bd2c725a25052186c325063e0c3456b4be785ca49da4f9d0a517ce27ca2d3caff1936046c5c245a38b46169a65bc11b029d272e0ee933490c321844e58c8a8423004c1084cad8e661aba649c31f064a0902411c5151045321e8bf902098fb17244754a5d806e2972619ca7504252fde2c0857f1a992f9e85294df08ea488a5f1c6d127592f4e37d88ea979b29d4497418b9ad22bfc6278cd7031634825b7c43b293253fa3f1c7010fc52c8e37d86be96370cac1898ae495f35bd42bb4af58ad22d42575d30307bd166e2cd892e95cf0d2ca4882c695bb599c5584aa786562ada54dc6a90306) (ReplayFast.packedGroup 6 0x16124bacc8d16f20d9c67943178dba0c5a496c10d25a922ce36d8ee28d1f572c2254533a47e3d5a1f5c45f260625d4ab5402b8a6626b499f83eb005622cc34780130b92171c35c892d068656940058b50939b30bc5648c9d14a626a463b49c9a98e3cda4d6c297066925f6888846d223525c64d690329253588c474cff91e5d22ce29983388ac7152c2b148a389460cf244cc2e905d6429a44bc00f113114ce015933f0a660e5c1d583ad052e0ccc2c583eb1eaa0864b2b8fff0ada2d422c3cf150b0e39d243cc56116a1161e654924a89274c3c25b849308cd14ce01583eb0a660a9c1cd801304e6112c06b8e7f0a060cec2c38f6b1046167ca6390628a6700ac19d83eb00264cfc14c85330d1f30cc41185e984323d522c3c5c90b8e1adc37d89fd068617a42c345338b92171c35b86fb0ad224b400592ca8117022c10044538a8e51d410143eb89fe00aa05cc0130b9202e435f4359a1e6455c16c91a4869f1854a004215839e0d3c16241c1890e2bca0c5c689179d017e3b88e06805700ac02f94250095017eaa082770056068c0f081a1020e0584654933f04ae017c14b82150c9e5a6c2518ffb02623fac00682172ac627340e0962303163fe46aa8d851e8615fcab741c199360704651421580be0a5c1d6829d04ee00ac0f0933f042a0ce40d181a1038e004c0948fff06ca088e25280d50895085602f83ad053a09dc01581a303c2068408392371952004c2e486bf0ff61b8405c83eb03ff1284252418b855e27947fc88792031017e19d833509461c040c5802b04ee07840d081c725f248c491b8ca903464cfc009827302520d940ff853300be5a1c97383f083ff09dc01586650e02062c0f081a1038e3ffc14789ed1251062e015827703c206840d1933f04e616b42e485c7246a062c178868e8317004c37e86bf0172095c19d83350946193c37e86bf1952068c0f081a1020e1fec0b98013059204a41b28215054e036422481b50316026c91f8d19038327947ab8df9038215fc1108d8510f23bd20e0ca4f2bba49da04dc9212d763edc47680710a8e026a0dad0351fb100ae139802b299206d40e086fd0d7e088c28495cb0dc607fa0e0d7110e02198c28481c11b6506d601594c9066a00ac0da804b299209cc3808a050cde353406e85092b962c8c32281bb037e0a9c1ac8453052906d617c802b299209cc42a81b50e0228146a680dd0a12572c48f81ff837e408a0dac02b0097532419d402baa8200ac0ff933f04e609dc02583ab053a0eb414b8897114622cc786812f072e06d44be8f57228223a45ce8b6513522d22459c397057e5adc160810d088a5682451c9dd0d7e1a1416048979d9e0bc48a08b9e8097012c19a468f8dfa1afc342868b0581172e25183f28a67112422ece7f054d114ea4e8b7e8097114c13b933f00560bc40ff82730b5a11743a68f0d0576012c153882308963dac73f85330ae3005c10e404b853211248a0804b1691117699f845d0ae2239c91f96228ae3335c6b48d2115fe228c53d445d8532208c10c962288a700ac2e486fd0d7e004c19d85070dca1b84251932b0032043422980e927d9012e5bd8b9d17222e642558b9a805707fc99f827700560a7414b954100963b3c17c8b9f10aa085cb118f57030616ba015c1ff267e09dc015804b825e0b4c8a08b588057550417c885524960b2422e81ff267e09cc13b82570ae23c34309835506a6497437181c5020e04b4015833b0946012c34788971f31012e32788b30096208c2e5841907ee14d422389212d7623b4225818300e2036404d404b9eae48fcb5d8fb72882012c301916a912f35b45c284dd1acd15c617c885508ba07fc99f83090e9a0cec25185710d1f40fc47345718e9a25c2233c60f260d11760ff933f04e6172437e86bf263a1a2422e812f05a6323c5ac8ca3190632bc1b084db1f31117637e86bf0d12004c37286e105f2492c42a8cbb0676373c251845305323fda229c2a7042e11241f98a3a83ff09cc23381ff2992550414b83ad053a0eac99f827304ee095c2b88897025e1a3c44882d313e6272415a845d11ce114cb1149c9939215fc63f4897a9920e741cb82c91d9e3ffc44b89cda06a3d5a45bd21313dd225e25284871eae225c7db892111ce1a9c0c18ba7169a28d45d4876f16cd225e8208fbc8ae307fca649541052e0eb414e83ab002617244ee86bf0dc21b8c34280b90d1215c4097889105a627cc22f84a319a115c676788b70ae20fae25283eb089507fe13981ff08cf225c4e68ffc83ff07fc19a445d9942138c5aa41ff85f234f400982732072117423390210c2607fc5b9858b243a11cc8ec445d802636dc8d68613209207fe3808509037a070480e864703fe19bc436930e83ff191c22e866f10b60adc2a581fea0932dcc2c5921693df27bc8e84ba389be13842698ba2a07340e417c8d3d267e0cec25189ed260e40d24ddc9bb1a51410626f84e1171940fe41183f6a0730be442a8d3d267e373c411821d1ead409691191df08da483269ec6fd0d7e1a2469e832911220bc40974d3d866a1bf435f86890b92004c05c86850b8e09cc17c930f204a119c69e924b083134f642a86e30dc234f281ad63f1f4611a47d650258dfa1afc342868905f24c3c2e4801301721b8c37082731b6e492c42a95631a7b0cec6e784a31a7a15c41f984491d73)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1612326c963236d16564438f9c8923098c77d410d83ca0cec38280e9021a15a4396834d925a0be2086c33b2cb204321a5c4ff1d56121c45b410d81d203cc382829b0892079417c8fbf021a401c163864d092216544af8f7706960d3443a464d910e5932248c29b0e0a0be42248fbf01d2079408682c7200e03cc248859593a245048228b42892303a4079844903ca257c45a834d0c9a124445842db8afe3692157c8e70b2a26e448082af05b611cc743502197ae2cdc6068ab1181e407609c81d10dea55c280dc5df2d0140662d48250983730642bd8c1a916f2fec6058c0f116e30325cdc4d91b3a2e6a801c6fb2a7e400c46c50138af62f2a617cc2f21e516562ca8bbe90ff21fc3679594a01b016c0a34fefae1e54da72ec5b91a9d24066018bfd12022fba317d21b0c5e414264cc9e32a22278ca0145959916325c5648c9d193207642ca4bbb97762efa6cad40d1b2a16dc6c8490d921a397266ccb3f09c23062248c4912b8a0f42326c8f7158a193412844918a0a12425fcd59717e92c0644884ff07bd2b662458ed89347268c5fc490992123fba0a0ccd91602050456c45238b1629d4291854b2c4230cc1a18b5099ff32c465a85b5194526e65ff8d2119fe0d7c4dc4fffa61e568420745859f7e16124bec97d22053ff636786569ff71a2c7fcc6fd0d7918be31791169aeb25049fb961685fb2cd46018bef05fa2ff25b8c15307ed26e66b48d211f7a3fe2317c62f23ed1dce3b98b7086b326e41ac48bb9aea15f46b941eda01a57740f641e9844a3ea2042c08503d216a445d49f793ee2e2c2be8b88974f591c5d34ff9920235822a4c54923d13fdeae295a49fd3460c080908a9fb309ac79942e185c23e1a7decd5517fe16e46b448b78af622da47cc4171d550d2e042810d069623e27dac10d06964b527d9cd4d09413a2e0868e8a8dbf1b7c9e64e8b9d16568445f4d13aa4a111a5e8cd130b022f427d0d6bb11da096c49044bb8c6a5aec1728fb6810f12ec0434bc79dda0a5473f95cc97872f0c81e905d0852415a5e1cbc323ca10ac9104bc3885e10b48ef4bbb97862f1c5dd957f17553ddeb5d892104ca239a7a9cf771e820b647ef4f3da596162a6dad56f1fb91dc62bd877097ef2fdc6da494192be1d9c4a04f398a9e3a1245ac1cf021a22d234dc5ef0d353cdeb2681f504c2588a76dcf570b5e10bcb264d19883e3ce21accfab1f42109c77e42a5872e0a9216dc2db06b12f267da8890978307640ed8a1c97530de49d648bf975222fa5decbc317822eac5e495811779232605a803f1191132e26584c8953b535454e49b188d646024bbc6ef0d5522ae1a98df111550ae615c902a919709544d8808112ed22de45b902485c33f541128f3c85bb346446582e105ba447273ccedb1cf2437c1cc86108573406c809904b0572410a797c31107913c56021963898fb171c35c8c7c914f229c4244877838e21da76dd3ff05bd14a6a42852896bf004c5af4ae78b8a3b6a45ac08515cd18be13488b485230984317405580aa0a42788c7012d853bd637996aa990f09dc61649cb8156272a149c5a5052522962ee88a483fb1bd40fe49d983aa27624a3cc87128d21de0dd88768a4b004c29244cf82de133a644d18d231246548c18c89204d3b8e2ec85db10113a1e7439032899b133428c93069d0f453412d90fe9cf30b7c9ea90de8117070c0e4808a9ceb3fa482d847120993956b1d8f329b9f0df41c08c1c9b6f2f145ac838319690d961b281a0869f04241a74db3a2aa461a1a7d3d5069e0afa4c0c9812c0925e64bc82651ca915c62bb85709b1f024c51f4d6b9bc602d49e482c69a7b219437542a587360a9268dc5a1275e56147458d1a85870b0c160811125f508d637e84ef046928ae0488bc093cb02545154293852656124b8c03f1bc604c24a9c97112a6279249ed231246e24f40d045719e2a558c2f585711cf1274627f8f54846308142a9823091a334f47c348cba1f20b948da42df91a20b8c16f88cb20cd0b7e17082df20e5234646889d121e20bb48324d4d8db63eca69ecf7d08563be268cd0ef22f10b8e17182dd05ca426a687cf8d1efa11b47c1490b8dea17ca460c8c11216562c836451384423d4a01ec03d0a263ee266bd37500552a965948aa506f62bda657c011008625ea656c6f907520bdc3d181b31959230684988c121ed320e942802a93e748fc67b89f298ff135c6c744cd9fd6059426642918522085a5b9c47716e531de24584891d0d30be84882ef23492f3e31d81392a552ea61cc82be92a70bac1688952974f35a42be8d6a8a53004c6d585288e231c444734b9f9fa611b47e14b87825208040ca4b5f860606fa4f7c4df09c22d7a484c90913dd260e094898289a7134c5c08d5509ae3562269c4d31ace136c5c244d389a613845c344938c1e124a5ccc1e103424be44d84b97806a3c3a5bfc0a7015a00a24c2c2050aa62612266d3071fd614842664b7388e642425b3d09b08ea46920dfc1c5037e066a527c6f12d1127fe5278b4c937731fc4dd95ab171926ee1c083671a051b1636289bb16ce27fa1d2c6f50afa0e9432b4b67867e0dbc3624b4d85d63f72527c2eb147708847ae4a3584423c424f9d48d042e595c02a844693df2e5c1b48b6c92e3566c80c8359084225c416c915892130e041b38d0e8b0b006c48440d181a2) (ReplayFast.packedGroup 6 0x2a4a0181cf00f6058407a936b06be1c547d08cdc86bf18dc31a83c917f633f41af8d1c8153004c05447d980263c4c28384f5278a1b7c25080a9815248da3eacf130a0e13d461a80130472123ca0186c30e97214457643ed89ea0c5c78980130252141c61a844b01a2111c24783ed06ca1d1615288c88bd313d41a686c28a6b1bf427a901684770eac4b341718a6a08ec2a781710bd20d343a285190b5a174422586ff03ce035c44e89670f1204bc16983df194632c452b8b591936074c04981188cf3363c60545e982e2235a29ac171055108ee151817181ea12e42e885e90a961d2ca6086470df6281433c80f701e603d43a2854f0a6a14542d68449113a0fc44eb82a104f6387418482c9086a23840b88855067e240411d474b867619e62a58515053619e22f4c0f50e96152c19a829b0a2a17a23a5c0f509711d1678985d08cf308644eb404582520112324c5190a2a527a1dcc3b910cd18de8b9917522f23a3c8b845e382b24d2a297d46f10e50d2e25b95448187030c54b431986560ea20cac13b2d31030e0618a29166a2cfc0ca8b3d16620c643ea834a8187030c33c431986322cc220ac0c10bbe14ba061c0c3166607640ca8b3d167e0cac70387a30e66083609d81508187083459f80c31682065475e8b3c81870e6c0618b3901ae0a6c96f8b3f03ce0ccc5978415166a01a42bf8fcf0e8a29d4497900329a510563368b3500d204bca89863681872cfc061820d853628a2061c195167a075c06180e30e361f3c9ab8b34832b2cd459f820d1452112459c81950afe0a6c59680c516620c642ae4195841a28a459f8b3303b22ccc2248b390bba3cb40ca420d90d210545a09493166e036459f84a30c8e1c04106839703ce1bac32480d700d2235c2bf8333165e1d1434586850bc51d165978b37167e2d0c2e885b51fb621b44b38f528c93083420a8b410e02191c1cb86eb0946079c59f81d7165a03040718723104a1a345a187930d161a1459785e3825e1d143fc4415882a2cd2261c5dd0c91105620a84c3167e28a432c8b3089872cfc2bd85df165a017c14d8b3280bf0cbc02f4415967e57f440f8839167e1bd42bd841488a35a7ca11420d967e08345a085d7166a57f440f88390af61bd454b8415aac22cc2106c415041a0d2e2248b38841b2a5c1a584a3167a08342b98b3f166a175c09d934d2a3e1efc364881f0bf5105654b834b09462cf409d8b351452075c20a8b390873030c96384390e3510562f582a2869708341a5844b0bc602d4a37843d166e24bc441434b966a2cec10680f528de2e0c59b420d952e2cfc59a86dd0dce19c41069513025e4cfc31b420d86122cfc59a85d706662ccc2bf8450832b1d2c59940d58696078c1cb8bab115d032607a834b0fea0a6c0f18397019202940b081a1124a105427f858b13ad03261a580130fea08e414e83ad0536078c1cb820d040206540e7818d02ca297426180c901aa162c7ff8bd717a21f6496281ed116d1fd60f183970fe92eae918812e94bb0d2c0f18397066604c43fac0e924b1158e1a581e3072e22ba20ac33302610fd6789812e869700ec01f800f001a10541a5829b291a0a741fa901912fe158c4af43f58536523414e83ad072e23f42208f3d17ad0d2e52e87f5007e105414e8043001e0034aa0844907ea145428f85cb0b9e105c1a54a5d882a003422483f28feb0a6c20a948d001a275c2248eb0882b00fc14d8011001a297420a8bab0666085c0a387f513ae21b40978ca908c92eae20a803b053600342c58baa882b29745f084492a8210525f0d54100220034439814694bb112414e803f0536003c52e858b2a8229d443683332d16094491d8be1188a2eea5f0c29d179a257a5ebc5af2c4625fc13593f72c99297652e803b053600345d5c2171ea9297652e829d075a00ec01f829b001e003420a8333042e588c6ba829d03c60e5c0748bbb1d1624a252ec4a3082b0a7401d803f0536010c007800d022e0c2410b83392c4604a46ba8bd114ba13fc810841503d9297614e8bd1067204a4006803b007e0a6c10b8117061208d42e8902109fe3b6a4a7ce3f1755115601884552691248624d93b3093113ceb8685890a964c84279939091db4afc9db48d780d212e2467c54b119e4c8224bc4f1283d0d361a68cd705490d3624b8bcd0699125e1a6946f00550d36034834c85fb02d42e888510dfa13d4283831711664f7c4a78d6b05f108ee17e892111da5aec52e823a869b335c151834d0bd6112a1a6c49709fe235c66b82a90546141428385d10896277406b834c892f335c46b85d113e2112c37e82a903ce532415182350d6e17ac06b85710dd6111c7b58497039e3ed417c48d791ae09dc46b803f11923a7c46381c9016a112c2e889f11e260c5c68949019f2e3c141328f3a91af24046418be11d9e532415185d110a227c427a9285046a4c3c2b88bd711ad306e2ad85ae97c3320c1544bd79f2e3c14753826512f9235e46b855b0ca62ffa46bc8d717062f5c5588c0f147a19646064b83878a3e9246bcc0b1836235a4b1cf6b054524066418963120208d4151844b1ed627c42b849879d8e3954132898693a319645f049638a0a13fc2838c830b42502448086bf0d163932480cc830ba1061e0e98093030d21d672d85bb1cb916165c180c51689043608680f303ba0cec14d83ad0892)) (q (ReplayFast.packedGroup 6 0x111a218c4311b664652218c431231a11b48c14431a2aa11a48c043ef83321b0a159ccc322fa45e4351917a82b71a04159815a87db00c49d543dd8a9636e41ee8582858b005c1628eb109310a4e0f2834b2b950206040829320324b2a1a9c163069e0d4a1eec6670cc217321ebc28b0bd90f267c682d91ed90e46091829b06750d96308896686bf00bc12d8dc8868707440ea8aac862f137c98242fd801a004449b42c591ee4faa091c6e10db62632072c6650949018e17a80e506c2018c57840e595d2018e031898119ae0bd4031833b01ca0d8416289fb046a34240ac933f06122364361867b09a2127c08e814f02961cbc68387f3094621cc2588fd328de11b47d2406f89fe1b0a031c1231a1a01bcb3180630dee5194b8a406380c6342a091c49f058a27ec4c08013046a048c2e485c7068616cc25182f501ca0d84684849f1a0e113c18b8c4107360b144fd89810b8e004c37d85c911d6135cb10852306562bcc8c6412385ea03941b082c513f608d468488d9024619ec251814b1a0d0bd64c082fd14622a841af8b9505ea2a845bc81d91a161be41848b6302724f0217ac29905e90d7e5508b79065e076468586f907521e8c41c835f0da619742bd8b8086bf2de46858aa1065e07645c0857b00450bf66858b790df20bf21aec1d90df215fcb2f831885eb2d1c16289fb00de2de418b812311ca51bc68586f906565c5408b84a305ea127a18bc1d9058a27ec4c080130b5a17242e38d0b17a6177c2b9832b2c910bf6550969d198901be4ba806f16da0d745ab406f86c20dcc6404063998a04e40728d0d0c76598c5bc8cf3072226844d282c513f61bd417e878d1a62127c93386210c36267c031873309ae1a0c27c815707221cfc3fb880d2be64fd42ee85d90bb601bc38742fd81ca343417e8a6f0cb2347217ec0e5130227a45bc8af103a2343468586f50b5a33cc0ab8299189211242ef8d2b0bea13f406288270e923312072c2c513f62de411a83171ff21a1424f80e505fa51bc69784a3267e2bc408e8fa51e424c3c5cf40e599e60b144fd86c309a2127c11a8d3110e6039218bc2c513f6260400985c90b8e0d0c18b8cd7078d0c5e16289fb13021bec5bc8cf306ce323417e8d2f09461954015886d195e0f5a17ecaf119e60b144fd8b79046a34c4341849f029704ec0e884d70bc604740a540e59a5e039466242cb904211245c089df171d0b1616295d516f10b161bd9706855f136c1ee42a5867e528a11cc6a70a19088e2439302841f4cfc7bc41ff8ec208fa0f6c4b50aed072e953804d001a21dc0c992f0838f48bcb5a415f9976007c2074131841e1aca082c49d002615ac4f140ef84e2408a06ac899185d02e61e883d30a2a24fa030cbc719ed00a6014806080f715341c4402989ea00a40d180f30896017e01484f5034609dc0148f130a0e13d40cf815f02c6071c0e281a326f60234224805f28a616b437e8851062e103c44882fd058a0b4c52b8cb119362b340eb811880bf00a4789850709ea167c91a819e805300a402f859f246a3c4c28384f500f620aa04dcad9039d01ee014805f089203cc2c3405f9e2600a428384f500be112496280f30341017e0148f130a0e1bf427a92b70dbe1b049e28f2b0d0e48d40d0405d8f5e0f3a014c05f005209dc030402989ea1b0c02f8f1309ea141c0d0815f0a6a00a404d807b00ba52ac91b8989094a13ccb1a405d80be17242e384f51e26141c0d0815f0a6a071c91b809b00261bf402e800d094a353425094e51171017678984f50a0e06840af81310053026c02f80131e26141c27a8c35025214d4014923706ca01842e385c901aa02e402e88b303fd035678980531f66129205cc4f51e26141c00983650dfa032425283ef017100a602f8f130a0e13d461a81290136004c055818d014e261401482770dbe08cc111409b80be01ec37e84f501361afc34589388193004c49e409b9e26141c27a948f28a6128c7f5805f00f63b9c37e86990d860c5c35f93150dca3d3c99f830d21be09dc1e48c89194645547be407b89ea4c5401586c280bf026c02f80c900f603cc27a80d5067901ee06484491e26017c184809b262a514c28386fd09ea128c33694ab112e523c7f583f30d861afc2d6936b10a21b949ac807b01aa262415781b517d1032606481c301363c4c28384f512e20682064c09b29564f9444b8971019213d498a82a528a61bf421886e30d0e1a147a78253261e1b0c34386e3125e13d4789923113e2112c22383f70946261c45b895303da03ec8098bbe81930e6446493ce80bf03bc04d80c91dce1bf427a83170d7e1b943458f4f0596017c98a807b1e5d017e07d8c8d1596329c64b857b00bd03be030885101923b9c04d931528a613d4188930f0c6d0326030809b1e26141c27a86fd116603240e381a101e625c2064c85b125e19c203dc07b290e25c4054c10501dd026e27a86c301523c4c28384f5186a14d404d80c9094a3c4a064cb23032e1a1c497409b802604a4789850709ea30d416493150dfa05cc18482f10bd21b0c18b86bf27e60364224823913e21b9434384a507e2233cb4d933f1306005c9b580c901e6026a064c1b51371026e7bb809a81533c4c25180a90bd2032419d40a99e26128ca29850709ea30d429a801302524c5477383ed04721f543ec89f1264202a437481ca8153) (ReplayFast.packedGroup 6 0x2eb2127c9cf120611d490c41e38a8a03f43028de682bf12d442e815e80131a9429f85930b862044928877b0c0a00220dfc08900d106be40d8185a5821e1494641338f920ec2044c13301120a040748563035e0a6c1cb81e301121c0c22480e91d1603cc07a829d05a6093c4a081bf0e060a6c14e81e3030a08647a38db8849f21cc5dd418581e603d414d829d030a097a0d7c29b072e078c044870308920a7453a8ff72a82198c0d7824f04a20d5c00f840f0589096e7798fd91e8106be07980e901121c0c2b1829b072e078c2248e8b035e495414e80f504b6261c12fc0c3129e4c4212dc0f301d2158c1cb844905363fdc79e8a7510da22240d184f100521a5a0d7c56305a506164a0827512fd04ce32680898b16061404480f301ea1f62044c185011204cc224829b053a06bc5d88bb9176616fc40f87bf0fe22ed20d7c0890266112414e81af182e2acc37a926517b106be0c28089026603cc07a858b053a06bc3e987cf0f7e206cb1485bf181e3c2421683fe835f4edc20081af181e3c24aac842126ea3ea20d7d3b7018a16fcb3d881f1036081c960828315561efc12d8f09084255e20c2c0890afe04ca044c491089204cc12f862713ea0a745e88089053615f45828c5303a20abc07d81f906fa046c9a8876b0eda1ccc3a187d7030a06bc0a442af84be04cc14e8bd101e603d44fa85b9011211243138099053615f462982af1176124427082350ba113863ea90288923022414e825f17a203cc07a89f5013204cc2dc83092c7a1744785425f826603cc07a858b08920a6c14e825f09c2354c5fd8c4d1aba16fc248881a89c3041c2dc8401180a2ff45d788ed0b7d097e044813301e6162c224829b053a17dc40f881b0f0e4b0412f84e1180a2ebc9468bd489c3026482e8275205e405412c900084bf354c2c38bfb189a41749e38282811303cc2c5829d011227d45c0858717f600a4443825e811304cc224829b053a022401480c317162d142c285b90dea32cc5b0408981e603d42c5829b053a174427080c313ee0222270c1330d060a7407988870ba2162c224829b03c6138431385dd0bf220943eb86db0afa314a36dd3bb276e22ec20084f102ca5afc08946278afa3592270c5f7104a1f5c654825f17fa30045d7425fa36e4174132911e826703cc07a858b08920a6c14e87f50c4e356c6018d6304be13845c480290ba2221c82e8ca9026646da270c29d18061c1414d81e302e6026481783831af2336c7a38ff084bf0a7414d80f501e6162c3fa84490c4e358c6018d5b09c22e2401485d1110e3c2c6548f9d026735cc12f81328c4f0a7414d80f501e6162c36d8c231b221fdc40689f709c302645d384e10c4d203614e829b01ea03cc2c586db0fee364401485d1281a36945d384df1cd11fde6c88c2301123c242e8809900522e9236dc58b01e603d414e80d90b023c247e784ff1faa3e6c36d81831fb609d42e88f690052097c06147f5976e314462d8c6d0b023c2404480990ba200a45a547d99e121f647ed8f9b04ea097c7b4425b90721d743df87330af60cc44478f0907fe08b40a7825b2a711f661358f9a89234b04141826109211936199828081133f6caac8f09011209ac32647d58666162c4a047c98ece58d20dfc1a309a2540c0b281bf19324cd401485d112be0b4c5de42858bbe0a123d7c6c71ff91d8640c927085ff276c3e4800f00220bfa39fc5430fc21f6c3ac88290e7e080a041c08301a2105a387ccbd1e11041e08384270ec21c3c27f90508ec3041c20f93a30e1e13fc8ec47498152563a39fc5bb2c491c3e0838427083e108c8ef93a320ad041e0839047085e47f427f91f6820f47dc9d191c9085213fc8fe40a9820e02a46d546e581e620ea051c0a311e914ee23a853a87af16941eb41cba95e072a18cc1d90631018606b8060842b1b9410a46df8db21b7a36dc42f0db51c360e2887686b752bc1ad416782ce26fa374c193295e224a25fc4bf124d185618e8934842b185410a46df8dc6219236dc26b15351b0627885aa8d23010c92146838dea1bc46bd468183a2074c0ea8a148c4339d431085e308d6413a310c46908ee3f9230dc4691e3d1846837861120e611ac88a461188d211dc835427584ea09cc2d0c1711d0909d613986210c2209d42d0893101ea0a1c14d80cb0736186c0f284ff08923ce44978f57119a16bcb118b6b03063ddc06146118c221a2c37e95c08c4309cc2e8827309fe4ebc4ee82a08c3700a4308c2730ba1166e01585d08b0f166c0348611179a17445fd859b0b0e186c0148c1a8c3718445fd859b0b0e0a8c14389868c23335c96f45ed852e31322cdc29d03c60e5c5fd85d110a227c4b1e829b0b36184468d85ec8c23356c14d8c4d0bbe58f41848afd0d2235744fa8cd512a2086431d813921a644dc12c95f48bdb17b42c3c2570b0d17b62f68069130d17b612b89f10536254410c870c8a77107429d45e986660a9a1ddc3150775149e29386f90de6364a293cd330de234da078d47f096a149c1f0846501e2043a2f1d33f1e51156e13b858680bf1744225805f0ab5176601485d08b9b526c936835e807300e446345878ba2160e0148c868a9b167c25a94f310ba007c232840f0a321ae4a334535884e42ba27ac54b2b32160c43c882289e7579c6e2804d009e0642250ceed1cfe59fc5e3449f8602))) (q (q (ReplayFast.packedGroup 6 0xcac1898ae0878f31f445983c6901b03d42a5859f28ce112c21e86fd24fe233cab186891019132e7dc8fcb1f923c7c78183971f29111641488cd088a112a264c4c9087e132a489c6e3129a4dba0cdc271145e066a45bd2df054d0fce2f383f289632afc2588913116d2496713880e92275bdc25848b78656312a452c37d0c9912c662c8abf090a29244528c4f0962128c63181950e6a1c844108ff3169200a4635894b18cd12c62428a49116e312c6278abf18ce244c63585b50962318c0ca8735104258a2489d4c909a2079c55f88a5090a29243c98029113a30c45a48c6502363fcc0ac871d0e7a061a258c485149222942da84b116923fcc3918912896316d445b8c4b2992134445281f718ca19f4489879d0961244e41285f70ae621ca258c8a50c8e12145248abf03ae1cdc3918c7b01be06c40d98095096205245da844d022e041245bc48514922afc0eb88a5116e0e843d187a70f421ccc391882d0e02065463184a301be31640498b490052125c6358c650a62319a45bc9130f4e1c8c3d18733073a12145248abf03ae319c45b80e3026206cc0468149022e05f45a481e12669244e55f8e0718cd1916322961e921b179c75848a5914a319a45bcc4b188643341b1802918d522966278c69090a292461c8659157d121645b81b9157e319c1958e070f4a208462789df089231820dcc299005906a62ee9386805b249445b802d06562c8457f81a903721e944108449124d06e677a94f7164a00a455141a986562c842bf86f92cca1c040d581a9073e07545518029164a24345859629103a20b42988b1f092e11242518b17114a2c72016c449005a12140ec81d5124e2a8c41380290f5206e45924485890a577c3d2882113be15fc4898d7c924f2bfc4ef8b16890b35842ee8fbd2c8100b659081d9090a1e8c399802d19cd12161d08ef506ee36840148b9c841b076409d820d0e5e1ccc3f387a32d2e1212492c8b718321be455a83190f4a20845ff89df0892304a48fc763172124763758689114d244e2dc85f6921f1bc4a0c48b7923a243c0448c4b1226350c69685b9089234846a18d39116e34fc2bf83db1a8617dc9da881e916f1c0432384a30d1e34b46a1829901ea2fcc45b85b91fa12476044864f1a8634842bd858b063603d419d8f8892270a645f94911853212e2487cd45053631a244cc5071131186e97485e30c363c8a3a0c137039d1176225827325be11720afcab1181e1d0451e40038006057a086c003021903c600180f08153000c054490380063942149c00305251536001854c915f000c4574901800625ba1eec00307b913ce00184f289eb000c27a434b80060d2a0e3c003038d233e00188ce91fb000c5b8436580060d9247ac0031e7923ce0018d3c9197000c46548ed800631da058c003016123ae0018b8688cf000c23341c180060702249c0030925236e001892c897f000c25f48d780062722466c00315e523260018d808323000c0c846df80061b7a463c003124d22ee0018cba9173000c76c45a38006168a108c003042122de001891c916b000c57a48a7800633ea325c0030c952286001893a9133000c4664893800623f2447c00311e521e6001892490ef000c91748698006229a433c00311b5179e00185e682a7000c0a9440f8006103a432c00316a1216e00192029077000c92f482b80064b52414c0032c0101e600180789023000cb43480d800653c2087c003021d08ce00182328fef000c66047f580064c8a3ecc00325e11f5600192ca8fa7000c93147cf80064962375c0030dd5073e00181ce8f93000c48947af8006247a1ddc1411ab6347466a83bb15f9026e001809a8f2f000c0c6899d0326179a33cc4750cf11d26981860f80065684307456385864c72016c1d9005901d6786878d1952030c03a89a2837b000c3a4414383a2559a040c7970ac6050c3cb828b0101050e00187970ac60bc41eb86690f5e050c0dd81bd07560a9ca6c812e8287000c3cb856305e20f5c2d286690f5e19b4b258445028622d417894ab1185158e33480a28103000c17882a10102158c15147af8006090c1458f4e8f2f3a3491d477b823619323b5c1d515e11d8e0b987631616369c5654763823604746514747885249da36dc43b1c351a5e17480330f2d1a069d487508cf311cc2f145238006148a328c1712559193699f8f188c4f0a8404482a28b87170c31390ff04d246ea313c26504d6448a2e1d0051c8e41822dfc7af0d5916460eb88a0856f0adcace45879d4e19e406145579a5a351c2da8d428aa7000c02080b083e3529c13c400b83be0cd2001c00b000607c21ccccb929ad000e1cc83d300050e66a1c800307320f4428c8cae87371a045168a9c8007000c0058e1d005607c2001ce1d04ae002c63985530736000c3b18037295e37d47068ded1c22385413c82eb0aae181411789111bfd0e6e12b800b07320e6c9ec94a3267e376c6d785870e8e0bac6ef458798e6385c3a988131b96370c5b4400ba876263caa0800a8b0b1be44d5435786ae42647f6818321890fb603883ec872f109c1cb44e195f24bda086c58b0219124629c85f10ca23c04285439784d6164403992d327865c220f1c47903c50d5e1ab818102fa41621abd03102fe46ca157c17d055d0b167cb8fd30d4a3f42157d0590d4a416a12fc90f02fa26448d5425183aa) (ReplayFast.packedGroup 6 0x3b44216931a83c7165c768407389fe01ca0bfc4fd09f6555a039c00700e505de65e8dd4800f0ec4239846908ee05dc0038ea9262a38920bbc4732dc24c547564007820610bc1d886a30a7e13f4003817f262a388470c833702ed05fe00084fb1d46387c2438feb0f1a362a003c17f1c3e390421786a304d200bc36a84fd035a06dc27d81e31d66550474082e5251e4d8c3a887530a1e1444384881308a60f8c1f4850b000e14b443741e38442397c82f8dc682ff4c5465e8dac82ef388c1348e02820700040818eb7000232f46ee410380023b941d8800102ee3b5c23684570fba1ec4095810282ef00046ee810300020ec427c812b085611cc3d8880109d205cc0bf96eb1c59045621796ce820713fc775407189fa35f202fce6d2db23a92000d3750002040c1d8805f0ab637ec27f8eaf084a5b2c0f187ca8003017c1d885450002043c239807100e74cfc6ea407189fe040a000c55b076201c402f810300e63794000847302290006000811589fe382a063c0f51b51000627e84f909f6107400087ad0f621c243db87db1002102c204845709ce001c2878e050d320fa40638dfc800310742a284fd09f20f3c000840b1bee1f1c35388011259040e02f93750ab60ec40818ead0a8a5b940878e0882070ec42ad937500be040c7568ebf1c1215140bb83f90a463b82081d3751d5a01c41d8855b00e6017c704854502e2043c2368ed11c521744a6686b90925017e02f83b10ab638049ba8ea500e6388c0818ecb09fe017c764410389f204ac21584730f5a1ec43ed880108ae13a476281732dd63732063c5d3288d01ce9ba805f00e2156c1d884f9018e01cc752847901363b2c095842b0425026e27f8ec880e70ec49ba855b00e2017c0398539018e026c08184770421040e0398539018e026c08187550229040e06380730a72026c400810304230b7475741e38eb20456748813d1c81040e27c84252d91031e0398dfb1c02031c3d8853b07da382a063c4f90fba116c702877f0e52206423c8035020637f44288df705da078c6f78e09022a088a039c0731c1e152c49789f1299a16743e98e0880e7031c03982111d99084e10987b08423152c49789f1299a16743e98ec8818f11e423b8eb31d5e3ab42a584f507ba19844f894cd042101ce0398545021d01ce03980c71d65084e0bf96e2818f152c27e84f90ba224bca6686990b1e16742c484110c9e1f543e38e8110320b9c286409b88f2043a02fc59f00e2156c1d8892f04264ab42a785d10d32017c7078eb3013613fc774409b89f204ac21584730ffd017e03883b10ab6084c956854f1c62146402f8dfb1c82031c7548dc701ea49fc22595630a0e10fc260809a818f031c2a6c4570fc212fe3ac813d1d21031e23484ff1d5d017e02f80c708e611b427f8ed4818f12fc6fe80c71bd112fe01881031c8a3aec22b87dd0f621dd427f8ec080bf153402f8dfd1c1637a423980c7806e040a02fc54d0ba21a6427c803100be040c760812b08561ffa02fc54d0b3e11cc3b98ec1261e0fe4260805f018e03dc04d421380e21942087c4212d961f14940410387f2040c94a948080e301c42ad810f04260fb627f8e08842701c4087821309fe3a5a109c0710762043c9ba8213027a0b741398751097e1f6c22b87b707d912fe3db846d07db13fc7388ed12db2153476442dd89fe3ab2109c4ff1c9d043e2ad83b1021e4dd413982131c8237ec01785cc8427095c139802b042611cc1f6874b03065b7c70082eb2d71084e7058e531d961084109410f8026095c2ad83b126ea112c015843b087e10f40878e5305ba3abc7608dd5097e2d741fc880d1dd112fe23687731daa3b740858505097d043e402847308d23ab475485050a0e043c25f4805805609cc009825707da1d2c0c18dfb2dbe37f41758b5d07f2383c4068da88e973a446fb8e3d1cfa10ac5f343ed8e963a446fb8e6b0a8a10ac1f6474b89f21a9c275880310021d643d8874b1bd204ac720474b85d604f470b8dfa859f1d644014213805e17341098ecb1ce60b3c74d45cd9cda3a9474882cf8e962012109c12b08e61eb493b87b705d65b2c749407180e2156c14e827501b24dd401582130b9a13f427d844903ca0b3c6f584a316320cac69d45cd8ab6036413a82130a4613fc33a8856842713f47408e831cce38e46f984210b9901c69ba802b0762156c06c8275126e01c407a821280e3399c71c8df31cfa3a24038854705d6060c43842138b3e24d4109858b2c4222cc37d8449123924d649a8db0926f24dc07a8db0926f03d46df8523126b08946ec465589461c0432a492d89f21074273477388e611e471546958d2a4dba3a5d27d2db1199e01885411c8510d620f96cc87634cfc6f042b78f720fa2099c0f503ba03cc099802905320a7415b925510f208640b081650a3e250c4e2882308321dca15bc133053a233c0148b1b061224b44e285b51866594a099c309056e58d415b81dd0612022442b813301d210d4a979403076110d62b689f887630224099830d06121d2a099c2b7061203cc09989ae856f03cc04489af056e10d41c4854b07610ade184808910da215c009866704ea0adc3184667861212e4079808910ae199c33082a1135e0c341d8828b11e60bca498c6750a0a19c2496c3092c6916ee4f08bcb194e16ec65f4927960e0cac69448cf999e)) (q (ReplayFast.packedGroup 6 0xdc5cb4035806a00cc79a4343aa5a0ca6097864c860f4b4463d41ad835a485423b90b6809f0b24027412d92060be2054c0a9025902e605c8307197a165c9ba8fc886330ba417585e28173121c05c4307997a4e8c2cb931507a214541e9800d07ee121c2d6833709950bd612e8c0885cf00344a242e3959e16d456942dd893a12640a28eb0859f12dc25e890d09310b2e99f8f168523077c9ef426b8c4a178a127c41706b1088e10388590da60c1a0f9c031006e3bca0adc15b05c62bea0adcf3129d63c3a09fc1f304462a7a098c13b03ae10e2050c0a116c502f6b4c81b318f5028655080a10c762e0418e8b930af6196432e8a3110821ea47038b79017a2e04050831d172618ec2bd865d030a20d205ec29b168d02865ca8aa11726093c1358b8114622e4c5bc86f906321e94410879f0f1e1e8c3ae832b03b2237446f857f027e0d74446822d168e0bdc2fd85f7195a04c41028b8f1cfe02f405f82690a8600cc05082a90e26090c771870716da0bd40ad426b849e2de437c8aa106320b2c3d2424f9542079c3c98b57064a2e44254824f053a030c5c081f90afe08b43af814e849f079c5c88aa10f262d5c19284a9025e2e04034857f1e2e3c84aa08f24846f16dc5d442338de208cc41c85bf0cae2134369950a84671bc440f884b282508c612182a8844704740908ac883e7047408f8b54837315f432781b910ae0364034858b1f120d3419e41b98c9e036496f834d067103de2d69010819f112411180f30abe0f5cb0f895f1fee162c067827b03721b8c36e966110da157cb0f83d701e6022407480f70dce03d40f9954109fe128c45c92410862229c0898adc83e700a437186dd0dce125c45394011f2e220c1b640cf9fee59842c5855f2c3e179413d808901e603dc2eb80f50ae6033c0f980c3068608c46f596110612008c5f883592b7e2174007801f096a06e4096962a846321b42c580f3011203a407b954109fe128c24288b908622c0456e924b11f107ce2af961f07ae18aa067cff72cc2157cb0f83d701e603d44af80f3011203dc6068bf5156e0cac1ac95bf10ba033c3c6813717f207ca111c2991fed084e489846684230a347aa41ed9a323cd20f1cf0b1de6099c77d41cb8dd6147445d41b78eaa144438541ad88d211ac2f1419d807e042411895f682ff1a2c1aa828b0dd505de9438862827b3e3c7d381811e3504564c5821a821f11041f840ed84f6019c11b400180021a6a063c0010b1901fe00093ee80e70004a2d407180021b5a02fc0011015017643b821c80a72dcc5b34051939e093c33c90ba809f0d94169404d8026192a01cc087071a140c28085e7112500562b2961e800f13c40b281e1033900060038001002a32f46d44015a7460006063801300e6001c00083b109f2013c6fd8eb71d5e371c351804d00a23a9401c852904ae05cc00a84eb1c3e200c3ac80ec80a3108cb63401589f205cc0c6819309d61f643fe87b70fb6017c22b80151d5101360278dc700e63abc0038dfb018e0ec423b84691c3e0134754404f818e01cc1d8810f00a211cc23687731baa3b54026d3e52dd6013c02686e880a3043c063801300e600041d880531dd637540288e2b1ca600dc0388ecb00fe0e8c0c681930d863a6c11986a505d6049c65a4051800201cc77580c7076200d40388ecb00fe00e45b782571d820144730817f0f761d644038e5280a700041d88053006a017499f8ddc80a7031c087813d00020ec472c8e191b6204549f2948b0ffa014c717870902fe391209ec001076200dc02e8e2d1bba52d4028835b0396014c732825705923b0c70b87b902fd043e1d88073000e382c239810f006e37a2063c0f3000e031a02ec54500b9045621496ce821f0ec42a280070002384c705805d88520174b67405f80fe01f402f410384e230b2076c8071c81026e0cc81bc80e713fc6e9807301da13ca039c00707d901c621a87c52aa9001e1d881030a7e001c0398031085a4c6c1e787b1100204540388ed509fe3b42038c00700e60ec4081853f085a043c09e8071013504f6018853f085a0f3c3d88801022a1ed43ac8177027a3a6a0bbcedd09fe394a039c1b7035a01cc00381030762078c98a81771c3238ac08a88030eb204f432641778762040c0038073035a06dc0f1931503da05dc003810300020ec4351842f022a200c4008759102a3b4c92d8e330aee1e346c341ed9c923b2c7118115059e3b4a0f1c2ff197a37320dbc1ad197a165c6e841ad80e63a940038103076239040d6842f1d5e06dc75484b503c60ca473b41e387623904081800700e63a940d681b71d5210bc75781ed1cda0a4474841b7805e115c39f82eb1d2106b60d6854d1d5106b60388eaf2d9e12fc40140718daa13e40d681b70d9a12d40388d5908922a0c9e58d8c80e7001c1d88103084e13f420687c710025b3c0398eaf09f2360c2778d870d4a3a42039c42709fa10343e388012d9e1f7422b81e309fe01ca0f1c4fd081a1f2c3ac93151c9e3b4c71440739daa394c27e840d0f961d6438c8427005e09a4769928f28fa38ac16481730d21001e1d8800700e6078cb7296ef262a3aba0f1c07302060ec40f1821109fa3ab498a82ff1c9e38a476486811da5084623c8e290216084429f84fd0a02084c7018ec9096a217420742138d4a3a5a108c26b1d2d078e0f18ead0062) (q (ReplayFast.packedGroup 6 0x26143cb80d1016e084c23040b383260664225818d0fee19b405293a307de00fc92993bf115e52ac22180d70166086c49489cd11de06d467f40b3807e494c05581930332112c009866d014a4e8c2a893bf0602223c457818d014e1324a5583ef01664b9a05bc301093e02dc0e540b384e208da055c079007e02cc47b8744814b4dec014859a80f302ac0c9803f00f222bc0e480e70e8901e601480ab0332064c10080a524fe01f403c93a3091e122c1a6954106ee06d44ac8bfe86ef23bc4738f451f6e06d474e42018026063401f820110d22672055c013031a064c01f856b0156073c2518339024e03442254371973e3e921aecf071dfe3f5a015c02b04f10b56352838a80130b54004434b86e60dc4061434798f625541ff434586560efa0bfc6ff02fd070e0e1887884bb1b6412e430786560d72087c567021d09f601b960a84cb00fc38640ef81de0aa212fc2c9179100062f8800084bb1b8c1a54237802622aa119c8ed0f9100b6448802c845328ac52a41cd87d20fe404c8a368357365460741a997c64d720c4c28b04a61a1c375416bac862c12099c0d90b1601a47ee40f789620304183943480e72e8c5cd8ba0804b02842298c7f1b0d008e57e80f715e200940398b15115a008c14c8abd02660dd41b1837b15962ba4050834502c6272c05596fd08922c24573849902d6209447587d7136a2c32099cb11004a008c14c8abd0bbe03dc578813308922c22099c57f13be2f9441380a10f5204cc890402381ee271407b802514322c4457886b30f3e1e3c1de8b0903b601cc58a86f1054e15fca1188bd01ae17ac01181b1040a0a54368822f0486564457440f7804a2c440398b150de2022450c829701ee2af40d5857f2566206c96092b115b500965858073162a2c44558857f03122c4c30e81cd0352207c41c96f7004907365898073162a2c442db8af12cc60de41194189962215fc0398b15156216dc585818901420e0c27181cd15e21dac81d86d1046d07360398b151616062405084e315620e0c58885b70352207441684ad0c4a3b3c56541a9962215fc0398dd716290626588857f00e62c545588b0b03122bc4b4d8acb0c4a06a440e8dd6835301cc58a837f162216dc3b4882d04de12b439d808d09a219fc9bc8ae8834f3bbc0d3889e831301cc58a8ab106f22c442db85d1031228642248b090bba532c9ae80f5104a06ac3eb9357161a128c7e841898e0207840398b1515620de458885b70ba22c2c37881db101e146c49296830f422c242b986d10bae177c41682370d5a2af426884d508e611a406b8b0f10e605943e48b7523a503de5888073162a1bc414b9689157901ce58580f7156201cc5788b11005202841bb818909ae2c3c3c685ad03522c242248b1101ee2ac40398af101421be413e8a18831303dc558807315e22c4401480a129ee1e9c1bb818914320244976418981ee2ac40398af1162200a405094f70f4a208424940f7839a03dc36184d100e60624b318b1115e21be4014878d1ff602845878ae900c6161443e879f022e1e3c95282f8839b06240399663067a073207bc07315e22c440c49663005202842c287a5104203dc58941cd80520284097826483132bf437d80730452236436182090d1613445878ae903120c240e6802900c507365788b1122421e9c3cf87a50f3a1e3c41093f526fe277c200822f161209e40798eb883131bec1148209161e23643458ae902ba1b0c268953f162201cc57886f90052096c05080630ed658240e6808d0f4e1d0c32a81891616233408b825e84532c4457e857f0df601cc57888ad0b5a00a42e485c719ae0f1c05086732cd60e2441d876b0cf61a2c5748063068e06a481d822f1612177c73f8abc80e72c44039857f15f901ce96f83ab06122c440398b130f26022420e8adb14320a5c55e80c10ab906e637a900a80e72c4437a92df06121bfc56d863b03720a7414d8ab1157a177c0c282070eb6206c11485f504ba16b4039867b0d7906e65888a190372193c361858b00d213fc7e7441d95962ac401480a106fa05cc097841c89332c44249c44915fa277c584404380862402132c7630595096e12d84ff04b6128c1e9801107a21464981946f0e02567465e931504ca0bec30d8ca284cb0b2445f8eb484b751bc33a41e383c6096c13482651f3900e621d803888d716d4487445b89fe110c7d7445789fe3d2a229c4e309ba360a21cc5a50b521f5221ac4a32849108e5228abb180e30944e88c2683e707cc6fc8f34883b1d8c326436b801e005c44b836a85cb16cc37d86e10ac2149212cc97904b1033637996f312b901ee2da86f10c3e0334a8a85f30d9e01ea066c61f0da61b4441b89bc80f74b5c3564015932e0c244ca807b0aca3e7c172961f002a3e3c7ce8a7510da162c066895904d21eac77d40cd8c9e3e7c066841d1f29033601b80cc883b1954983441189fe3e5a00acf9f1f1e00dc3268479002a3e742c58a750c9e1044a9c94410e8e10b420f86031f323bec7c9947f1f29104612b876712b110360d191410141102e4cb8f7a881309dc2e843f98126025406143f18bee4b447f943ed825e0b2c09fc13f0b4d096680f900f04b23fd21f4c0a113ca030a1f1c12f16a60b2a1eec4ff079d0f5eabd85e2879f4cfc7c243c98a22114a080cfe9020226c21d8d33f09710d6e1e48f3086ab) (ReplayFast.packedGroup 6 0x15cc07b813d16f613fc7f983f106ba1c6c39185ad0aae1efc3f988250f1a0ffc0dd8d41083e10a441940f7a67e03646a1857308960b04a37813d005213fc6a3855706ba1bc42fb87bf01ee20941fe85eb01ae1c8c1ec844701be02344548078827b0b0499f813d1fe62dec0148c330aae3f4209ed46f0582350c99f85730e361c8c3f988250bee155c2dc802917e62dec09e84d109de35040dd8833083e3e920ddc6c70da217ea09ec02916f61bf42d682c10a1201e40dd8271037a4bec3c6813d19ea350420f842927e90d7638f881f01be3d242fb434d84f20a8a0e4cbfd0fd22fba0b8cfb711f611e47db893311f5044666b8111069a0ce4088844b039205c42d085cf0b3e258a0e4c35d005204441a6812f00d2128c27f81c90222112c1ae8029016a27c45e68069054608d42b889f30b5d07269ba8587039206d42318eb486bb335c2e8435180d22f446da86b0869f012c097411199ae044201ecf570b5e109401e4111811209d4150827b01960d2c31885d9069e0d44a9781e5039e174442888650d6e0cd44708391111e0444242937510aa191c5754351869e09d4044834b0c6215b445a8db8869f022419d8e63069609d40448631069e1764150827b090a27c436c86e10026087443388550a9e0be47b28890869f022419a434b8ad217421a3c3810ef50cbe16d831591b21b0c27f87d085b70b6cb0f856506034b7c22e82a885b74b7c00983c7055108c630882690c4107161188e7e822307140dd87cf02220be2160c2c106120c0496f8d2c85830c0469682c101122a02160c2db01b201a4160832f0bb2023418a432f81b20b0406f8723104a0b6c605832f00523fba197cd552c52361218ac2db03c6302a160c06905b6302c05a858705823be4651834d03c50c0616d839d054209ec24282a885b70c0416d8d2d00460cac14c8d8515020bde37c859103660bda180c2db1a5a008c19581d91aaa12c46c282e78afe17f216dc023053a2a0414b84b11b0a26a467042c18592028448f812f11490af60e293528537588c133964c84a34b043c28222846f0eac1b2422983be0a4402592f8844b3f0c109c4ff1f890806321861883ef16a41a841d18a8658da0e5cf0f08f23d0a0c3c29928de0f441e98cbd0a2a0b9a0bfcaed058101ce6ce807282af3bcc1128f08829b04249fe41438042050c15440218042307c55b814317ea300c19581570419050e0a68ecf02862adc60c811d02e604bc100414d956e30646118143023a05cc0a68bcb025e188c2f1414d956e30640108c1f12d62fd431c8143023a074409d817f13aa05342278737184220fcaca8c2525be1e34044834c82ff0cc455b41438186050c0148c248287030c0a18c23030e2fd4b4d8bcb156e0c9455b80c30286308c0c38bf52d362f2c60c8c0d0042307c09d8c0308fa075c0bf4187954e2adc0ec80c3181a008460f813b03963094379818707521e8c3d387a10fca1e744168c1909be0e6408b9703184219f422796af08f612ba0e5c0290185061e3798ab703b20ea43d187eb0e66008460f813b18320e646018471032a1204520815787b6112460a41438042307c55b81430186055c382889482af030c0ab812789e2049a0abc0c30052309461081570c3a30620abc0c317ba00a461286ef0042307ca07883f0fde101460c414397ea25ac60c402180422ada099c61d0dde075c05d40218286055c0148021094604cc0bfc089148104ce60c8c25184618745e8813281770c745e740219806050c0ab870503c207dca6480891482112c01080bb01822edc3c4817f007215dc490402182ae022452081d7183230341e2834701c615cc38f873317ba53e401083091e22308a0bfc157011229040a18c0d0e0a306467b83d917ba0fec3e18739112a53e20abcbf503b2050c0148c251832055c611832f0c3a2fb431d8bdc82af050c0148c251832055c1ba8bcb06c62fac15e86f30c8e1c042519425181a174424b8bdd0fda14bc01c969d110603cc5204157828600a461286f303b20e9c3d187a1107220b40ab817f184619541848bdd02724e5a0bfc32f10fd055e0a18029184a137c60641438186050c612815717ea2f7418a959f1831055e0618143184a055c5e583810685055e96f8143184a030c1998bdd1846543c60c414384262f2c0a181571d9e2fd20abc39d094621cc99f82a903ca112444e8a75181a104c60a95491841050e60c8c23030e030c0e8811d17ba0c7430a81430e5e1cc439987850e7a1e8ca77825105562fd46068cd9040e2edc14d817f14822fac0618157039657ca0a1c31d0285061e061864717ba308c09c831d030e2fd412887a30e66267c60c418797ba191c611831d0272030c0e88c0d1832336408e899f0c2a1cc439a82070e7a1c845db829b1482072c95c818684270b241a182c9025e030c08d834b17ea030c100c089148202d403481cb1de107361ee86be83970fe40488c0c83930fa40e68228833f3fbc0cf41aba81a06aa0cfcc1903333fbc60e85b51815064e0e9809308d5049e96f81df02ca214c025819e81cf4dc4aa39368816f1c8406f40b385b635ea055c85706760f3a03cce4b06b9012e05580790332012a055c07903325092052c081069d01e603c84a501e60292053c4430895029633680a501564e8c2a880a70cca19ac01f925300f2004c22580b3024e))))) (q (q (q (ReplayFast.packedGroup 6 0x7e49bc802925ca0f5403c8209836a0b020a9c4ff005214840a9944725ce40240b2843b11310636039818d03f3012c96f418d89fe48c2039c1e1031a01cc2ea83f280e706340f0848f00e6073a0c6c16102c607e4251833b02c2058c0c7818d03f2121c25181650052215c478931503360db431b41f985421284129851f122d01ce15080cb05510096039802480fb01f40fc41fb8a86080a0fcc27118ea0a8480c83ad0dd5072e1d583ad200d066e1e784ff0161055ea348781057d02c699f88d0814b51bc8c8405182ae3be201dc11f04d5002e01d88552505000e96f83330cda002ca378089000601441694003822251bc001933f066619b400580690d424d1c0528bbf1f4a072c1e28f212a723f4a052c267039602c2034c08900d1000e04483330cda002ca37800300a306941ef80688007095c044933f0cda0444005946f0c9e0e7400180690d424d1c3fc8f731fa614fc35286050c5220c43cd838706823d9a015c27d0405000e044833300164cfc088946f04e219b4034805107be198c381800306b20a5c9a383ab14ea066c015923d04ba2364484402badea1cb427b400ba8de4b7c3368333267e04bc44b94ab0096002c05296b5011201a42258a7510da07e414b802b04aa5bd4987837083f34cfc336862701ae17ac73f87d5281209741b841cd809648aa0ccc60f1171055614588f282370b8c01141018202046c2f182eb1e1d046e17482ed1e8504063268f9f05de3cca07fcf3b1fa2594478240e18a8616f2058cf3504ce3eaa04ac101059500d601a90688123075c06d401781c202442a586c3012a145c01494fb05f2170400b8299050e09e401f85030161024607f8090802f4ddc00b825503e10246048925481ff0cd4070c29724a902562a58ffa8123162c14c832e80ff4c5430d406980ca01fc048969b00d232d4547809509620a5c60e81f9192635b42bf822d0eba207c0cc9628812b0e7412089a919d101a6034829709624b7c18480650de202545328a7b040e15fc115875d103e4cf204ac29709620e7412081d70182038c25880650e46209434682c080d30384032809100fe17440cc80952d362f145ff8069192615fc7e88f8b0cda3f6a04ac2c1073a09040eb969b012a01a408c8c9b06fe3e72070c0912d361c0c0328a57147e16dc1bf94bb022201a47ce40919d9e02445c2839d04820384462806500fe03fc37881d72d1212c416085b502320a5c1fc409180ca0e74120807f01c203fc37888c503ae046c0488bc519365a2414b84b0812302442db8119193503fe5d0811b1969038696f812f00fe0e74120806506120384326813901fe2e8465a8a8f1b9e1abc14b872f09624b042ef96a681ff193409c80ff0d5e1cbc9608785044612c414b8db7068e0dfc06140ff94660e0452b40e196ca33a41a38c7880ff079c1ce82410e0601940148793025e0b0403f8309022203fc0aa92ab052e12c47a381cd0c9a03840fd8b65012629920fdc111135228cc52b83670e5a29aa0e6c8c513522d3a070c64d01c228cc52b8a6506ce081c5358fe104e2158a070c1d70182038438d92c125ba08bc161931d13522d94663836718f105562c38a3f2a262f6c06f81391c7503fe03f8111058200a403282571d4e16e405a80691e1501fe0f383ae80cb07ec0aa870300fe03fc658806519260e8408881cd0412368203fc065173a366c0ac81fb01fe32c409a8a8d03a62c843ef8c9319ce04e41c9807f018212c414b834306fa050a0e6c0ff196201945ce838106862c8207fc0ff02ab2c846738139026a367c1988a8d00ca2e740e982c127423fca07fc135164207347678d4280cb2c8407f815500ca050a0aacb21026a2a3496f8297061212c40608c7b0e3e1c6c3c392c102aa339a0fdcd43026a0e420aac139044503fe6a18135039901960148065196204d454682c1012a36847f7837f04de1db4391813506ed019612b80290ba204d454682c1012a3fbc032933f1e15019609a825700ca3fbc7a081fb026a095c7f782c905460b040b989e713d64b7c0258ce72e063c9c4ac8d9b190a15dc1438fc91f823d6c07f840704161c9a09ac1351b4205540448d431642076437983a90f3e4b0424284491b2e25b4673415586122c841498d4306620a046cf41359ad202246a18029173a2c840ec84850dfa11246cb83bd0d1e04d46cc957f19cd04d624280c50bc21bf42b48b2103b20e541d38d9b0d121bac24481351d32339c0aa863e874f121406285e1164207641608395074d0ef624284491b2e03142f082c1072a2c842778d9b074f056420184370272339a072c48d01c90e8609787df05950e4659081cd839a2e74546832b03b600a46d086f307521e9c391839101bd07361608a8d012607321c8ca8d07420e446cb832b03b62e740148da10de60ea43d1873303c2023400982c11952366c1d3836306ea3444658933502c6006c08b812901a21d0435743a783b61bcc1d487a70f3a136433e9405084e12cc4db43a1951a024c160439183b64b1a0e6c32b151a076c1bb87210f4a4dc41d083a91b420d843768d110d163fec08881cc86ef037c54640db8182036a1aec3c711c90a4e1958b208377177c3ca40f781ee29c4074858b1a86121469084491a720314067813d1a7e5474666413d8e02191c25182dd05261baa07bc2411a4251bc160933f1a86) (ReplayFast.packedGroup 6 0x3f442da88ce807b00340c380450112215c022803d001a03cc044844901ea1c04788805d09fe019c22b8a0100e6004c1ae40739e2227b449886e107d606d2033c449001a1c044a3405d9f5e19dc4084045808a003407981870335011601e800d0042022422480f5004601146998d2b0afe3e242c580c91efe1954aec404583b2011462d8d7f018a266c6c4805d25821e7c5d68d9109460f3a02ec96d19c501160ec8e070f4a208417389df18ad00f6006802101e6022422480f5008a008c6268d531a3a356c06281d900ba095c01e9619098e15cc2bc89f50f461e9c3cf8f1104b61ccc3eb92c11aae4db499b82830276081403b94971efa39bc0a4817508a9017604480f3001a00840228c4d0892354c2f0805d1ab634745fd888700520284a7b879f25820a0c117961904b101766ad8d1d00460764b0c9640808b022483c804526ea0034079819a808b0174022800d01e6022466e819a80bb00340108089030e0a82022c045011241e2022c0e9001a03cc07a89c10e0200340f280f528de19d4ace82330b2e3e0a016c8a70b46105c47b87f4801b022419a81e5008a00b46f5805d10da0034323844905ba033c3ea82cf261e321202ec04510e600362248021008a1c04006860f03ca0172006c1e5008a00b46f5870102220c240798089089203d40068485058204d40398075019e51bc03387d480eb01d47d785971f8501d6502881080e72bfc6b08d2103b2381c26187a71ada1f5c44e93bb1acd003601680f5001a51bc1b8403d807a008a006c02d01ea00341b8403d989a34740dd8d5a801b00b4022870100420f4c502800d022a275a016c0450e020084079844901ea13fc251866d005a4c541e883d30a2a145c006800f0022086c20b8749007a186c160405d81d222e2016c045094613fc3808021089203d4016805d0412042c3a4405d858200840f28449160203a40cc402d89fe044402286c30cda1994251870101e6022422480f51d561b6c4538f4b195216ac362902d1f1d00860f280f501e6032c02e8021005a0a6413d8089090a01cc25c84ff0a0a08cc42b825904ea10c498a823111a901ce022805d804203d4079805d12220444458405d8e02008401680cb04f603cc0f284ff09461f24242805d07864c549ba8597046206b4615405d84f6121438081e5019600b425187c909fe03d40da402181ea03cc14c81e50196008401680890c6209d422485c500ba12e427f850504f61214119963528de3aac56e843080bb112401680f30532022401086310b8a09d406c805d00e6162c5e8833d059218ba039c05d04f6121401680f301ea079414c808901960084318827508921c0403a87c9010e2814408809f00e60f7a04fca05262a58347d788d9110d021e38081e5019600b403a87c900ba09ec242844901e603d414c8089004218c42e2827501b223d4a3781f703e61524580897d0ca6073c3e783350592080c0a3875710aa1c5c0b98883013d01d601680cb089204f443940739bd61c04a3783d107a628143378517001e0bf412981cf266a05bc46c84f680bb00b407980f503ca0a6404480cb004218c427f80450946223c0fb805d12464504061405d839e1f3c0d08855028d0116044833a8043079407a80451222008402e8deb262a039202ec0f5008a2444010946f0a024c540728a0502a5008607a81e501e60114488811101120a64010820500ea1124016807300ba23d4033c38d110501760f280f301ea0a640448021040a01d4022891100e6044418484490ade09ec03385511f5e2fbc5fe8aaf03b217740e4826d110e0d6460289fd010e147c02e4073822237ac2c58bd11785011604480f301ea0a64010820500ea11242b784ff014a0c24088954101da044c7a5807317de2ff45578045180d03b60f280f50196029428284ff005a09ec98a80e509461f2403f8484814b141427f808901e60a64010820500ea03b4086946f02c21c545e891970e1e10bc0524161832e054e1e9800d0f5d043604480f301ea0a64010820500ea13fc03c80eda6ea26bc058407580462fc41838bfa808b0764261402d81ea033c13d816109fe00b4022887307a60f4424280110a324c0c03f404581ea00b498a828f019e0394b1a402d82c213fc07a80f3019e0a6413d8089089201140168f1d00ea0394242817119ba2412072c08901ea0444086407584f60a6401681e501960a2c371887302a65a54242882908c605c4003892b0d8a1652022c16101ea03cc065828b051e033c371829901120394439959d02a6550c076804505e218ac1008feb00ea588a022c12f112e0112072c2990696022407980f5019e058419d84ff05161124a6180e52cc633745458f4a81cb13fc0798299138e0964072416181ea033c044891101ba0cea086c10d0679032632a96f080e71bf43c684492cea1aea022c04509fe141407a82a104f64c540ee8485046606d2022c2a104f6019c0399669051e0aa498a95bf09fe03d406780c9008a1214b1a88a3099a06d2064c1dd0191054e088959c81cb0acc6084073831a01cc0fc870509fe4de40a992df01ca0ccc25194ab07ed0396039818d0e0a07e427f937902a6549496f81e1039e05940b0808925fe08ac07281c1041508ae2c5811108825394562841b001a189c4af925304f60d42072d2df0e0a0394375420ba5be04440f081cf02ca)) (q (ReplayFast.packedGroup 6 0x5c60068a7282df00345314161801a2a1a0acc00d14b5054e0068a0c8293003452a4133801a287a091c00d142104860068a248217003453340fd801a2a5207ac00d14c103b60068a0881c3003454840cf801a2a4a05ac00d149502160068a8480fb003450a4077801a29a2038c00d14dd019e0068a3c80bf003453b405d801a2a22023c00d14b1005e0068a20802b005c1c440059f1a019c7a1400180023e3c00293751f3900160238efb08223e6421780011f1e4c5420640019e66011c77d8015132a588c0888f9d01ea00544ca81111f3a0014b1180471df603cc00680011ec20a1c15381cb1ede0b647cf4037806e1a8c23980d8808f3e5c02384ff1f31011e02e864d27463e3c2ad80471f39017600a81bd00962652023c42901d900567cb858b1e6619b400a8f7a803b003415440018a6e098c04685ad045e15fc2ba800d00020d3413c827b11fe4a5a000c5ef1b82011c30585f10c1201c43bc860d1f2a15cc1318f330002088416482d7003a19342958f8e808f17fc0068573011a16b41178f6f132a588c000834d04f20b24146823b0551007621685370afe17bc333805d10b207fa002c00d1e662654b1181111f3a0004002801d04f60a1c7b0804702223e7442193a31df5011e0888f9d10863bec079853d1f1e00dc70b83b705ea1d5c7c984290f6603a40708f99079a193423780f11f290076006801d004f044402a834c803b52340888f9d000a003400e82a7075a08644c6851526763e3c4cc8429083e3e644b48f92803b3e449d1801c800b04440f1807d12c100064ca81111f3a03cc79982210a7a588c4c9800d0afe17bc2f885750afa01544ac8f61010a009c13d804701f602d4000807703de00147c983b3076a3e3c19b8f90800304447ce85f10bde14f46e0805f0cf63e7c46c86010002256c00240b5801a1c6c3cf80df224228dc14b8a5080ef18243038f6f034a3e52023c99501e6264cb118f330a7a08842bf81111f3a17bc2f885750afa009c13d800d00aa021477d8f6112b2011c91f8f91076a001405a80770c123dba002c59303d620243a787510eca00140fd4077866603cc0888f9d0be217bc6e080b51ede183430580771f2a017c15886130f3e448467840b585e219347cf888527463e3a03bc33301e604447ce85f10bde3704305805f0f3e44846644047801a04447ce8055010a3d842c98dc1067607ac0068297148624645ef8ab901be04e438f871b0e661e1c08586af0e9e00ccb224027801a04447ce8f3300aa021477d8f610b2625640f5948d054607c47c883ab03960eb40e18f6f00ee17a410b898d008e19ec013875103f6385c0198f8f0c9a012c2a94027876a1c2440483e707ca18240138973187901de1da81eb042e21e44c6804704ca19ec326803301fa080c3a887090e0e0f9c1f28077004e4bcc6144085811a16b47b0834d04f6210a02ac28702460a9c1d583ad00aa595c042408983ae2bba01dcb03011200ec0908c9d019e34943c880b4819f033c6bc8065024232743128b0300760c841ba917c82432c0c01d92df1a4a033c6bc86f3011219546b7813b065651941cc40cf9606022401d806500522e2408e80cf1a4a19546b7813b046a35cc269815909060cac1cc40cf960600a4044803b1d9e327405ac325074102266bb80b51a4a1bdc0448b8900ca2c0c66e811d073204e466d40b580764b7a044cd7716060cc46bb806500762c0c0148d790c3a4b7c69281d917da18ec66d403b822204846bc8029007604cc6928089267e033c2c58c03016a2502099cb03007604846bc8029171204443c68d7300ca135c08e83092b9221f47fd8d00807704846bc8029171204443c68d7302b2019426b8b03023a00ec76788d91a4a1a2c4ec83611a01048609981211a4904ce581830919b604e40ec86f327810486581803b00ca3b3c0448d7714fa04cc66d403b960600ec6928121171232740a48064807704845c48c9d061201940448a7d1606047c0148d790076012c0a9800319b604e4357872f195221cc3f38d73080a35ba0a9c1211712019408880291af22c0c64e803b0096189406785c3180505260148d790076012c0ec80650c4a0dd40328ca9005235cc6bc84d50199048664e812106e634941b38d0102220e043968d788243019464e812102e60ca2073c1d50d26039c1bd84271ddd04f6006844a826b04440068300822b095400f924b12f5043678a82fa821704e431e805f0c160c12004c261001103d6216808d03c608146068279045e0a1c62d800d150a030413f87770e46038c0eb802281e74cfc7cd40ed88ea0b02074c04b074501ae025806a81cb012c0de40e188b2239a03ec287024601f206cc177108d025604a82c080e74a7c03987550a221d82067cd77053a29f414b92df160631441848cdb03ae04e410394112a4e1e2a042c1c3010a073a065d33f2c450326b3080dc818b151c0e840a5803e003c44d82450551027e99f8074810f00341534075920e3e92039c2670d4a0382033c21f1eb9017601893d0807300e47d740458582008c08e80a0807b16d4011402d96360d8c56a40218db6044a006c00d0042189a006c089008a271402280f303ca022422480f5007a033c2c5946f0e02003427f86611076128c500802d1d5630cc0c581b4801b0114044803d10da03d4006858b03ca37ac17285231636) (ReplayFast.packedGroup 6 0x222497c93151abe0dac1ac85770ab25002048c1e502ae4cfc0008ca10222063401d8b8d196e0df43978735180e4b04390829718aa024496e808d1365053e05881e502ae4cfc0a7415780760ccc34181ec829f35b4650811f029e1cbc3c28ca1067e337c156817929de35c46bd84a302ae3dca0f6c18d03ae00ec1998d7b19be15f4a9441e5831a00ec17b8d2883b30764228407b8af601ea0eec1110d85074e168820e8393593435281c79e8628ec7ee410d821a07920dbd33f00010656450812c820f07b408382211ea2107c7a641838a663bda0adcfe70a6a42fa09dc24d0257095c00e40d98006021a058d33f0061027635182ef016100c60188f7d013a4dd47c5409d9e6204ac77c802f0b5a33e40188f7d1f1a04ec165815b100e1d443ab87530f6e1c5c40980d91f1258b40c18f5f1086496c13d8f87291a3dfc2aa83b91f060bfc04e8f80830716b467c80d92c5a04ec1658f8d02563be42a1828700020e5c352817d1f020a9434b413b80624c547be412b80624e8c7be40d9806251bc7be40b188ee06da018c3dd00623e2c06c85d104ae04ac1648f8d1f0e11cc1e18f3124ee1024058412b81b200c413b8f8a81b33e347c3847307861a6406c8ef9016204ac3d8880109da060c00040d98062160c7c54031878603641ee8f870b5a3cc44a48031000a11cc09d874681b30f747c384291e62341400082670d52065406c87471ebe0bac42f8004832b0f0c7be8f8d1a1e11e423982cb2aca3e1a09dc2eb000100c62d689c11df204ec01881950b1606b613c800300390656143808701d7000c2c54031840a3df401885411b760f2c3d687b524a21c640758f5f050e09b2075c269047e0d7c07580c1050a074c8c7413b8b5a270477c8f7d1e6200c4000813b25163e3209dc8170eb24a7c7c6413191d2000205fd5a3035901fe37c89a6804300847a54071804601c40eb80bf1a5e347499f81311a56072469a80151a6e34cc293857f2d12312406b85eb00fe0f6477683fd038a075407787bd19e632a43f98d312e020b0203fc071017e34bc68e81311a56075c69981c91a6a00542939689189217ac06b857f0e024cfc09d8fcf09fe141c11982c100fe166209dc071017e34bc68e81311a56075c69981c91a6a00542939689189217ac06b8cf714ea04ec0f082bd038e02940778ca9083104ee03880bf1a5e34740988d2b03ae34cc0e48d35002a149cb448c49267e075410280bf1a5e04ec0388ccb138a1904aa6819483ab07140318000839301c405f8d2f1d7a34ca0e1c71f0e361e1c9608222817f332c23f8071004627140eb813902a21cd439087c11042070c16481c902224cfc19d84a31fa23cec68e80711a664b1c00a852710ea15fc2fd80e307fa0ffc70b85db017e0ada0e4c02300e20f3c2518d1d1a6a196469941c3938a008c1608169066a047c1e783e30596128c014930b13a63e320b4c169191632442bf8c8b191a324400a8c950b6a17dc40f87bf0fe2323a0b4c31101f632440f88c8b158e02f62bd86f5017a209c42096a52bf902f63928739017902560588094821b074408681c9023a070c0a1857d054104360e88173066604bc0ea8347002a0772037c6fb07be2baca5688cd02d2540200ac01504ea0c5200ac10d02220a4c199933f11b21b0c471802900de0964a9f8a05003a005405282b304e200042ac835900c50ace73f813c80df0444037410d85260acc014810c85670a4c08888d911c61a1465783d285270a4c46c82b30fa22814001833485670a4c03742b18ec60282157d33f1f2d039e26d80e6806f10a401b408983b60222154d33f1fbd0a9e1388c74854709c45cc42a1863a407214fc69f092106060c082ae85330b341ad420d865608320dbc543251e06dc9b14277849a04f42e8823b05024cfc2c5811104ee021c14c85eb09fe14149ba83111cf248fc31a80b1192d0a66139808684770a6411d427384e639fa14cc5d126ea09dc140933f09463bb40888701265a093409e80872c3e33dc2b8830d19520a6214ec24d010d0a6631a83ec8527044413a405380a60ad2140c28102220a4c32294288527162c140c11104d74cfc445424d82224b7a11dc5d1022209aa07ac23b05020c8418780f48313062412642838b6a14c496b901084fb00a4a5f84ef0dfa54fc7fc840f0d0e4abc27f829f274652fc91583df10f60b0210bc28f010d00d614b8216804f0d5413e8034801b00340134055801a0152074c00d01d101ae006806a814b00340524281801a0c2a0e2c00d038909fe006834c84eb003416d40a7801a029a137c00d084509b600688b68027004c5bf426b801a1172132c00d0889057e006815e84c700342c34261801a0e6a12dc0131339020e009808284b300342f440ef801a03ba12ac00d1781022e009808a82db004c0b640d180260342129c00d109108ee006891a8463004c2b5422b801a4e2a10fc00d1bc5086e009830284330034191420b801a5212100c00d29a907fe0068a1c83f7003451141f7801a295a0f9c00d14bd07c60068a5083df003452941eb801a283a0f2c00d147d07760068a4483ab003451b41d1801a282a0e4c00d1485070e0068a388383003450941bb801a29320d6c00d148d066e0068a1a833300345134197801a29b20c6c00d14fd062e0068a16830f003453c4177801a29920bac00d14e1))) (q (q (ReplayFast.packedGroup 6 0x7ec056805901a2020c0cd84ab0d2a005a02cc0ad00221b940b3402583f61a641ba801106f207441b181c10026054c2ef80230b6a07841c786f12806009411881330d82048c32080170cfa031a012c1e106c60704a0181fb0bbe0de40e880230b6a0dd4008838f0de21a6465480170cfa01640a28133004a048a02cc1e1266a096c12382791046087409a401383c2058c92793f104860aec371805d28060a5402c952f0026208c13c405d81a6004c5af404783f61bc40d3807c80230044023806304810046033804702d2000c00580fb0022017496f83091f6233442c58fdd0c3a560c05e8ad280bb01a402381690006002c13b805d2b062204154405d801609dc0348067008e05a400180fb0af6017456983c12afa162c913405d80ce011c0b4800301f60174008406980ce011c0b4800301f600445548bbf1aa202f2033c04702d2000c0058cbf2af64cfc2c58cd11fb9018e0238169000603ec0088c9b00ca017619880bc808f00440058047197e1bcc567832b03b1011e02380110df2508c0d9800b00ba164408d405d808e004435987a510421be4b1481d91591011e1ce830c80230044001816903d6056426387a51042002c0f981490b6a58a40f74011802203ec0ac800b03e601742be84d129924b7caa0830901e61aa435395af20210046031805d01f6056400581f3008e00440fb406381f605642be805d01f605240ac800b03e616d496f83090bee207c40e8839105a1a744bb861d03ed011e0ac800b03e6049c02382830291017610c81eb02d203ec0ac8e070ee207ba029c42d2739011604680c10bbe3f6c13f8f3f045e4a3c96e87550eee4b043cc87231036038c923817b0715009632080c6802304bc32783d7002216d402240118022193cabd82a880231a6413b400f9e4a3ea423c8fdc80074b7c199806900060044007887309fe0d3c9d181e70e0a0094093826507bd009627f93a3027a4cfc0f38705001613dc157820b297e040c0a38f0d1376116c7d781cf097a23f2007c333267e003c0348011069e4e8c00181e70e0a002ca6484a31122014c12f81a504ca049cb7a89ef030626ea008c333001e01a4088870500c65324251866500224c5444b812f0226049c45d40118016532409e933f03ce1c140d18011087a10fc3e4861a802304444f98113078602e41e9859707a2017467b80110a2e146446584cf08be00940474063827a4cfc001811103ce1c1427f806700c60f4c2cb83d1019214bc3f1801105fa145c46388d70995019e27f8333001e000c08881e7262a52ac0978127031e21cc057885a80c713fc04f806880bb044473f827e801f008c99f833303ce1c1400580030002003c02280030016049c160811f194e325c6558ca50afe1354014cfcf003f13fc7ea400f801e01740a4816f010a061c1b4838106fe15fc03b80a100ce058c14b8879017d003e184800f194e338c6c9837f0272050c35782970e5e094462d400f82220c24007801f0afe3f6c09e8063052e035c2f585bb06ca00a479f40638afe075c0318ce5149e30da031c9a918be00e63528fdc80530b447ba401f829e335464b836902720e041bf8cfd0d5e02845fd8353052e1cbc11793391899003e7928f270afe335444389a90bd9002e01486fd001e134427784ff003e01bc04a809b07ea492c03180151c6a1af405586870d0a002c03f81f10c4e06247b5815e801700a400f80950dfa003c00586bd0d0a1a1c0558e3509de00e400a84ff07ea0bc403182c92496026c03780dd03e20624061810d01260ae206ec00f003e02ac04a802909fe140c04d801d010e09e41448043110502ae04a801f001e13bc37e80291c6a492c45d4063812a3fea005d2df001e007c98a86fd09de0254014800b2496026c27f8ffb1c6a000403188bb1105025600784ff050101be00784ff04ae01bc08883b080df003c00f825719a6257c37e80291ff638d4925818880734aa4987401f803e01bc088800f0a061bf401482f91ff61af4a9f86870d0a025401c8279247a04b201cc06f02221bf4007850309fe007c01c8ffb0d7a1a14a378cbd025a0844313403980de044400f800f09fe13bc28186fd005200e416080ab0e5a0be435e953f2656236ca5f80af87c2220a055c02900de007c0888ffb003a1bf435e86850d0e54fc17c8015022a09e404ad4bf105500e600f800f09de00e2037c2fb003d00e66428b00803f007c00a858a803f003c27f84ef003e32f41e8859707a6146400884651f85007e014801f027e003c15884ff050209f401c8281110500e600784ff267e00e200fc00f09fe0a0413e801f0cbe056c2cb82ff2165007e00784ff09de140c37e82c1003e037443980af04ca01bc2cb90b2803f003c27f89f52179003e361829d046a00a4361820f027a035c2ad8273002a4dd42e381dd25be1bf491f8cf70832003c00f95230ff602ac08e89010129083e00e81dd25bd04760da831a8157141c055407f8582008c050811d00e2018c5038d9102c2345403f41f1a5be0a5c13f8115822a0a5c19d41a1878a4682077c16509e207840d09703130a244c10d80ee83db4b7c00e41e5887216220c6c1990b6e07ea059c1570b0202ca0bcc27b010d055e583814f8122249cb7b80918162053c681811103ca055c99f809102c6049c0bc81f90522357cb5893a309fe21ea0bcc12703ce) (ReplayFast.packedGroup 6 0x18c01c8c27016603f414b8c71018231ec38f875d169a08b201cd33f00020cf4008838106d200e42bf89f71a2e08a45d386251cad00e60058277267e162c01c8fda803f4cfc000800b04ee162c0b58fdb003e00e400d401f82d64cfc008800b0b16007c0308b28803f162c99f805f00620cf4000816b0016005c008806300e22aec14b8ac32cfa007c40f82050eba27fc11640718022018630f8fdc80bf0c2496f8310809307a47be40338286090c3c140298ab2223a00fc5df2e2e4cc442c400f8942090c4644007800e007c2bf80710016055c2da81970de2003c0448ad71a3e04ac5f785731a42137c0148b7701263fcc56881930e3a311c67887cd048610cc200887300c100a6038800b000e007c2bf81571a42137c2da81970de2003c0448ad71a3e04ac5f7857300be0f0c38081e1267e00a4412884f0d1a17e462386d10bae035c355846d10e61f2410983708053065c044800b02ae0f0c391879d01be00cc071401f800e01c402f83c3001604ac014819702ae02245f785b5003e17dc5bb88250e461e7499f8d2101be038c26f8033811a10840d880c126ce311c69184f101de09dc03c4029800e01c402f800b078a00a4019801f1a8d00ce02f8071078a05d2014c05f00e20f140ba805f00e20f1407b933f001e017c03883c5000e00740438b7b00e20f1400582411a8e155c0eb96291fb6046476f8825047610ac21081b10f3a03bc9b38d40801f003c693807100be0f146a2400fa67e003a00fc5b507e1003e00386f517ee003c08b801f0016055c5778cdd2a7a1874690401f80be001c00f8241063602f40ba401f878a01c2007cbf70b163f3c5fb858b1e4a01d419880311e7e00cc09581111fb6150c19e82c904061d5c3d98029001e012400f400f8786162c007407597ee162c792807500522fdc2c584ff1faa11d4120407597ee162c7e7405f800e00a499f805f001601c4a37937500f6055c2da8fd080bf017c99f8029000e01f47d4857f00ea348203ed33f00be00a403a80f680f715fc7e7405fa67e00a498a8fa480534cfc0038071005201ec2bf83ff0f861efc392881f1296001c005805f01be10bcb14407b8016055c26f8d20805301c4003800b09fe3e9c9ba946f05c23f5c7ea83090b6a15fc0488b06800f002c6a7803b0052352c6998065078a137c99f807b09fe34cc0b88fa727464c540038f0701262df203dcfa526ea0b12014c0650016353c26a933f00f6162c5fb802880f72bdc99f800b1a9e135433e84a70e0201ec6a4931702962df40f08265044901ee99f800b1a9e13542518fcd010e01ec38084a70a061e2409e407b89464cfc297837080ef21ac043406f875a08da036c42f0139018e12b8063003901a617990df0021018e0df92df075a0eac031813b004a095c3138f3703c60a2c023806780b2017602e804e80c7095c075801c804b0094031813b12bd018e12b8766804b095c00e862700b20174147828d004a0eb41d5804f809e0654008405d807a01660fc95b2807b00f461684ff0521013630e80ba807b00f40b18c2c807b0ec4616803d00060ce2023c2890c4d00f601e8627051200f4313824b04520644025800b05f2087c129814711a60a9c1d68627026e0c24126808d05561b7c0aa804d0c6612542a883df033e15cc03285f7103e20943c38723060a037c0bb403d8452077c001824d122a500497e86e30c4e00f40b3933f00b20a5443b825d008d01664ab80d700da4af4020887b02bd011e0c882950936230a01ec04b11820042012c2df05f6004200dc00b1655005e0058199002e00f40e88297008e054a00bc023004a005c00d80ed01ce01f201ec00b033206340fd86f1003603b41c18025002e13749f3884d1042000c8088120804b00f40058199003603b401184e5004a07440c6838300b207ea01ec00b0332006c0768023004a30b40e8818d0ba202640ff800302421874830402583f6002c0cc802502a6006c076804700fa0dec01e404783f6000c09081b9035e048a01ec03d27110096012800b03310096023802480b301f413081a8808f062c00d80ed004613940fd85b506de4c1442688212c5207ea012d4ed0381006e02380030016006c00881990242187c01281fb031615ec6de81d125be0a5c184901b02a5011e0ff800b0332006c008807d06ea00943128047002e135407a8096808f13c400581990036016421a805c804b002c0cc867f038219f400b8127004a07fa00dc067004607ec00581990b6a01a4031870103fe016426f801b004a191c25181c1092e19fc18b8017109e2114023815d0f3a1e3c226834927ea18b4082822f080208c4094808a80d307ecb4d82970242048c0a9857d0bbe061440d890a80cf008c0fd81d10b72002c0cc801d2d364b7c0908123061218ec1d2861d03fd018e09081ff03f6008c2da801b0c3a557c425884d107220840fe818a80bb048400d81fb002208640c5807b0045016609980250382006c0f081fb0046137c18b884f0f3a5c0400b84f102ca062c5ba81a0804b007400d807d004a53b400b84d502c64fc433d869900260044312830d012d009600d81fb02a6177c011802525b6005a012c163049213c41518f0c803701f41b181c106f207441ba80110d3207ec0f080230b6a004c0a9802500b24cd4654801b0252005c06884ab0335016601181630492)) (q (ReplayFast.packedGroup 6 0xa699f80010592193c2d7964d005e4a3c3a98813267e59340e3801b07924b4a013c00505d6074a002c027000a053401380310021009e01393a30009009e164800528de4cfc0148627003a0e740f6811105e20eac1d69229018a00940db82030eaa1e640158055051e0a34027833f266a1cb47868385070e13dc013402b818a4cfc9148025007900a6164800528de4cfc12b8029073a0a5c126802b05e2003491480c5007b080c0db804d003616bc3aa817d1f7500ae014829704d900a699f802b05e20014a378111010e09e41228243051601dc0db81c7009a593400d85af105e01b41cb8f570052005c005815680530014a37933f28d23d540148fb88057021c00282fb28de4cfcb1a928510d5009e1ab81810d4a178a002c03d0b16009c01e802b002a009c01e8277002200140188081292a06b2018d33f063219341778f9e800b4cfc20582eb000900ae3248388804f018c164803105e2011404f8027002e2d7499f81110a9200ac3aa88190ea2494402d827b00ae3eb402f92710a22180c032801d00d651a419f8243047a3d8a035d33f1f45019699f82c900620bc4022809f004e005c5ae8fad00ae04442a4802b0eaa206402f92710c061a943cc805b073a0a5c030838702e60cfc616946904c640da013c0310666001c01e82f1008a027c1848573004e081403282550df222f2013c03d10da00c41998015267e04442a482c905e200ac3ab872b008a027c013805b000201ac0e2813c80d70b1c07c874d02e6049479040458062550401e4031807a03ac2c5886d003a05fc02d8015000e4cfc000803116360dec0098a98807b00f4012c13b004a4cfc14d403d80b64cfc022803d002201ac00e83ad036e01c4051828f13fd01c618c801080d700f402289ad00b5013699f806a807b0114088877d00b609ec99f82c905e200ac3a8925100e200741ce83ab075a0ccc00b804d00aa0a34147804f007a01245ae962b0466027a024d33f009101c6022933f02221df416482f10056016c14b80070eaa2064184833b00e201ccb15825500ca577c43987a315fe05049514073990a53b4a34407186760bc4088933f000221cc231962b00ca15fc7ee8f251fb639ec7e3404583da016c14b804500220146003933f063e00c2022c26b05f60b2402284ff267e014430b81b4808b13fc164933f008a58b44ca82e11c2e2d7491f8755002e3edc40c864f0471014627f933f008a58b417081b5033a11cca2380511f6e10ac9ce405b80b609b40888071021201cc04081cd04fd01ce02d826d010e072c0088073019501d699f963280e74cfc4ff40718c4e095c02d8011267e01c406c831901aa005c32688851f3d01c613680870396016c008933f01960ba4035ca351e49018699f8fad00ae0b5402fd33f1f55016e136825902220b2417880170c4e095c043839d0396162c0264057a67e3e3a026d33f0a9200ac3aa87991032009cb11964d0036071c1c3833f28d258ac5ae80730a1a58945ad40499dfa3eac11f8f62808b4cfc0244039815216c412d40238026008604380030042005c6294021801600e4010857d016a2b046378c3b0962075c0264021810e4b7c0108309001600e402284b10c3a008c32d8ac1107a16d464f4045801600e40118ac280731bd43778c6e8047002c01181bb24d230fa011c64f010e005c01092df02224cfc2c5803b0b6a3f6a010c0870006005c626401fa6e21e9c3ce874306f6138c33e80cd12ca11c49eb401b8392588a007c5070a0a006c007801129561294a72848f091a1bac05382150672437a00dc12f262a4cfc00884ff003e0444aa0804b0e221b0c000933f0035007e99f8011003e21b49ea8298803f4cfc00884bb00620c9c3c888608037055c1ba836900364de4003401b80f233f200cd2e70439003e2518701001e006c380800f0032215402d805703c2500c087882b00d1006ea228e370ce1003e33295410fc6008c332954102223bb438080030016045c283810f111e006c12c801d014a12841218289001e32a445d92e507aa008401c400f8a0e1f3c80681cf0e02000c005811710aa003c021801f098a00e608983ba804701ac02584a104b204ba010c701021e119c08892ff0042082200fc003021e3bb405292ff0b96096c01081d48037002c09794ab25f232a497383f6802f005c96f858b267e00e400b801b001604447ed801f052e06aa00fd33f002e006c2c581111fb6018c01c80230016007c07e85b502c1007e99f80170002006c2c581111fb6007c031803900460e74164800b00be3c24022806080bf3f6c04680df0e364b0403080c12562017c571406198e216d462e405f83ae5a244d486f119dd008e0708143164e075c14b92df18da0c246758139040e070c7ac80db011a003200dc0170072018c5e8857f02d60a5c96f8c6d01c20c240608ceb0272070c63d401780724cfc003801706560cec0184017800e05ac00b801b164e076c01185b510ae3f8a01cd33f007200c419d85810b164cfc01c803102223f6c7ee800b00c60004352826f052e01c402f806103ae033caa881ba80e3005c5728b290ede2b0a030c58100be04e4a9481510d961bd43978c6f019e4b04b53405f99da042c20a8c3e80730c2419692df000d007e99f858b0022007c2c08fdd00020bac79f401f803e4cfc02f8031067a000400580110b16) (q (ReplayFast.packedGroup 5 0x41140ab4025852e0034105803480270eb41d59007052e0a34147805c800b0014004812b00220c2400380132c9a009419d80150036071c0ab8f3f0afe33b459480cf29f204e4b4e872f0d921e1425183051b460aac302820d05f20a7c1ec804b262a115a012c0050026588c00e808702560c2419d80150036055c79f857f006633b455280cf04f253e404680b70e69004e00e808700120044146828f10d64e8c0128985067619ac00a82f903c2004c46d4025800a08140038309040248fcb5d803b2bbe1e8c3ae80050612089a00cc00517a23cfa004d33f1e7600160048111000900260048005800a01a2004c019003a0024013801106660024013858b0049009e164800f006100960088017000a010417c8009003a189c13d84ff00b2011c0214009803a002419980490021002600e8627000a4cfc00b8029004a51bc2c48131000a004417c8059073a002474a84e11cfe4a44b2e8127073a004400282f900b2002499f8e7f2496093a012c1b7004e0094014801700560134027402b80220074002802b00b20be2015c01d00520e7401e802a805300741d683ab0c4e0a341478067036e009c313828704f64cfc07f4019a67e0124008802f007219b427f8019038e59347ab802904e24e8c0fa803700e900a600884ff0cda4cfc7ab964d04ae16bc21780288033001417c84ff002a0ccc03b8217130a00fc074822b111e082c926816d1be2006201cc0490022001401c804500a5013699f964d00ea4e745ae8107085203a47ab804d01e211bc2898fc680a7005c2c58257009e00440028041a62a0be201cc0490022015413c80050082012402a803904f1011607282f8805f00bc0248011000a0104024802f0073004400281bd05f100be01c80490022095c13c8055008a0ccc12c801504860a2c01780530faa19a443684971d41014e008933f2c9a16bc03a842d005100be0038011000a0be408b802f055d0116008827904ae005c99f8df90a92080c3aa8799000a0cec14b8a03008a220c9ce404fa67e59342d7805300e900e6024804f002200e4002804180960be201cc04100220014105803905f1013e13c933f28de01547aa4049804e06da023d33f00f1002699f8df903c6152499f939d0406017c02b80091f5a1d54352879907160e1c0b9833f1c99010e164933f1bf21df40128203273a1d4403a925100aa012201ec01d28de06dc01283ab073a189c13d933f2c9a16bc00d8843251e07d43aa80470f3200f40214009800a4cfc7b1805f1ee2015c0048fac808b015402f8057267e01d47d686a51d1a07941648257073a01841c38173067e045201ec173071500be01983450d69) (ReplayFast.packedGroup 3 0x100060444075800480074b7c000c01d001200040018017001a02c2001c0030002002402840018012000400b80b125be3372000c00925be001c00480b1267e00040bc80150016003c016400b800e0e7c1958313002a1ad40058adf16362a6400f89c28013044400295410011003e0118010801b0b24193400ba9da0082002d33f002600140018016800b002c0ab80050592003c00282c90026006c0068c44801f003c0804013800a0b2419a400d83960a34147806e800b0044004933f000a0ccc00b802500c600640138297001a012c00982f8804b0044004933f000a0ccc00b806300320094013c4ff0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31609 : (runProg 6 (evenMask 217) (s31609,get4 s31609 0) p31609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h20 h44 h76 h82 h84 h88 h91 h94 h100 h102 h104 h106 h112 h120 h122
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s31609 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3746,(R Z6914 u82 82),(R u1 Z4 1)⟩,⟨(R u20 Z879 20),(R Z4722 u120 120),(R Z7814 u122 122),(R u20 Z879 20)⟩,⟨Z1871,(R Z5377 u100 100),Z1871,Z1871⟩,⟨(R u49 Z2917 49),Z6071,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4016 u102 102),(R Z7102 u44 44),(R u65 Z232 65)⟩,⟨(R Z1151 u24 24),(R (R Z4869 u102 102) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2211 u44 44),(R Z5523 u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3137 63),Z6455,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4276 u100 100),(R Z7249 u82 82),(R u1 Z423 1)⟩,⟨Z1362,(R (R Z5015 u76 76) u100 100),Z1362,Z1362⟩,⟨(R u112 (R u104 Z2494 104) 112),(R (R Z5669 u100 100) u120 120),(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z6723 u4 4),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z690,Z4470,Z7646,Z690⟩,⟨Z1519,(R (R Z5148 u100 100) u102 102),Z1519,Z1519⟩,⟨(R u20 Z2667 20),(R (R Z5796 u102 102) u106 106),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3560,(R Z6821 u4 4),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,Z6972,(R u65 Z29 65)⟩,⟨(R u20 Z974 20),(R Z4746 u76 76),Z7849,(R u20 Z974 20)⟩,⟨Z1931,(R Z5409 u120 120),Z1931,Z1931⟩,⟨Z2979,Z6135,Z2979,Z2979⟩⟩,⟨⟨Z272,(R Z4066 u76 76),(R Z7132 u44 44),Z272⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R Z4912 u76 76) u102 102),(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨(R Z2241 u111 111),(R Z5550 u100 100),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3190,(R (R Z6530 u94 94) u122 122),Z3190,Z3190⟩⟩,⟨⟨Z478,(R Z4318 u91 91),(R (R Z7291 u82 82) u122 122),Z478⟩,⟨Z1406,(R (R (R Z5039 u76 76) u106 106) u120 120),Z1406,Z1406⟩,⟨(R u113 Z2531 113),(R (R Z5710 u100 100) u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,(R (R Z6743 u4 4) u44 44),Z3395,Z3395⟩⟩,⟨⟨(R Z721 u94 94),(R Z4517 u102 102),(R Z7693 u94 94),(R Z721 u94 94)⟩,⟨(R Z1627 u24 24),(R Z5177 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2733 113),(R (R Z5851 u106 106) u120 120),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3615,(R Z6840 u4 4),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R Z7000 u122 122),(R u65 Z68 65)⟩,⟨Z1048,(R Z4796 u120 120),Z1048,Z1048⟩,⟨(R u104 Z2009 104),(R Z5445 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3037 63),(R Z6195 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4114 u76 76),(R (R Z7166 u44 44) u122 122),(R u15 Z308 15)⟩,⟨(R Z1283 u91 91),(R (R Z4963 u76 76) u120 120),(R Z1283 u91 91),(R Z1283 u91 91)⟩,⟨Z2339,Z5586,Z2339,Z2339⟩,⟨(R Z3227 u94 94),Z6587,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z531 15),Z4374,(R Z7387 u122 122),(R u15 Z531 15)⟩,⟨Z1452,Z5086,Z1452,Z1452⟩,⟨(R u49 Z2547 49),(R Z5733 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3455,(R (R Z6762 u4 4) u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z745 79),(R Z4572 u100 100),Z7737,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5331 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2777,(R (R Z5985 u4 4) u94 94),Z2777,Z2777⟩,⟨Z3656,(R Z6861 u4 4),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z3922 u91 91),(R Z7036 u122 122),(R (R Z188 u76 76) u84 84)⟩,⟨Z1085,(R Z4827 u91 91),Z1085,Z1085⟩,⟨(R Z2131 u106 106),(R Z5481 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3105,Z6279,Z3105,Z3105⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4156 u102 102),(R (R Z7216 u82 82) u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1301,(R (R (R Z4988 u76 76) u91 91) u120 120),Z1301,Z1301⟩,⟨Z2366,(R (R (R Z5618 u91 91) u102 102) u106 106),Z2366,Z2366⟩,⟨(R u127 Z3253 127),(R Z6679 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4424 u91 91),(R (R Z7587 u94 94) u122 122),(R u79 Z646 79)⟩,⟨Z1503,(R (R Z5117 u91 91) u100 100),Z1503,Z1503⟩,⟨(R u113 Z2622 113),(R (R Z5761 u100 100) u106 106),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3517,(R (R Z6782 u4 4) u94 94),Z3517,Z3517⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4648,Z7764,(R u112 (R u79 Z788 79) 112)⟩,⟨Z1783,(R Z5351 u91 91),Z1783,Z1783⟩,⟨(R u63 Z2826 63),(R (R Z6027 u4 4) u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3706,Z6885,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3765,(R Z6921 u94 94),(R u1 Z12 1)⟩,⟨(R u20 Z923 20),(R Z4733 u76 76),(R Z7835 u44 44),(R u20 Z923 20)⟩,⟨Z1892,(R Z5382 u102 102),Z1892,Z1892⟩,⟨(R u49 Z2927 49),(R Z6083 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4030,Z7112,(R u65 Z239 65)⟩,⟨(R u88 Z1158 88),(R Z4875 u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2218,Z5531,Z2218,Z2218⟩,⟨(R u127 Z3153 127),Z6479,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4284,(R Z7255 u82 82),(R u65 Z440 65)⟩,⟨Z1394,(R (R Z5021 u76 76) u102 102),Z1394,Z1394⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z5675 u102 102),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3318,(R Z6728 u4 4),Z3318,Z3318⟩⟩,⟨⟨Z694,Z4482,Z7663,Z694⟩,⟨Z1525,(R (R Z5154 u100 100) u120 120),Z1525,Z1525⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z5804 u102 102) u120 120),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3577,(R Z6826 u4 4),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3842,Z6980,(R u65 Z34 65)⟩,⟨(R (R u20 Z992 20) u24 24),Z4752,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1941,(R Z5418 u91 91),Z1941,Z1941⟩,⟨Z2987,(R Z6151 u44 44),Z2987,Z2987⟩⟩,⟨⟨Z284,(R Z4080 u76 76),Z7137,Z284⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u120 120),(R Z4938 u76 76),(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R u88 (R Z1234 u84 84) 88) u120 120)⟩,⟨Z2300,(R Z5557 u102 102),Z2300,Z2300⟩,⟨Z3197,Z6547,Z3197,Z3197⟩⟩,⟨⟨Z502,Z4328,Z7304,Z502⟩,⟨Z1410,(R (R Z5055 u76 76) u120 120),Z1410,Z1410⟩,⟨(R u113 Z2535 113),(R Z5716 u100 100),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,(R (R Z6747 u4 4) u122 122),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z727 15),Z4524,(R (R Z7711 u94 94) u122 122),(R u15 Z727 15)⟩,⟨(R Z1631 u24 24),Z5192,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2744 113),(R Z5955 u4 4),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3619,(R Z6845 u4 4),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,Z7014,(R u1 Z100 1)⟩,⟨Z1058,(R Z4806 u106 106),Z1058,Z1058⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z5455 u102 102),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u127 Z3056 127),(R Z6203 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4128,Z7170,(R u79 Z331 79)⟩,⟨Z1288,(R (R Z4969 u76 76) u100 100),Z1288,Z1288⟩,⟨(R Z2343 u111 111),(R (R Z5598 u91 91) u100 100),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3233 63),(R Z6611 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z586 u4 4),(R Z4388 u102 102),(R Z7441 u94 94),(R Z586 u4 4)⟩,⟨Z1471,(R Z5095 u106 106),Z1471,Z1471⟩,⟨(R u49 Z2551 49),(R Z5740 u120 120),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3463,(R Z6767 u4 4),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4596 u102 102) u106 106),Z7745,(R u79 Z751 79)⟩,⟨Z1730,Z5335,Z1730,Z1730⟩,⟨Z2797,(R Z5994 u4 4),Z2797,Z2797⟩,⟨Z3668,(R Z6872 u4 4),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3978,(R Z7043 u82 82),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1095,(R Z4840 u102 102),Z1095,Z1095⟩,⟨Z2142,(R Z5492 u106 106),Z2142,Z2142⟩,⟨Z3115,(R Z6306 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4178 u120 120),(R (R Z7226 u82 82) u122 122),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1305,(R (R Z4993 u76 76) u102 102),Z1305,Z1305⟩,⟨(R Z2370 u48 48),(R (R Z5637 u91 91) u106 106),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3259 127),Z6691,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4434 u91 91) u102 102),(R Z7611 u122 122),(R u79 Z657 79)⟩,⟨Z1507,Z5127,Z1507,Z1507⟩,⟨(R u113 Z2633 113),(R (R (R Z5771 u100 100) u106 106) u120 120),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3528,(R Z6790 u4 4),Z3528,Z3528⟩⟩,⟨⟨Z811,(R (R Z4662 u106 106) u120 120),(R Z7768 u122 122),Z811⟩,⟨Z1791,(R Z5356 u106 106),Z1791,Z1791⟩,⟨(R u127 Z2850 127),(R Z6035 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3718,Z6897,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R Z6935 u94 94),(R u65 Z21 65)⟩,⟨Z935,(R (R Z4738 u76 76) u91 91),(R Z7839 u122 122),Z935⟩,⟨Z1897,(R Z5389 u102 102),Z1897,Z1897⟩,⟨(R u113 Z2953 113),Z6094,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z261,Z4042,(R Z7118 u94 94),Z261⟩,⟨Z1167,(R Z4901 u120 120),Z1167,Z1167⟩,⟨Z2225,(R Z5539 u120 120),Z2225,Z2225⟩,⟨(R u127 Z3164 127),(R Z6495 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4296,(R (R Z7278 u44 44) u82 82),(R u65 Z449 65)⟩,⟨Z1398,(R (R (R Z5026 u76 76) u102 102) u120 120),Z1398,Z1398⟩,⟨(R u49 Z2518 49),(R (R Z5690 u106 106) u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,(R Z6732 u4 4),Z3327,Z3327⟩⟩,⟨⟨Z706,Z4496,Z7682,Z706⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5158 u102 102) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2706 49),(R (R Z5814 u102 102) u120 120),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3591,(R (R Z6830 u4 4) u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3849,(R Z6990 u94 94),(R u1 Z42 1)⟩,⟨Z1025,(R Z4759 u102 102),Z1025,Z1025⟩,⟨(R Z1945 u40 40),(R Z5424 u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2991,(R Z6174 u82 82),Z2991,Z2991⟩⟩,⟨⟨(R Z295 u102 102),(R Z4090 u76 76),Z7148,(R Z295 u102 102)⟩,⟨Z1248,(R (R Z4943 u76 76) u102 102),Z1248,Z1248⟩,⟨Z2318,(R (R Z5569 u106 106) u120 120),Z2318,Z2318⟩,⟨Z3201,Z6558,Z3201,Z3201⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4342 u106 106),(R Z7331 u122 122),(R (R Z509 u76 76) u106 106)⟩,⟨(R u20 Z1414 20),(R Z5075 u91 91),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2539 113),(R Z5720 u102 102),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3433,(R (R Z6752 u4 4) u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z732 15),(R Z4542 u120 120),(R (R (R Z7726 u44 44) u94 94) u122 122),(R u15 Z732 15)⟩,⟨Z1659,(R Z5318 u102 102),Z1659,Z1659⟩,⟨Z2762,(R (R Z5963 u4 4) u82 82),Z2762,Z2762⟩,⟨Z3637,(R Z6852 u4 4),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R Z7028 u44 44),(R u65 Z117 65)⟩,⟨Z1072,Z4815,Z1072,Z1072⟩,⟨Z2089,(R (R Z5470 u100 100) u120 120),Z2089,Z2089⟩,⟨Z3082,(R Z6218 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z341 79),(R Z4138 u91 91),(R (R Z7177 u82 82) u94 94),(R u79 Z341 79)⟩,⟨Z1293,(R Z4977 u76 76),Z1293,Z1293⟩,⟨Z2348,(R Z5606 u91 91),Z2348,Z2348⟩,⟨(R u63 Z3238 63),(R Z6655 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4410 u120 120),(R Z7485 u122 122),(R (R Z590 u4 4) u44 44)⟩,⟨Z1493,Z5103,Z1493,Z1493⟩,⟨(R (R Z2593 u82 82) u122 122),Z5752,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3488,(R Z6771 u4 4),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4612 u102 102) u120 120),Z7756,(R u15 Z759 15)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5340 u91 91),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z6007 u4 4),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,⟨Z3682,(R (R Z6876 u4 4) u44 44),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3990,(R Z7050 u82 82),(R u1 Z200 1)⟩,⟨(R u88 Z1105 88),(R Z4852 u106 106),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2146,Z5508,Z2146,Z2146⟩,⟨(R Z3119 u122 122),(R Z6331 u44 44),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u104 Z394 104),Z4254,(R (R Z7237 u82 82) u122 122),(R u104 Z394 104)⟩,⟨Z1317,(R (R Z5003 u76 76) u102 102),Z1317,Z1317⟩,⟨(R u112 Z2378 112),(R Z5653 u100 100),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3266 63),(R Z6713 u4 4),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z669,(R Z4450 u91 91),(R Z7633 u94 94),Z669⟩,⟨Z1511,(R Z5135 u120 120),Z1511,Z1511⟩,⟨Z2645,(R Z5778 u100 100),Z2645,Z2645⟩,⟨Z3538,(R Z6808 u4 4),Z3538,Z3538⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4672 u106 106),(R Z7793 u122 122),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5364 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2870,Z6054,Z2870,Z2870⟩,⟨Z3724,(R Z6901 u82 82),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R Z6960 u94 94),(R u65 Z25 65)⟩,⟨(R (R Z965 u84 84) u91 91),(R (R Z4742 u76 76) u102 102),(R (R Z7845 u44 44) u122 122),(R (R Z965 u84 84) u91 91)⟩,⟨(R Z1922 u102 102),(R (R Z5400 u106 106) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2961 u122 122),(R Z6103 u82 82),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z267,(R Z4058 u76 76),(R Z7126 u94 94),Z267⟩,⟨(R u88 Z1211 88),(R (R Z4908 u76 76) u91 91),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R Z2236 u111 111),(R Z5543 u100 100),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3177,(R Z6518 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z470,Z4307,(R (R Z7285 u44 44) u82 82),Z470⟩,⟨(R u20 Z1402 20),(R Z5030 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2527 113),(R Z5706 u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3380,(R (R Z6737 u4 4) u94 94),Z3380,Z3380⟩⟩,⟨⟨Z715,Z4510,(R Z7687 u122 122),Z715⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5165 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2719 49),(R (R Z5840 u106 106) u120 120),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3602,(R (R Z6835 u4 4) u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R Z6996 u44 44),(R u65 Z62 65)⟩,⟨Z1038,(R Z4786 u91 91),Z1038,Z1038⟩,⟨(R Z2002 u40 40),(R (R Z5436 u91 91) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3024 63),(R Z6187 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4100 u76 76),(R Z7162 u122 122),(R Z299 u102 102)⟩,⟨Z1260,(R Z4950 u76 76),Z1260,Z1260⟩,⟨Z2329,Z5579,Z2329,Z2329⟩,⟨Z3217,(R Z6566 u122 122),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z518 15),Z4362,(R Z7351 u94 94),(R u15 Z518 15)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),Z5080,(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨(R u49 Z2543 49),(R Z5725 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3439,(R (R Z6756 u4 4) u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4556 u100 100) u102 102),(R (R Z7731 u94 94) u122 122),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5325,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2769,(R Z5978 u4 4),Z2769,Z2769⟩,⟨Z3649,(R Z6857 u4 4),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,Z7032,(R u65 Z128 65)⟩,⟨Z1081,Z4821,Z1081,Z1081⟩,⟨Z2107,(R (R Z5474 u102 102) u106 106),Z2107,Z2107⟩,⟨(R Z3094 u44 44),(R Z6227 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z353,(R Z4150 u100 100),(R (R Z7197 u44 44) u82 82),Z353⟩,⟨Z1297,(R (R (R Z4981 u76 76) u91 91) u100 100),Z1297,Z1297⟩,⟨Z2356,(R (R Z5611 u91 91) u100 100),Z2356,Z2356⟩,⟨(R u127 Z3248 127),(R Z6670 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4418,(R Z7580 u94 94),(R u15 Z622 15)⟩,⟨(R Z1497 u94 94),(R Z5108 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2607 49),(R (R Z5756 u100 100) u102 102),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3496,(R Z6776 u4 4),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z764 15),Z4628,(R Z7760 u44 44),(R u15 Z764 15)⟩,⟨Z1765,(R Z5344 u91 91),Z1765,Z1765⟩,⟨(R u63 Z2808 63),(R Z6019 u4 4),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3688,(R (R Z6880 u4 4) u122 122),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4006,Z7062,(R u65 Z221 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4859 u100 100) u102 102),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2156,(R (R Z5514 u91 91) u106 106),Z2156,Z2156⟩,⟨(R Z3123 u122 122),(R Z6430 u44 44),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z406,Z4266,(R (R Z7244 u82 82) u94 94),Z406⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z5010 u76 76),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5661,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),(R Z6719 u4 4),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z680,(R Z4462 u91 91),(R Z7639 u94 94),Z680⟩,⟨Z1515,(R Z5139 u102 102),Z1515,Z1515⟩,⟨(R u20 Z2660 20),(R (R Z5787 u100 100) u120 120),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3543,(R (R Z6817 u4 4) u122 122),Z3543,Z3543⟩⟩,⟨⟨(R u20 Z875 20),(R Z4698 u120 120),(R Z7810 u44 44),(R u20 Z875 20)⟩,⟨Z1821,Z5372,Z1821,Z1821⟩,⟨(R (R Z2883 u24 24) u40 40),Z6062,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3739,(R Z6907 u82 82),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3749,(R Z6915 u82 82),(R u1 Z5 1)⟩,⟨Z889,(R Z4726 u120 120),(R Z7816 u122 122),Z889⟩,⟨Z1873,(R (R Z5379 u100 100) u120 120),Z1873,Z1873⟩,⟨(R u49 Z2920 49),Z6078,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4020,(R Z7106 u122 122),(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),(R Z4871 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2212 u44 44),(R Z5525 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3140 63),Z6463,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4278 u102 102),(R (R Z7252 u44 44) u82 82),(R u1 Z426 1)⟩,⟨Z1363,(R (R (R Z5018 u76 76) u100 100) u120 120),Z1363,Z1363⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z5671 u100 100),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨(R u127 Z3297 127),(R Z6725 u4 4),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z691,Z4472,Z7648,Z691⟩,⟨Z1520,(R Z5149 u100 100),Z1520,Z1520⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z5797 u102 102) u106 106),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3561,(R Z6823 u4 4),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,Z6974,(R u65 Z30 65)⟩,⟨(R u20 Z979 20),(R (R Z4748 u76 76) u120 120),(R Z7850 u122 122),(R u20 Z979 20)⟩,⟨Z1932,(R Z5415 u120 120),Z1932,Z1932⟩,⟨Z2981,Z6139,Z2981,Z2981⟩⟩,⟨⟨Z273,(R (R Z4070 u76 76) u91 91),Z7133,Z273⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R Z4914 u76 76) u106 106),(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨(R u112 Z2274 112),(R (R Z5552 u102 102) u106 106),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3194,Z6535,Z3194,Z3194⟩⟩,⟨⟨Z483,Z4322,(R (R Z7292 u82 82) u122 122),Z483⟩,⟨Z1407,(R (R Z5040 u76 76) u106 106),Z1407,Z1407⟩,⟨(R u113 Z2532 113),(R Z5712 u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,(R Z6744 u4 4),Z3397,Z3397⟩⟩,⟨⟨(R Z722 u94 94),(R Z4518 u102 102),(R Z7694 u94 94),(R Z722 u94 94)⟩,⟨(R Z1628 u24 24),Z5186,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2738 113),(R Z5861 u120 120),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3616,(R Z6842 u4 4),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R Z7011 u44 44),(R u65 Z70 65)⟩,⟨Z1051,Z4797,Z1051,Z1051⟩,⟨(R u104 Z2010 104),(R Z5447 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3045 127),(R Z6198 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4116 u76 76),Z7167,(R u15 Z309 15)⟩,⟨(R Z1285 u91 91),(R Z4965 u76 76),(R Z1285 u91 91),(R Z1285 u91 91)⟩,⟨Z2340,(R Z5587 u91 91),Z2340,Z2340⟩,⟨(R (R Z3228 u94 94) u122 122),Z6595,(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z551 79),Z4378,(R Z7394 u122 122),(R u79 Z551 79)⟩,⟨Z1455,Z5087,Z1455,Z1455⟩,⟨(R u49 Z2548 49),(R (R Z5735 u106 106) u120 120),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3456,(R (R (R Z6763 u4 4) u82 82) u122 122),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4580 u100 100) u120 120),Z7742,(R u79 Z747 79)⟩,⟨Z1712,Z5332,Z1712,Z1712⟩,⟨Z2778,(R (R Z5986 u4 4) u94 94),Z2778,Z2778⟩,⟨Z3660,(R (R Z6869 u4 4) u44 44),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3930,(R Z7040 u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨Z1086,(R (R Z4829 u91 91) u102 102),Z1086,Z1086⟩,⟨(R Z2133 u106 106),(R Z5488 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3106,Z6283,Z3106,Z3106⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z4160,(R Z7217 u82 82),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1302,(R (R Z4989 u76 76) u91 91),Z1302,Z1302⟩,⟨Z2367,(R (R (R Z5622 u91 91) u102 102) u120 120),Z2367,Z2367⟩,⟨(R u127 Z3254 127),(R Z6682 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4426 u91 91),Z7594,(R u79 Z647 79)⟩,⟨Z1504,(R (R Z5118 u91 91) u102 102),Z1504,Z1504⟩,⟨(R u113 Z2623 113),(R (R Z5765 u100 100) u120 120),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3521,(R Z6783 u4 4),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z792 79),(R Z4652 u106 106),(R Z7765 u122 122),(R u79 Z792 79)⟩,⟨Z1786,Z5352,Z1786,Z1786⟩,⟨(R u127 Z2846 127),Z6030,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3708,Z6891,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3771,Z6922,(R u1 Z18 1)⟩,⟨(R u20 Z925 20),(R Z4735 u76 76),(R (R Z7836 u44 44) u122 122),(R u20 Z925 20)⟩,⟨Z1893,(R (R Z5383 u102 102) u106 106),Z1893,Z1893⟩,⟨(R u49 Z2930 49),Z6087,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z244,Z4032,Z7114,Z244⟩,⟨(R u88 Z1159 88),(R Z4884 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2219,(R Z5532 u100 100),Z2219,Z2219⟩,⟨(R u127 Z3154 127),Z6482,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4288 u106 106),(R (R Z7256 u82 82) u122 122),(R u65 Z441 65)⟩,⟨Z1395,(R (R (R Z5022 u76 76) u102 102) u106 106),Z1395,Z1395⟩,⟨(R u49 Z2510 49),(R (R Z5677 u102 102) u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R Z6729 u4 4),Z3324,Z3324⟩⟩,⟨⟨Z695,Z4484,Z7665,Z695⟩,⟨Z1526,(R Z5155 u100 100),Z1526,Z1526⟩,⟨(R (R (R Z2698 u84 84) u100 100) u120 120),(R Z5806 u102 102),(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R (R Z2698 u84 84) u100 100) u120 120)⟩,⟨Z3578,(R Z6827 u4 4),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z35,Z3845,(R (R Z6987 u44 44) u94 94),Z35⟩,⟨(R (R u20 (R Z995 u4 4) 20) u24 24),Z4754,(R (R u20 (R Z995 u4 4) 20) u24 24),(R (R u20 (R Z995 u4 4) 20) u24 24)⟩,⟨Z1942,Z5419,Z1942,Z1942⟩,⟨Z2988,Z6155,Z2988,Z2988⟩⟩,⟨⟨Z287,(R (R Z4084 u76 76) u100 100),Z7139,Z287⟩,⟨Z1235,(R (R Z4939 u76 76) u91 91),Z1235,Z1235⟩,⟨Z2312,(R Z5558 u102 102),Z2312,Z2312⟩,⟨Z3198,(R Z6550 u44 44),Z3198,Z3198⟩⟩,⟨⟨(R Z506 u76 76),(R Z4332 u100 100),(R Z7321 u94 94),(R Z506 u76 76)⟩,⟨(R u20 Z1411 20),(R Z5056 u76 76),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2536 113),(R Z5717 u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,(R (R Z6748 u4 4) u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z728 15),(R Z4528 u106 106),(R (R Z7722 u94 94) u122 122),(R u15 Z728 15)⟩,⟨(R u88 Z1649 88),Z5313,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2745 113),(R Z5958 u4 4),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3620,(R Z6846 u4 4),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R Z7022 u44 44),(R u1 Z104 1)⟩,⟨Z1064,(R Z4810 u120 120),Z1064,Z1064⟩,⟨(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R Z5457 u106 106),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120)⟩,⟨(R u127 Z3061 127),(R Z6210 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4130,(R Z7171 u122 122),(R u79 Z334 79)⟩,⟨Z1289,(R (R Z4970 u76 76) u102 102),Z1289,Z1289⟩,⟨(R Z2344 u111 111),(R (R Z5599 u91 91) u102 102),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3234 63),Z6615,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4392,(R Z7442 u94 94),(R (R Z587 u4 4) u44 44)⟩,⟨Z1490,(R Z5099 u120 120),Z1490,Z1490⟩,⟨(R u113 Z2568 113),(R Z5744 u120 120),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3464,(R (R Z6768 u4 4) u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z752 79),(R Z4600 u102 102),Z7746,(R u79 Z752 79)⟩,⟨Z1735,(R Z5337 u120 120),Z1735,Z1735⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z5998 u4 4),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3670,(R (R Z6873 u4 4) u122 122),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3980,(R Z7047 u82 82),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1096,(R Z4842 u106 106),Z1096,Z1096⟩,⟨Z2143,(R Z5493 u106 106),Z2143,Z2143⟩,⟨Z3116,(R Z6307 u94 94),Z3116,Z3116⟩⟩,⟨⟨(R u88 Z391 88),(R Z4180 u120 120),(R (R Z7227 u82 82) u94 94),(R u88 Z391 88)⟩,⟨Z1306,(R (R Z4995 u76 76) u106 106),Z1306,Z1306⟩,⟨(R Z2371 u48 48),(R (R Z5650 u91 91) u120 120),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6695,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4436 u91 91) u102 102),Z7619,(R u79 Z658 79)⟩,⟨Z1508,(R Z5128 u100 100),Z1508,Z1508⟩,⟨(R u113 Z2634 113),(R (R Z5772 u100 100) u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3530,(R Z6791 u4 4),Z3530,Z3530⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4663 u106 106) u120 120),Z7772,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1808,(R Z5360 u120 120),Z1808,Z1808⟩,⟨(R u127 Z2852 127),Z6042,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3719,Z6898,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R Z6941 u44 44),(R u65 Z22 65)⟩,⟨Z937,(R Z4739 u76 76),(R Z7841 u122 122),Z937⟩,⟨(R Z1918 u102 102),(R Z5390 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2955 113),Z6095,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z262,Z4046,(R (R Z7123 u44 44) u94 94),Z262⟩,⟨Z1171,(R Z4902 u120 120),Z1171,Z1171⟩,⟨Z2229,Z5540,Z2229,Z2229⟩,⟨(R u127 Z3165 127),(R Z6503 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4302 u120 120),(R Z7279 u82 82),(R u65 Z450 65)⟩,⟨(R u20 Z1399 20),(R (R Z5027 u76 76) u102 102),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2524 49),(R Z5692 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,(R Z6733 u4 4),Z3372,Z3372⟩⟩,⟨⟨Z708,(R Z4502 u120 120),Z7683,Z708⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5162 u102 102) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2707 49),(R (R Z5815 u102 102) u120 120),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3593,(R (R Z6831 u4 4) u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R (R Z6991 u94 94) u122 122),(R u1 Z43 1)⟩,⟨Z1031,(R Z4761 u106 106),Z1031,Z1031⟩,⟨(R Z1948 u40 40),Z5429,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z3018,(R Z6175 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z296 u102 102),(R Z4092 u76 76),(R Z7158 u44 44),(R Z296 u102 102)⟩,⟨Z1254,(R Z4944 u76 76),Z1254,Z1254⟩,⟨Z2319,(R Z5570 u106 106),Z2319,Z2319⟩,⟨Z3202,Z6559,Z3202,Z3202⟩⟩,⟨⟨(R Z510 u106 106),(R Z4344 u106 106),(R Z7332 u94 94),(R Z510 u106 106)⟩,⟨Z1433,Z5077,Z1433,Z1433⟩,⟨(R u113 Z2540 113),(R (R Z5722 u102 102) u120 120),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3434,(R (R (R Z6753 u4 4) u82 82) u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z735 15),(R Z4544 u120 120),(R Z7728 u94 94),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5319,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2765,(R Z5966 u4 4),Z2765,Z2765⟩,⟨Z3639,(R Z6853 u4 4),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R Z7029 u44 44),(R u65 Z118 65)⟩,⟨Z1074,(R Z4816 u100 100),Z1074,Z1074⟩,⟨Z2090,(R Z5471 u100 100),Z2090,Z2090⟩,⟨Z3086,(R Z6219 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z343 79),(R Z4140 u91 91),(R Z7185 u82 82),(R u79 Z343 79)⟩,⟨Z1294,(R Z4978 u76 76),Z1294,Z1294⟩,⟨Z2353,(R Z5607 u91 91),Z2353,Z2353⟩,⟨(R u63 Z3241 63),Z6658,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R Z4412 u120 120),(R Z7567 u94 94),(R (R Z591 u4 4) u44 44)⟩,⟨(R Z1494 u94 94),Z5104,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2594,(R (R Z5753 u100 100) u102 102),Z2594,Z2594⟩,⟨Z3491,(R Z6773 u4 4),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z760 15),(R Z4616 u102 102),Z7757,(R u15 Z760 15)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5341 u91 91),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R Z2804 u102 102),(R (R Z6011 u4 4) u44 44),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3683,(R (R (R Z6877 u4 4) u44 44) u122 122),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3994,(R (R Z7052 u82 82) u122 122),(R u1 Z201 1)⟩,⟨(R u88 Z1106 88),(R Z4856 u120 120),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2153,(R Z5509 u91 91),Z2153,Z2153⟩,⟨(R Z3120 u122 122),Z6335,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4258,(R (R Z7238 u82 82) u94 94),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R Z5004 u76 76),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨Z2384,(R Z5654 u102 102),Z2384,Z2384⟩,⟨(R u63 Z3268 63),(R (R Z6714 u4 4) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z671,(R Z4452 u91 91),(R Z7635 u94 94),Z671⟩,⟨Z1512,Z5136,Z1512,Z1512⟩,⟨Z2647,(R (R Z5780 u100 100) u120 120),Z2647,Z2647⟩,⟨Z3539,(R (R Z6813 u4 4) u44 44),Z3539,Z3539⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4676,(R Z7803 u44 44),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1813 u100 100),(R Z5366 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2880 u40 40),Z6055,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3733,(R Z6902 u82 82),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R Z6966 u44 44),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R Z4743 u76 76),(R Z7846 u44 44),(R Z966 u84 84)⟩,⟨Z1923,(R Z5401 u106 106),Z1923,Z1923⟩,⟨Z2968,(R Z6126 u94 94),Z2968,Z2968⟩⟩,⟨⟨Z268,(R Z4060 u76 76),(R (R Z7127 u94 94) u122 122),Z268⟩,⟨(R u88 Z1216 88),(R Z4909 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2237 u111 111),(R (R Z5544 u100 100) u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3182,(R Z6519 u94 94),Z3182,Z3182⟩⟩,⟨⟨Z471,Z4310,(R (R (R Z7286 u44 44) u82 82) u122 122),Z471⟩,⟨(R u20 Z1403 20),(R Z5034 u76 76),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2528 113),Z5707,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3392,(R Z6738 u4 4),Z3392,Z3392⟩⟩,⟨⟨(R Z718 u94 94),Z4512,(R Z7689 u94 94),(R Z718 u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5173 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2727 113),(R (R Z5844 u106 106) u120 120),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3604,(R (R Z6836 u4 4) u94 94),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,Z6997,(R u65 Z63 65)⟩,⟨Z1044,(R Z4789 u100 100),Z1044,Z1044⟩,⟨(R u104 Z2004 104),(R (R Z5440 u91 91) u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3025 63),(R (R Z6190 u82 82) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z300,(R Z4104 u76 76),(R Z7163 u44 44),Z300⟩,⟨Z1267,(R Z4951 u76 76),Z1267,Z1267⟩,⟨Z2330,Z5580,Z2330,Z2330⟩,⟨(R Z3224 u122 122),Z6579,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u15 Z519 15),Z4366,Z7356,(R u15 Z519 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5081 u106 106),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u49 Z2544 49),Z5726,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,(R (R (R Z6759 u4 4) u44 44) u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z742 79),(R Z4560 u100 100),(R (R Z7732 u94 94) u122 122),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5327 u91 91),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2773,(R Z5979 u4 4),Z2773,Z2773⟩,⟨Z3651,(R (R Z6858 u4 4) u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R Z7033 u122 122),(R u65 Z129 65)⟩,⟨Z1082,(R Z4823 u120 120),Z1082,Z1082⟩,⟨Z2108,(R (R Z5478 u102 102) u120 120),Z2108,Z2108⟩,⟨(R Z3095 u44 44),(R (R Z6230 u82 82) u122 122),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4152 u100 100),(R Z7199 u82 82),(R (R Z374 u4 4) u24 24)⟩,⟨Z1298,(R (R (R Z4982 u76 76) u91 91) u102 102),Z1298,Z1298⟩,⟨Z2357,(R (R (R Z5614 u91 91) u100 100) u120 120),Z2357,Z2357⟩,⟨(R u127 Z3249 127),(R Z6674 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4419,(R (R Z7583 u44 44) u94 94),(R u15 Z630 15)⟩,⟨Z1499,(R Z5112 u120 120),Z1499,Z1499⟩,⟨(R u49 Z2609 49),(R (R (R Z5758 u100 100) u102 102) u120 120),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3508,(R Z6777 u4 4),Z3508,Z3508⟩⟩,⟨⟨(R u15 Z766 15),Z4632,(R Z7761 u44 44),(R u15 Z766 15)⟩,⟨Z1770,(R (R Z5345 u91 91) u106 106),Z1770,Z1770⟩,⟨(R u63 Z2811 63),(R Z6022 u4 4),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3697,(R Z6881 u4 4),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4008,(R Z7067 u122 122),(R u65 Z225 65)⟩,⟨Z1129,(R (R Z4861 u100 100) u106 106),Z1129,Z1129⟩,⟨(R Z2157 u44 44),(R Z5519 u91 91),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3124,(R Z6450 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z408 1),Z4272,(R (R Z7245 u82 82) u94 94),(R u1 Z408 1)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R Z5011 u76 76),(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5662,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),(R (R Z6720 u4 4) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z685,(R Z4464 u91 91),(R Z7641 u94 94),Z685⟩,⟨Z1516,(R Z5141 u106 106),Z1516,Z1516⟩,⟨Z2664,(R Z5788 u100 100),Z2664,Z2664⟩,⟨Z3553,(R (R Z6818 u4 4) u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u20 Z876 20),(R Z4700 u120 120),(R (R Z7811 u44 44) u122 122),(R u20 Z876 20)⟩,⟨(R (R (R Z1840 u4 4) u40 40) u44 44),(R (R Z5373 u100 100) u102 102),(R (R (R Z1840 u4 4) u40 40) u44 44),(R (R (R Z1840 u4 4) u40 40) u44 44)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6063,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3741,(R Z6909 u82 82),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R (R Z6916 u82 82) u122 122),(R u1 Z6 1)⟩,⟨Z917,(R Z4728 u120 120),(R Z7833 u44 44),Z917⟩,⟨Z1879,(R Z5380 u100 100),Z1879,Z1879⟩,⟨(R u49 Z2921 49),Z6079,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4022 u106 106),(R Z7107 u94 94),(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),(R (R Z4873 u102 102) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2214 u44 44),(R Z5529 u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3151 127),Z6470,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4280 u102 102),(R Z7253 u82 82),(R u65 Z434 65)⟩,⟨Z1364,(R (R Z5019 u76 76) u100 100),Z1364,Z1364⟩,⟨(R u112 (R u104 Z2497 104) 112),(R (R Z5673 u102 102) u106 106),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z6726 u4 4) u44 44),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z692,(R Z4478 u102 102),Z7650,Z692⟩,⟨Z1521,(R (R Z5150 u100 100) u106 106),Z1521,Z1521⟩,⟨(R (R Z2695 u84 84) u120 120),(R (R (R Z5799 u102 102) u106 106) u120 120),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3572,(R (R Z6824 u4 4) u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3831,(R Z6977 u44 44),(R u65 Z31 65)⟩,⟨(R u20 Z985 20),(R Z4749 u76 76),(R Z7851 u122 122),(R u20 Z985 20)⟩,⟨Z1933,(R Z5416 u120 120),Z1933,Z1933⟩,⟨Z2984,Z6147,Z2984,Z2984⟩⟩,⟨⟨Z275,(R (R Z4072 u76 76) u91 91),Z7134,Z275⟩,⟨(R (R u88 Z1232 88) u120 120),(R (R Z4918 u76 76) u120 120),(R (R u88 Z1232 88) u120 120),(R (R u88 Z1232 88) u120 120)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z5554 u102 102),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3195,Z6539,Z3195,Z3195⟩⟩,⟨⟨Z484,Z4324,Z7294,Z484⟩,⟨(R u20 Z1408 20),(R (R Z5041 u76 76) u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2533 113),(R (R Z5714 u100 100) u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3399,(R Z6745 u4 4),Z3399,Z3399⟩⟩,⟨⟨(R Z723 u94 94),(R Z4519 u102 102),(R (R Z7696 u94 94) u122 122),(R Z723 u94 94)⟩,⟨Z1629,(R Z5190 u120 120),Z1629,Z1629⟩,⟨(R u113 Z2739 113),(R Z5872 u120 120),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3617,(R (R Z6843 u4 4) u44 44),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3873,Z7012,(R Z87 u82 82)⟩,⟨Z1052,Z4798,Z1052,Z1052⟩,⟨(R u104 Z2013 104),Z5453,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3049 127),(R Z6199 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4120 u76 76),Z7168,(R u15 Z320 15)⟩,⟨Z1286,(R (R Z4966 u76 76) u91 91),Z1286,Z1286⟩,⟨Z2341,(R (R Z5589 u91 91) u102 102),Z2341,Z2341⟩,⟨(R (R Z3229 u94 94) u122 122),Z6607,(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4384 u100 100),(R Z7423 u94 94),(R u79 Z556 79)⟩,⟨Z1465,(R Z5092 u100 100),Z1465,Z1465⟩,⟨(R u49 Z2549 49),(R Z5736 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,(R Z6764 u4 4),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z748 79),(R Z4584 u100 100),(R Z7743 u44 44),(R u79 Z748 79)⟩,⟨Z1723,(R Z5333 u106 106),Z1723,Z1723⟩,⟨Z2779,(R Z5990 u4 4),Z2779,Z2779⟩,⟨Z3661,(R Z6870 u4 4),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z3974 u76 76),(R Z7041 u82 82),(R (R Z190 u84 84) u100 100)⟩,⟨Z1093,(R (R Z4831 u91 91) u106 106),Z1093,Z1093⟩,⟨(R Z2134 u106 106),(R Z5489 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3107,Z6287,Z3107,Z3107⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),(R Z4164 u106 106),(R (R Z7222 u44 44) u82 82),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1303,(R (R Z4990 u76 76) u91 91),Z1303,Z1303⟩,⟨Z2368,(R (R Z5624 u91 91) u102 102),Z2368,Z2368⟩,⟨(R u127 Z3256 127),(R Z6683 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4428 u91 91),(R Z7596 u122 122),(R u79 Z648 79)⟩,⟨Z1505,(R (R Z5120 u91 91) u106 106),Z1505,Z1505⟩,⟨(R u113 Z2624 113),(R Z5766 u100 100),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3525,(R Z6784 u4 4),Z3525,Z3525⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4656 u106 106),Z7766,(R u112 (R u79 Z793 79) 112)⟩,⟨Z1788,(R Z5353 u100 100),Z1788,Z1788⟩,⟨(R u127 Z2847 127),Z6031,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3710,Z6895,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,Z6929,(R u65 Z19 65)⟩,⟨(R u20 Z926 20),(R Z4736 u76 76),Z7837,(R u20 Z926 20)⟩,⟨Z1894,(R (R Z5387 u102 102) u120 120),Z1894,Z1894⟩,⟨(R u49 Z2932 49),Z6090,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z247,(R Z4038 u120 120),Z7116,Z247⟩,⟨(R u88 Z1161 88),(R (R Z4886 u106 106) u120 120),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2223,(R Z5533 u102 102),Z2223,Z2223⟩,⟨(R u127 Z3162 127),(R Z6490 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4292,(R Z7268 u82 82),(R u65 Z446 65)⟩,⟨(R u20 Z1396 20),(R (R Z5023 u76 76) u102 102),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u49 Z2511 49),(R Z5678 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R (R Z6730 u4 4) u122 122),Z3325,Z3325⟩⟩,⟨⟨Z702,(R Z4488 u106 106),Z7674,Z702⟩,⟨Z1553,(R Z5156 u100 100),Z1553,Z1553⟩,⟨(R (R (R Z2699 u84 84) u100 100) u120 120),(R (R Z5808 u102 102) u120 120),(R (R (R Z2699 u84 84) u100 100) u120 120),(R (R (R Z2699 u84 84) u100 100) u120 120)⟩,⟨Z3579,(R (R Z6828 u4 4) u122 122),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,(R Z6988 u94 94),(R u1 Z40 1)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u24 24),Z4757,(R (R u20 (R Z996 u4 4) 20) u24 24),(R (R u20 (R Z996 u4 4) 20) u24 24)⟩,⟨Z1943,Z5420,Z1943,Z1943⟩,⟨Z2989,Z6163,Z2989,Z2989⟩⟩,⟨⟨Z290,(R (R Z4086 u76 76) u102 102),Z7141,Z290⟩,⟨Z1236,(R Z4941 u76 76),Z1236,Z1236⟩,⟨Z2313,Z5564,Z2313,Z2313⟩,⟨Z3199,(R Z6551 u44 44),Z3199,Z3199⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4334 u102 102),Z7324,(R (R Z507 u76 76) u106 106)⟩,⟨(R u20 Z1412 20),Z5073,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2537 113),(R (R Z5718 u102 102) u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,(R (R Z6749 u4 4) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z730 15),Z4532,(R (R Z7723 u44 44) u94 94),(R u15 Z730 15)⟩,⟨(R u88 Z1650 88),Z5315,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2753,(R Z5959 u4 4),Z2753,Z2753⟩,⟨Z3632,(R (R Z6847 u4 4) u122 122),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,Z7023,(R u65 Z115 65)⟩,⟨Z1070,Z4812,Z1070,Z1070⟩,⟨Z2083,(R (R Z5464 u100 100) u102 102),Z2083,Z2083⟩,⟨(R Z3068 u91 91),(R (R Z6214 u44 44) u82 82),(R Z3068 u91 91),(R Z3068 u91 91)⟩⟩,⟨⟨(R u79 Z335 79),Z4132,(R Z7173 u82 82),(R u79 Z335 79)⟩,⟨Z1290,(R (R Z4972 u76 76) u106 106),Z1290,Z1290⟩,⟨(R Z2345 u111 111),(R (R Z5601 u91 91) u106 106),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3235 63),Z6619,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4395 u106 106),(R (R Z7443 u94 94) u122 122),(R Z588 u44 44)⟩,⟨Z1491,Z5101,Z1491,Z1491⟩,⟨(R u113 Z2570 113),(R Z5750 u120 120),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3465,(R Z6769 u4 4),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z754 79),(R Z4604 u102 102),(R Z7754 u44 44),(R u79 Z754 79)⟩,⟨Z1736,Z5338,Z1736,Z1736⟩,⟨(R Z2801 u120 120),(R Z5999 u4 4),(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3672,(R (R Z6874 u4 4) u44 44),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z194,Z3986,(R (R Z7048 u44 44) u82 82),Z194⟩,⟨(R Z1098 u24 24),(R Z4849 u100 100),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2144,(R Z5506 u120 120),Z2144,Z2144⟩,⟨Z3117,Z6311,Z3117,Z3117⟩⟩,⟨⟨(R u104 Z392 104),Z4184,(R (R Z7233 u44 44) u82 82),(R u104 Z392 104)⟩,⟨Z1307,(R Z5001 u76 76),Z1307,Z1307⟩,⟨(R Z2374 u48 48),(R (R Z5651 u91 91) u120 120),(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨Z3264,(R Z6698 u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z659 79),(R Z4440 u91 91),(R (R Z7626 u44 44) u122 122),(R u79 Z659 79)⟩,⟨Z1509,(R Z5129 u102 102),Z1509,Z1509⟩,⟨(R u113 Z2635 113),(R (R Z5773 u100 100) u106 106),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3533,(R Z6806 u4 4),Z3533,Z3533⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4664 u106 106) u120 120),(R Z7782 u44 44),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1809,Z5362,Z1809,Z1809⟩,⟨(R Z2855 u120 120),Z6050,(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3721,Z6899,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3814,Z6943,(R u65 Z23 65)⟩,⟨Z962,(R Z4740 u76 76),(R Z7842 u122 122),Z962⟩,⟨(R Z1919 u102 102),(R Z5394 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2956 113),(R Z6098 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z263,Z4048,(R Z7124 u94 94),Z263⟩,⟨Z1181,Z4903,Z1181,Z1181⟩,⟨Z2231,Z5541,Z2231,Z2231⟩,⟨(R u127 Z3166 127),(R (R Z6514 u44 44) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4304 u120 120),(R (R Z7282 u82 82) u122 122),(R u65 Z452 65)⟩,⟨Z1400,(R (R Z5028 u76 76) u102 102),Z1400,Z1400⟩,⟨(R u113 Z2525 113),Z5700,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3375,(R Z6735 u4 4),Z3375,Z3375⟩⟩,⟨⟨Z710,(R Z4504 u120 120),(R Z7684 u122 122),Z710⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5163 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2713 49),(R Z5816 u102 102),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3598,(R (R Z6833 u4 4) u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,Z6993,(R u1 Z44 1)⟩,⟨Z1032,Z4767,Z1032,Z1032⟩,⟨Z1977,Z5430,Z1977,Z1977⟩,⟨(R u63 Z3019 63),(R Z6182 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4096 u76 76) u106 106),Z7159,(R Z297 u102 102)⟩,⟨Z1257,(R (R Z4945 u76 76) u106 106),Z1257,Z1257⟩,⟨Z2326,(R Z5571 u106 106),Z2326,Z2326⟩,⟨Z3203,Z6562,Z3203,Z3203⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4350,(R Z7343 u94 94),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u91 91),(R Z5078 u100 100),(R (R (R Z1441 u76 76) u84 84) u91 91),(R (R (R Z1441 u76 76) u84 84) u91 91)⟩,⟨Z2541,(R Z5723 u102 102),Z2541,Z2541⟩,⟨Z3436,(R (R Z6754 u4 4) u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z737 15),Z4548,(R (R Z7729 u94 94) u122 122),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5320 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2767,(R Z5967 u4 4),Z2767,Z2767⟩,⟨Z3641,(R Z6854 u4 4),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R (R Z7030 u44 44) u122 122),(R u65 Z126 65)⟩,⟨Z1075,(R Z4817 u102 102),Z1075,Z1075⟩,⟨Z2096,(R Z5472 u100 100),Z2096,Z2096⟩,⟨(R Z3092 u44 44),(R Z6222 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),Z4142,(R Z7190 u82 82),(R u79 Z344 79)⟩,⟨Z1295,(R (R Z4979 u76 76) u91 91),Z1295,Z1295⟩,⟨Z2354,(R (R (R Z5608 u91 91) u100 100) u102 102),Z2354,Z2354⟩,⟨(R u63 Z3244 63),Z6659,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z618,Z4413,(R Z7577 u122 122),Z618⟩,⟨(R Z1495 u94 94),(R Z5105 u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2597 49),(R (R (R Z5754 u100 100) u102 102) u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3493,(R (R Z6774 u4 4) u44 44),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z761 15),(R Z4620 u102 102),(R Z7758 u122 122),(R u15 Z761 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5342 u91 91) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z6015 u4 4),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨Z3684,(R Z6878 u4 4),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3998 u91 91),(R Z7057 u94 94),(R u1 Z206 1)⟩,⟨Z1112,Z4857,Z1112,Z1112⟩,⟨Z2154,(R Z5510 u91 91),Z2154,Z2154⟩,⟨(R Z3121 u122 122),(R Z6406 u94 94),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4260,(R (R Z7240 u82 82) u94 94),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5005 u76 76) u106 106),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u112 Z2390 112),(R Z5656 u106 106),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u63 Z3269 63),(R Z6715 u4 4),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z676,(R (R Z4458 u91 91) u120 120),(R Z7637 u94 94),Z676⟩,⟨Z1513,Z5137,Z1513,Z1513⟩,⟨(R u20 Z2654 20),(R Z5781 u100 100),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3540,(R Z6815 u4 4),Z3540,Z3540⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4684 u120 120),Z7804,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1814 u100 100),(R Z5370 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2881 u24 24),(R Z6058 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3735,(R Z6905 u82 82),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,(R Z6970 u122 122),(R u65 Z27 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4744 u76 76) u106 106),(R (R Z7847 u44 44) u122 122),(R (R Z967 u84 84) u91 91)⟩,⟨Z1929,(R Z5402 u106 106),Z1929,Z1929⟩,⟨Z2977,Z6130,Z2977,Z2977⟩⟩,⟨⟨Z270,(R Z4062 u76 76),Z7128,Z270⟩,⟨(R u88 Z1222 88),(R Z4910 u76 76),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R Z2238 u111 111),(R (R Z5548 u100 100) u120 120),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3184,(R Z6522 u94 94),Z3184,Z3184⟩⟩,⟨⟨Z472,Z4312,(R (R Z7289 u82 82) u122 122),Z472⟩,⟨Z1404,(R (R Z5036 u76 76) u106 106),Z1404,Z1404⟩,⟨(R u113 Z2529 113),(R (R Z5708 u100 100) u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3393,(R Z6739 u4 4),Z3393,Z3393⟩⟩,⟨⟨Z719,(R Z4514 u100 100),(R Z7691 u94 94),Z719⟩,⟨Z1606,(R (R Z5175 u106 106) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2731 113),(R Z5846 u106 106),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3613,(R (R Z6837 u4 4) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,Z6998,(R u65 Z65 65)⟩,⟨Z1045,(R Z4790 u102 102),Z1045,Z1045⟩,⟨(R u104 Z2006 104),(R Z5441 u91 91),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3031 63),(R (R Z6191 u82 82) u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4110 u76 76) u120 120),(R Z7164 u44 44),(R u15 Z302 15)⟩,⟨Z1268,(R (R Z4957 u76 76) u102 102),Z1268,Z1268⟩,⟨Z2331,(R Z5584 u120 120),Z2331,Z2331⟩,⟨(R (R Z3225 u94 94) u122 122),(R Z6582 u44 44),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z524 15),Z4368,Z7358,(R u15 Z524 15)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5082,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2545 49),Z5730,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,(R (R Z6760 u4 4) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4564 u100 100) u106 106),Z7733,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5328,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2775,(R Z5982 u4 4),Z2775,Z2775⟩,⟨Z3652,(R Z6859 u4 4),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,Z7034,(R u65 Z130 65)⟩,⟨Z1083,Z4824,Z1083,Z1083⟩,⟨Z2121,(R Z5479 u102 102),Z2121,Z2121⟩,⟨(R Z3096 u44 44),Z6243,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),(R Z4153 u102 102),(R Z7200 u82 82),(R (R Z375 u4 4) u40 40)⟩,⟨Z1299,(R (R (R Z4984 u76 76) u91 91) u106 106),Z1299,Z1299⟩,⟨Z2358,(R (R Z5615 u91 91) u100 100),Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R Z6675 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4420,(R Z7584 u94 94),(R u15 Z634 15)⟩,⟨Z1501,Z5113,Z1501,Z1501⟩,⟨(R u49 Z2610 49),(R (R Z5759 u100 100) u102 102),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3510,(R (R Z6778 u4 4) u122 122),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z786 79),(R Z4640 u120 120),(R (R Z7762 u44 44) u122 122),(R u79 Z786 79)⟩,⟨Z1771,(R (R Z5349 u91 91) u120 120),Z1771,Z1771⟩,⟨(R u63 Z2814 63),(R Z6023 u4 4),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3703,(R (R Z6882 u4 4) u122 122),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4012 u100 100),Z7095,(R u65 Z226 65)⟩,⟨Z1141,(R (R Z4865 u100 100) u120 120),Z1141,Z1141⟩,⟨(R Z2162 u44 44),(R Z5520 u91 91),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3127 63),(R Z6451 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4274 u100 100),(R (R Z7246 u82 82) u94 94),(R u1 Z414 1)⟩,⟨Z1355,(R (R (R Z5012 u76 76) u100 100) u102 102),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5663 u100 100) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6721 u4 4),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z688,(R Z4466 u91 91),(R (R Z7642 u94 94) u122 122),Z688⟩,⟨Z1517,(R Z5145 u120 120),Z1517,Z1517⟩,⟨(R u20 Z2665 20),(R (R Z5789 u102 102) u106 106),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3557,(R Z6819 u4 4),Z3557,Z3557⟩⟩,⟨⟨(R u20 Z877 20),Z4704,Z7812,(R u20 Z877 20)⟩,⟨(R (R (R Z1843 u4 4) u40 40) u44 44),(R Z5374 u100 100),(R (R (R Z1843 u4 4) u40 40) u44 44),(R (R (R Z1843 u4 4) u40 40) u44 44)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6067,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3742,(R (R Z6912 u44 44) u82 82),Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,Z6917,(R u1 Z8 1)⟩,⟨(R u20 Z922 20),Z4732,(R Z7834 u44 44),(R u20 Z922 20)⟩,⟨Z1880,(R Z5381 u100 100),Z1880,Z1880⟩,⟨(R u49 Z2926 49),(R Z6082 u44 44),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4024 u106 106),Z7108,(R u65 Z238 65)⟩,⟨(R u88 Z1156 88),(R Z4874 u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2217,Z5530,Z2217,Z2217⟩,⟨(R u127 Z3152 127),(R Z6474 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4282,(R Z7254 u82 82),(R u65 Z437 65)⟩,⟨Z1366,(R (R Z5020 u76 76) u100 100),Z1366,Z1366⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z5674 u102 102),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3317,(R Z6727 u4 4),Z3317,Z3317⟩⟩,⟨⟨Z693,(R Z4480 u102 102),(R Z7651 u122 122),Z693⟩,⟨Z1522,(R Z5152 u100 100),Z1522,Z1522⟩,⟨(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R Z5801 u102 102) u106 106),(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R (R Z2696 u84 84) u100 100) u120 120)⟩,⟨Z3575,(R Z6825 u4 4),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3832,Z6978,(R u65 Z32 65)⟩,⟨(R (R u20 (R Z991 u4 4) 20) u24 24),(R Z4750 u76 76),(R Z7852 u122 122),(R (R u20 (R Z991 u4 4) 20) u24 24)⟩,⟨Z1934,Z5417,Z1934,Z1934⟩,⟨Z2986,(R Z6150 u44 44),Z2986,Z2986⟩⟩,⟨⟨Z281,(R Z4074 u76 76),(R Z7136 u122 122),Z281⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R Z4920 u76 76),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨Z2295,(R (R Z5556 u102 102) u120 120),Z2295,Z2295⟩,⟨Z3196,Z6546,Z3196,Z3196⟩⟩,⟨⟨Z491,Z4326,(R Z7296 u94 94),Z491⟩,⟨(R u20 Z1409 20),(R (R Z5054 u76 76) u120 120),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2534 113),(R Z5715 u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,(R Z6746 u4 4),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z726 15),(R Z4520 u102 102),(R Z7708 u94 94),(R u15 Z726 15)⟩,⟨(R Z1630 u24 24),(R Z5191 u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2743 113),(R Z5935 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3618,(R Z6844 u4 4),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z3874,Z7013,Z88⟩,⟨Z1057,(R Z4804 u102 102),Z1057,Z1057⟩,⟨(R Z2029 u111 111),(R Z5454 u100 100),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3050 127),(R Z6202 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4126,(R Z7169 u122 122),(R u79 Z328 79)⟩,⟨(R Z1287 u91 91),(R Z4968 u76 76),(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨(R Z2342 u111 111),(R (R Z5591 u91 91) u106 106),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3232 63),(R Z6610 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z4386 u102 102),(R (R Z7439 u44 44) u94 94),(R (R Z562 u76 76) u91 91)⟩,⟨Z1470,(R Z5093 u102 102),Z1470,Z1470⟩,⟨(R u49 Z2550 49),(R Z5737 u106 106),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3460,(R Z6766 u4 4),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z749 79),(R Z4592 u102 102),Z7744,(R u79 Z749 79)⟩,⟨Z1729,Z5334,Z1729,Z1729⟩,⟨Z2788,(R Z5991 u4 4),Z2788,Z2788⟩,⟨Z3666,(R Z6871 u4 4),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z3976 u76 76),(R (R Z7042 u82 82) u94 94),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1094,(R Z4837 u91 91),Z1094,Z1094⟩,⟨Z2141,(R (R Z5491 u106 106) u120 120),Z2141,Z2141⟩,⟨Z3114,Z6303,Z3114,Z3114⟩⟩,⟨⟨(R u88 Z382 88),Z4168,(R Z7223 u82 82),(R u88 Z382 88)⟩,⟨Z1304,(R Z4991 u76 76),Z1304,Z1304⟩,⟨(R Z2369 u48 48),(R (R (R Z5635 u91 91) u106 106) u120 120),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3257 127),(R (R Z6686 u44 44) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4432 u91 91) u100 100),Z7608,(R u79 Z656 79)⟩,⟨Z1506,(R Z5126 u91 91),Z1506,Z1506⟩,⟨(R u113 Z2632 113),(R (R Z5769 u100 100) u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3527,(R (R Z6788 u4 4) u44 44),Z3527,Z3527⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R Z4661 u106 106) u120 120),(R Z7767 u122 122),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1789,(R Z5354 u102 102),Z1789,Z1789⟩,⟨(R u127 Z2849 127),(R Z6034 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3716,(R Z6896 u44 44),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,Z6934,(R u65 Z20 65)⟩,⟨Z934,(R Z4737 u76 76),Z7838,Z934⟩,⟨Z1896,(R Z5388 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2952 113),Z6091,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z256,(R Z4040 u120 120),(R Z7117 u122 122),Z256⟩,⟨(R u88 Z1162 88),(R Z4888 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2224,(R Z5535 u106 106),Z2224,Z2224⟩,⟨(R u127 Z3163 127),(R Z6494 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4294,(R Z7270 u82 82),(R u65 Z447 65)⟩,⟨Z1397,(R (R Z5024 u76 76) u102 102),Z1397,Z1397⟩,⟨(R u49 Z2514 49),(R Z5679 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,(R (R Z6731 u4 4) u82 82),Z3326,Z3326⟩⟩,⟨⟨Z704,Z4494,(R Z7677 u122 122),Z704⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5157 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2700,(R Z5810 u102 102),Z2700,Z2700⟩,⟨Z3589,(R (R Z6829 u4 4) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3848,(R Z6989 u94 94),(R u1 Z41 1)⟩,⟨Z1023,(R Z4758 u100 100),Z1023,Z1023⟩,⟨Z1944,(R Z5421 u100 100),Z1944,Z1944⟩,⟨Z2990,(R Z6171 u82 82),Z2990,Z2990⟩⟩,⟨⟨Z294,(R (R Z4088 u76 76) u102 102),(R Z7147 u44 44),Z294⟩,⟨Z1247,(R (R Z4942 u76 76) u100 100),Z1247,Z1247⟩,⟨Z2316,(R Z5567 u106 106),Z2316,Z2316⟩,⟨Z3200,Z6555,Z3200,Z3200⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4336 u102 102),Z7329,(R (R Z508 u76 76) u106 106)⟩,⟨Z1413,Z5074,Z1413,Z1413⟩,⟨(R u113 Z2538 113),(R Z5719 u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3432,(R (R Z6751 u4 4) u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z731 15),Z4536,(R (R Z7725 u44 44) u94 94),(R u15 Z731 15)⟩,⟨(R Z1655 u94 94),(R Z5317 u100 100),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2756,(R (R Z5962 u4 4) u82 82),Z2756,Z2756⟩,⟨Z3635,(R (R Z6851 u4 4) u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R Z7026 u122 122),(R u65 Z116 65)⟩,⟨Z1071,(R Z4813 u91 91),Z1071,Z1071⟩,⟨Z2084,(R (R Z5466 u100 100) u106 106),Z2084,Z2084⟩,⟨Z3071,(R (R Z6215 u44 44) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z340 79),Z4136,(R Z7175 u82 82),(R u79 Z340 79)⟩,⟨Z1292,(R (R Z4976 u76 76) u120 120),Z1292,Z1292⟩,⟨(R Z2347 u111 111),(R (R Z5605 u91 91) u120 120),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3237 63),(R Z6654 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4404,(R Z7481 u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1492,(R Z5102 u91 91),Z1492,Z1492⟩,⟨(R u113 Z2573 113),(R Z5751 u120 120),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3467,(R Z6770 u4 4),Z3467,Z3467⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4610 u102 102) u120 120),Z7755,(R (R u79 Z757 79) u111 111)⟩,⟨Z1737,Z5339,Z1737,Z1737⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6006 u4 4),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨Z3680,(R (R Z6875 u4 4) u44 44),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3988,(R Z7049 u82 82),(R u1 Z195 1)⟩,⟨(R Z1102 u24 24),(R Z4850 u102 102),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2145,(R Z5507 u120 120),Z2145,Z2145⟩,⟨(R Z3118 u122 122),(R Z6330 u44 44),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u88 Z393 88),Z4188,(R Z7234 u82 82),(R u88 Z393 88)⟩,⟨Z1308,(R (R Z5002 u76 76) u100 100),Z1308,Z1308⟩,⟨(R u112 Z2377 112),(R Z5652 u91 91),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3265 63),Z6702,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4444 u91 91) u106 106),(R Z7629 u122 122),(R u79 Z660 79)⟩,⟨Z1510,(R Z5131 u106 106),Z1510,Z1510⟩,⟨(R u113 Z2636 113),(R (R Z5776 u100 100) u120 120),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,(R (R Z6807 u4 4) u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4668 u106 106),Z7783,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1811,(R Z5363 u100 100),Z1811,Z1811⟩,⟨Z2860,Z6051,Z2860,Z2860⟩,⟨Z3722,(R Z6900 u122 122),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,Z6944,(R u65 Z24 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4741 u76 76) u100 100),(R Z7843 u44 44),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1920 u102 102),Z5395,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2958 113),(R Z6102 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z265,(R Z4052 u76 76),(R Z7125 u94 94),Z265⟩,⟨(R u88 Z1210 88),(R Z4905 u76 76),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2235,(R (R Z5542 u100 100) u102 102),Z2235,Z2235⟩,⟨Z3175,(R (R Z6515 u44 44) u94 94),Z3175,Z3175⟩⟩,⟨⟨Z459,Z4306,(R (R Z7284 u44 44) u82 82),Z459⟩,⟨Z1401,(R (R Z5029 u76 76) u106 106),Z1401,Z1401⟩,⟨(R u113 Z2526 113),(R Z5705 u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3378,(R Z6736 u4 4),Z3378,Z3378⟩⟩,⟨⟨Z712,Z4506,Z7685,Z712⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5164 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2718 49),(R (R Z5820 u106 106) u120 120),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3601,(R (R (R Z6834 u4 4) u44 44) u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,Z6995,(R u1 Z45 1)⟩,⟨Z1037,Z4785,Z1037,Z1037⟩,⟨(R Z2001 u40 40),(R (R Z5434 u91 91) u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3023 63),(R Z6186 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4098 u76 76),Z7161,(R Z298 u102 102)⟩,⟨Z1259,(R (R Z4949 u76 76) u120 120),Z1259,Z1259⟩,⟨Z2327,Z5576,Z2327,Z2327⟩,⟨Z3211,Z6563,Z3211,Z3211⟩⟩,⟨⟨Z512,(R Z4358 u120 120),(R Z7350 u94 94),Z512⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5079 u102 102),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u49 Z2542 49),(R Z5724 u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3437,(R (R Z6755 u4 4) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z739 15),Z4552,(R Z7730 u94 94),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5324 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2768,(R Z5970 u4 4),Z2768,Z2768⟩,⟨Z3642,(R (R Z6855 u4 4) u122 122),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,Z7031,(R u65 Z127 65)⟩,⟨Z1076,(R Z4819 u106 106),Z1076,Z1076⟩,⟨Z2104,(R Z5473 u102 102),Z2104,Z2104⟩,⟨Z3093,(R Z6226 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z346 79),Z4148,(R (R Z7191 u82 82) u94 94),(R u79 Z346 79)⟩,⟨Z1296,(R (R Z4980 u76 76) u91 91),Z1296,Z1296⟩,⟨Z2355,(R (R (R Z5610 u91 91) u100 100) u106 106),Z2355,Z2355⟩,⟨(R u63 Z3247 63),Z6667,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4415,(R Z7578 u94 94),(R u15 Z621 15)⟩,⟨(R Z1496 u94 94),(R Z5106 u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2598 49),(R (R Z5755 u100 100) u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3495,(R Z6775 u4 4),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z763 15),(R Z4624 u106 106),(R Z7759 u44 44),(R u15 Z763 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5343 u91 91) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2806,(R Z6018 u4 4),Z2806,Z2806⟩,⟨Z3686,(R Z6879 u4 4),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4002,Z7058,(R u1 Z213 1)⟩,⟨(R u88 Z1118 88),Z4858,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2155,(R (R Z5511 u91 91) u100 100),Z2155,Z2155⟩,⟨Z3122,Z6411,Z3122,Z3122⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4262 u91 91),(R (R (R Z7243 u44 44) u82 82) u94 94),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1338 u82 82) u122 122),(R (R Z5009 u76 76) u120 120),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5660 u120 120),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3271 63),(R Z6716 u4 4),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z679,(R (R Z4460 u91 91) u120 120),(R (R Z7638 u44 44) u94 94),Z679⟩,⟨Z1514,(R Z5138 u100 100),Z1514,Z1514⟩,⟨(R u20 Z2656 20),(R (R Z5786 u100 100) u120 120),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3542,(R Z6816 u4 4),Z3542,Z3542⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4692,(R Z7809 u44 44),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1815 u100 100),Z5371,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6059 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3737,(R (R Z6906 u82 82) u94 94),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3828,(R Z6971 u94 94),(R u65 Z28 65)⟩,⟨(R u20 Z972 20),(R Z4745 u76 76),(R (R Z7848 u44 44) u122 122),(R u20 Z972 20)⟩,⟨Z1930,(R Z5405 u120 120),Z1930,Z1930⟩,⟨Z2978,Z6131,Z2978,Z2978⟩⟩,⟨⟨Z271,(R Z4064 u76 76),Z7131,Z271⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z4911 u76 76) u100 100),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R Z2240 u111 111),(R Z5549 u100 100),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3188,(R Z6526 u94 94),Z3188,Z3188⟩⟩,⟨⟨Z475,Z4314,(R Z7290 u82 82),Z475⟩,⟨(R u20 Z1405 20),(R (R Z5037 u76 76) u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2530 113),(R Z5709 u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3394,(R Z6742 u4 4),Z3394,Z3394⟩⟩,⟨⟨(R Z720 u94 94),(R Z4516 u100 100),(R (R Z7692 u44 44) u94 94),(R Z720 u94 94)⟩,⟨Z1618,(R Z5176 u106 106),Z1618,Z1618⟩,⟨(R u113 Z2732 113),(R (R Z5850 u106 106) u120 120),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3614,(R (R (R Z6838 u4 4) u94 94) u122 122),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,Z6999,(R u65 Z66 65)⟩,⟨Z1046,(R Z4792 u106 106),Z1046,Z1046⟩,⟨(R u104 Z2007 104),(R Z5442 u91 91),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3036 63),(R Z6194 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4112 u76 76) u120 120),(R Z7165 u44 44),(R u15 Z305 15)⟩,⟨(R Z1282 u91 91),(R (R Z4959 u76 76) u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2338,(R Z5585 u120 120),Z2338,Z2338⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z6583 u44 44),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4370 u91 91),(R Z7361 u122 122),(R u15 Z529 15)⟩,⟨Z1447,(R Z5085 u120 120),Z1447,Z1447⟩,⟨(R u49 Z2546 49),(R Z5732 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3454,(R (R Z6761 u4 4) u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z744 79),(R Z4568 u100 100),Z7735,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5330 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2776,(R Z5983 u4 4),Z2776,Z2776⟩,⟨Z3654,(R Z6860 u4 4),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z139,Z3915,(R Z7035 u122 122),Z139⟩,⟨Z1084,Z4825,Z1084,Z1084⟩,⟨(R Z2130 u106 106),(R Z5480 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3097 u44 44),Z6255,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R Z4155 u102 102),(R Z7215 u82 82),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1300,(R (R Z4986 u76 76) u91 91),Z1300,Z1300⟩,⟨Z2365,(R (R Z5616 u91 91) u100 100),Z2365,Z2365⟩,⟨(R u127 Z3252 127),(R Z6678 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4422 u91 91),(R Z7585 u94 94),(R u79 Z645 79)⟩,⟨Z1502,Z5114,Z1502,Z1502⟩,⟨(R u113 Z2621 113),(R (R Z5760 u100 100) u102 102),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3512,(R Z6781 u4 4),Z3512,Z3512⟩⟩,⟨⟨(R u79 Z787 79),Z4644,Z7763,(R u79 Z787 79)⟩,⟨Z1772,(R Z5350 u91 91),Z1772,Z1772⟩,⟨(R u63 Z2815 63),(R (R Z6026 u4 4) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3704,(R (R Z6883 u4 4) u122 122),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4014 u102 102),(R Z7096 u94 94),(R u65 Z227 65)⟩,⟨(R Z1150 u24 24),(R Z4867 u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2189,(R Z5522 u100 100),Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z6454,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4275 u100 100),(R (R (R Z7247 u82 82) u94 94) u122 122),(R u1 Z415 1)⟩,⟨Z1356,(R (R (R Z5014 u76 76) u100 100) u106 106),Z1356,Z1356⟩,⟨(R u112 (R u104 Z2491 104) 112),(R (R Z5665 u100 100) u106 106),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨(R u127 Z3294 127),(R Z6722 u4 4),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z689,(R Z4468 u91 91),Z7644,Z689⟩,⟨Z1518,Z5146,Z1518,Z1518⟩,⟨(R u20 Z2666 20),(R (R Z5793 u102 102) u120 120),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3559,(R Z6820 u4 4),Z3559,Z3559⟩⟩,⟨⟨(R u20 Z878 20),Z4708,Z7813,(R u20 Z878 20)⟩,⟨(R (R (R Z1844 u4 4) u40 40) u44 44),(R (R Z5375 u100 100) u106 106),(R (R (R Z1844 u4 4) u40 40) u44 44),(R (R (R Z1844 u4 4) u40 40) u44 44)⟩,⟨Z2912,Z6070,Z2912,Z2912⟩,⟨Z3745,(R Z6913 u82 82),Z3745,Z3745⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31609 ok31609)
