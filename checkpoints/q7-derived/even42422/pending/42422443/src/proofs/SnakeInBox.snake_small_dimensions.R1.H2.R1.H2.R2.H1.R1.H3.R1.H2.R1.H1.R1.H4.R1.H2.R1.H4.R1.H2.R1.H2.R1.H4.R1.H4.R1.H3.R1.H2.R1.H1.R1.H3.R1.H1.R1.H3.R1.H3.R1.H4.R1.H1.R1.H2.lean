import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s32119 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3473751) (lf 8117477209723059650596) (lf 90119)) (node (lf 101166412513444) (lf 6420223628153316507676) (lf 101166412513444) (lf 101166412513444)) (node (lf 7315628113) (lf 134153237331976) (lf 7315628113) (lf 7315628113)) (node (lf 1957999) (lf 1098979471933243400) (lf 1957999) (lf 1957999))) (node (node (lf 3020136461) (lf 774708756574732316) (lf 936842187961401386) (lf 3020136461)) (node (lf 7583686697) (lf 954855485617012776) (lf 7583686697) (lf 7583686697)) (node (lf 102158438020455122562727954) (lf 1004411579561197604) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 90167201529868) (lf 8121147479) (lf 8121147479))) (node (node (lf 1515671) (lf 107214061436974) (lf 8117504242315940200504) (lf 1515671)) (node (lf 9076653869361651826838) (lf 8855392013067104190508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 1004411580903374904) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1139548161054572732) (lf 6567779561946705330196) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 270353) (lf 6346436645261274316816) (lf 1098986069003436100) (lf 270353)) (node (lf 1441222253529727008) (lf 954876376337989704) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1876131) (lf 103358119641096) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 9002947938064399990804) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 90167202086948) (lf 7158066364012550996100)) (node (lf 8633913991695816810658) (lf 9297933718055750565916) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131405666967755) (lf 108864469516300) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211049) (lf 1098986069003108360) (lf 7584211049) (lf 7584211049))) (node (node (lf 1140957193) (lf 878296496611885096) (lf 846774593728774194) (lf 1140957193)) (node (lf 102816619585683) (lf 981877084186689576) (lf 102816619585683) (lf 102816619585683)) (node (lf 46734814781461) (lf 1004403883113906214) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306077753) (lf 1098976173398310924) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627467) (lf 107214866743354) (lf 8117450201319434911804) (lf 12550627467)) (node (lf 136351858475176) (lf 9298276000423524368428) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555816989) (lf 891820491177246788) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056415) (lf 6789203541226405904404) (lf 2056415) (lf 2056415))) (node (node (lf 95119098552453) (lf 7600833256674315042832) (lf 945866979670638666) (lf 95119098552453)) (node (lf 1026937276495052932) (lf 8855392031758801862734) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258149) (lf 891794094777597960) (lf 7047258149) (lf 7047258149)) (node (lf 3375413) (lf 8117315080136474017828) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3449251) (lf 7305793449980110340134) (lf 1105927)) (node (lf 7315365933) (lf 1134992876326617116) (lf 7315365933) (lf 7315365933)) (node (lf 5436465169) (lf 1004393986301149204) (lf 5436465169) (lf 5436465169)) (node (lf 7718199347) (lf 120953259130888) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403094675) (lf 1135014319756378152) (lf 909824988512075826) (lf 10403094675)) (node (lf 3422855189) (lf 783720899605282860) (lf 3422855189) (lf 3422855189)) (node (lf 14832804037) (lf 860288695306485802) (lf 14832804037) (lf 14832804037)) (node (lf 8389615707) (lf 891820483057057804) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730837) (lf 113262784675918) (lf 9002947960054632546364) (lf 121508719730837)) (node (lf 9224227824150620029082) (lf 9150512897748741242926) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369885) (lf 1004418178912763974) (lf 8389369885) (lf 8389369885)) (node (lf 1056889) (lf 8117396136133673811988) (lf 1056889) (lf 1056889))) (node (node (lf 127005338443943) (lf 9150368766067990708240) (lf 1098992666073170000) (lf 127005338443943)) (node (lf 44535120453641) (lf 1117010363385905238) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 990882084149297160) (lf 16040911015) (lf 16040911015)) (node (lf 3522881) (lf 8117369123332002562084) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205152082650513412) (lf 878294295977984016) (lf 6936777505910978658346) (lf 9740205152082650513412)) (node (lf 3154436111) (lf 7600842277067709333544) (lf 3154436111) (lf 3154436111)) (node (lf 62128917192721) (lf 1004418175557320724) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389566549) (lf 990873288056143884) (lf 8389566549) (lf 8389566549))) (node (node (lf 14295474325) (lf 107213927219244) (lf 7305793459875714990136) (lf 14295474325)) (node (lf 1499191) (lf 9297996777246626889772) (lf 1499191) (lf 1499191)) (node (lf 14430134471) (lf 1004410480989077554) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792889672658419804) (lf 111057922768908) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564833) (lf 1080983770423492698) (lf 8117477227315245695044) (lf 1564833)) (node (lf 8389107741) (lf 9298276001523035996206) (lf 8389107741) (lf 8389107741)) (node (lf 1827031) (lf 1098993770618060882) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 882786898073387028) (lf 3178761) (lf 3178761))) (node (node (lf 7046766631) (lf 1134986279256653840) (lf 7046766631) (lf 7046766631)) (node (lf 1053955576127045770) (lf 122606955347976) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255283307) (lf 846774590507466760) (lf 8255283307) (lf 8255283307)) (node (lf 3359055) (lf 846766896878944292) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1106053) (lf 3473755) (lf 7748569349845961801764) (lf 1106053)) (node (lf 12349415588) (lf 8043537106642709839900) (lf 12349415588) (lf 12349415588)) (node (lf 6241689613) (lf 105014366601228) (lf 6241689613) (lf 6241689613)) (node (lf 16175194347) (lf 936852081955274760) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 837759151358033948) (lf 1098971775352242218) (lf 5301985295)) (node (lf 368681) (lf 1080956277062434856) (lf 368681) (lf 368681)) (node (lf 133605361377491) (lf 1004418176631062564) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 846767993437601804) (lf 16712130791) (lf 16712130791))) (node (node (lf 1515681) (lf 107214598111286) (lf 945857083797553208) (lf 1515681)) (node (lf 8120639543) (lf 8855401020266358947884) (lf 8120639543) (lf 8120639543)) (node (lf 121510733373595) (lf 1004418177973239864) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 7305649324896429572116) (lf 1056879) (lf 1056879))) (node (node (lf 10805813393) (lf 7600815242275805528080) (lf 8117504250012521594950) (lf 10805813393)) (node (lf 680003) (lf 1117009263874179144) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 114354578096136) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 990873289130475540) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3228009) (lf 6936777503711955402790) (lf 2483101701)) (node (lf 1417261) (lf 8855274910680699322396) (lf 1417261) (lf 1417261)) (node (lf 131405532717255) (lf 122609505796108) (lf 131405532717255) (lf 131405532717255)) (node (lf 8657969257) (lf 108858899480584) (lf 8657969257) (lf 8657969257))) (node (node (lf 82209907356971112272592904) (lf 878304193193394216) (lf 7674728338052042227762) (lf 82209907356971112272592904)) (node (lf 837769598262853778) (lf 1080956277062631464) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135043605) (lf 1004411579695415334) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259417144) (lf 936849882931986444) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1286173) (lf 113262784528456) (lf 7748524327043827548220) (lf 1286173)) (node (lf 11584825526706189451290) (lf 837765194645454894) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 8389369947) (lf 936856487451033668) (lf 8389369947) (lf 8389369947)) (node (lf 2023615) (lf 7453286327881157722132) (lf 2023615) (lf 2023615))) (node (node (lf 774711505958748292) (lf 8855211853688846254096) (lf 9003002010946742485066) (lf 774711505958748292)) (node (lf 47834057990151) (lf 1117005965339394126) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564517) (lf 81370839941128) (lf 7852564517) (lf 7852564517)) (node (lf 3506487) (lf 6789167521225479897124) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 882796793678037030) (lf 4764803079)) (node (lf 59926403915789) (lf 6862963506918730334248) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192783) (lf 860288693830090772) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 134148204101640) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 878301994438541356) (lf 936846586276347954) (lf 14161207443)) (node (lf 4094107669) (lf 6863008545114027376684) (lf 4094107669) (lf 4094107669)) (node (lf 14295802005) (lf 1004410480452206634) (lf 14295802005) (lf 14295802005)) (node (lf 16980599027) (lf 107759119400972) (lf 16980599027) (lf 16980599027))) (node (node (lf 990895282853224602) (lf 963886881576763476) (lf 990895279363031100) (lf 990895282853224602)) (node (lf 499771) (lf 9150539919346505515054) (lf 499771) (lf 499771)) (node (lf 139103053717661) (lf 122608834936902) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050873) (lf 7231970434992514236436) (lf 17249050873) (lf 17249050873))) (node (node (lf 100617059360903) (lf 8855256889685120040976) (lf 1098993765584797778) (lf 100617059360903)) (node (lf 57729259970569) (lf 1135039055815114848) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454243881) (lf 828753594659684360) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227973) (lf 6936804524210208047140) (lf 3227973) (lf 3227973)))) (node (node (node (lf 5033271307) (lf 819734300642795536) (lf 828755797172748330) (lf 5033271307)) (node (lf 131403384971407) (lf 8855220874082240544808) (lf 131403384971407) (lf 131403384971407)) (node (lf 131955422773392) (lf 1099000914557960212) (lf 131955422773392) (lf 131955422773392)) (node (lf 139104664576213) (lf 747687700647411724) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5838921751) (lf 1080971124496269356) (lf 8117450199120411656248) (lf 5838921751)) (node (lf 11437512781245968695318) (lf 94564443029548) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9076798001593970114710) (lf 945860937054306354) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792886373586534460) (lf 114356189265932) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1564827) (lf 136352529055840) (lf 7748569367438147846212) (lf 1564827)) (node (lf 139100906021021) (lf 1116992771199664182) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450695200) (lf 122610311331932) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178765) (lf 8117459186528457113620) (lf 3178765) (lf 3178765))) (node (node (lf 3825541157) (lf 8855391997673941401616) (lf 3825541157) (lf 3825541157)) (node (lf 6241787979) (lf 122607894986760) (lf 6241787979) (lf 6241787979)) (node (lf 16040943819) (lf 945853783786012680) (lf 16040943819) (lf 16040943819)) (node (lf 3490127) (lf 7453367401470543560740) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 9002947946860493013028) (lf 1597573)) (node (lf 102816082665643) (lf 9297915703657241051164) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249052440094292082700) (lf 105014769303564) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16040943823) (lf 1098981670956531720) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892722831) (lf 954870333855924252) (lf 7305739413381651562546) (lf 13892722831)) (node (lf 7583670289) (lf 927833888658145320) (lf 7583670289) (lf 7583670289)) (node (lf 8043744303020015894674) (lf 105014367191076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880247) (lf 828755793682972684) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107144219) (lf 981891933365026870) (lf 9003002001051137835064) (lf 6107144219)) (node (lf 466985) (lf 8855419034664868462636) (lf 466985) (lf 466985)) (node (lf 8191345281055680184474) (lf 1099000916973879352) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14093889000144529899614) (lf 8117306064141126238228) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 352291) (lf 756683908678221840) (lf 9003002008747719229510) (lf 352291)) (node (lf 1728707) (lf 119853210615880) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 134148203315208) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 1098959680724369428) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3195245) (lf 7231952430489609371686) (lf 4630618117)) (node (lf 7315234859) (lf 1116978477548503068) (lf 7315234859) (lf 7315234859)) (node (lf 8191291231262545068174) (lf 14966128652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175186128) (lf 1098989367538040840) (lf 16175186128) (lf 16175186128))) (node (node (lf 114359947894926) (lf 954870334661230632) (lf 7453376416366379712562) (lf 114359947894926)) (node (lf 8929061901273685835922) (lf 9298239969427482083368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832804051) (lf 990896932522786854) (lf 14832804051) (lf 14832804051)) (node (lf 16712130745) (lf 1098979471933243404) (lf 16712130745) (lf 16712130745))) (node (node (lf 85837127663781805736280076) (lf 119859854393416) (lf 7674755365147364638780) (lf 85837127663781805736280076)) (node (lf 103916399648923) (lf 963865983540854830) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057749) (lf 1004423676336767044) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445859000902036996286) (lf 801722104780570644) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1026915284114751620) (lf 6862972500923845558288) (lf 8117513262709334491216) (lf 1026915284114751620)) (node (lf 963883583311200390) (lf 8855419056655101018196) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15369543845) (lf 765702099425329160) (lf 15369543845) (lf 15369543845)) (node (lf 3440955) (lf 765702103854563364) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 909818391442309158) (lf 11208417415)) (node (lf 103365704237220) (lf 7895981175048344272936) (lf 103365704237220) (lf 103365704237220)) (node (lf 7583965257) (lf 1004410478975811604) (lf 7583965257) (lf 7583965257)) (node (lf 16846315699) (lf 801722100888010764) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 927836092177694764) (lf 990889781804892210) (lf 7748434236364146507923)) (node (lf 7852204053) (lf 8043600165833586163756) (lf 7852204053) (lf 7852204053)) (node (lf 134705007206549) (lf 105014769844266) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315707) (lf 990900775847247884) (lf 16846315707) (lf 16846315707))) (node (node (lf 270351) (lf 1117009268907638868) (lf 7453376426261984362564) (lf 270351)) (node (lf 4094124061) (lf 981880382721572910) (lf 4094124061) (lf 4094124061)) (node (lf 138553297944732) (lf 111063493083210) (lf 138553297944732) (lf 138553297944732)) (node (lf 3187075) (lf 7748479269057321205780) (lf 3187075) (lf 3187075))) (node (node (lf 8486322021408760414342) (lf 8855274904083629555728) (lf 1098999263142969436) (lf 8486322021408760414342)) (node (lf 6107553867) (lf 14965374984) (lf 6107553867) (lf 6107553867)) (node (lf 66527500509225) (lf 91266444738568) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162439) (lf 7748461263454904713252) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11476885643) (lf 927848735286345744) (lf 846770195682263082) (lf 11476885643)) (node (lf 1071961176664260750) (lf 819747497601056808) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 1004396186398179364) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 846766893925957644) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1761431) (lf 1135014320024813612) (lf 7674737348549831868472) (lf 1761431)) (node (lf 101717107957911) (lf 7822347323339725979692) (lf 101717107957911) (lf 101717107957911)) (node (lf 2040021) (lf 105015306715186) (lf 2040021) (lf 2040021)) (node (lf 141304224719069) (lf 1098993765584617484) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826967) (lf 1135043458626453624) (lf 9002947964452679057476) (lf 1826967)) (node (lf 138551150198940) (lf 963870382258569270) (lf 138551150198940) (lf 138551150198940)) (node (lf 876647) (lf 134153237332072) (lf 876647) (lf 876647)) (node (lf 3326229) (lf 7674755343157132083220) (lf 3326229) (lf 3326229))) (node (node (lf 57728185999397) (lf 8855419019271705673744) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315480645) (lf 108864469516296) (lf 7315480645) (lf 7315480645)) (node (lf 15772246187) (lf 882806686598234120) (lf 15772246187) (lf 15772246187)) (node (lf 3293523) (lf 9002893903664964468772) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 9002956954059747770404) (lf 1204363)) (node (lf 129205167038635) (lf 7822194192156302082076) (lf 129205167038635) (lf 129205167038635)) (node (lf 100948774286038799349235726) (lf 122607894986764) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040714415) (lf 945863679390810120) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706439) (lf 1080971123422527516) (lf 9002839868166017318962) (lf 13892706439)) (node (lf 11216124825265393434640) (lf 9150539916047970631720) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1744981) (lf 860280998456541222) (lf 1744981) (lf 1744981)) (node (lf 9150697582724241866934) (lf 828760191729549324) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550643867) (lf 1135014320695902262) (lf 7305793462074738245692) (lf 12550643867)) (node (lf 12416639145) (lf 1116987273641721900) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 1004413780195098684) (lf 1810525) (lf 1810525)) (node (lf 2105567) (lf 747678908983590932) (lf 2105567) (lf 2105567))) (node (node (lf 1400995) (lf 6420241635954756255760) (lf 7748569370736682729546) (lf 1400995)) (node (lf 125908377182341) (lf 138546787385416) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 801722100888010760) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 6936723459416915230756) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074183301) (lf 3277173) (lf 7453331373773036159014) (lf 11074183301)) (node (lf 4094009381) (lf 8855392004271011168284) (lf 4094009381) (lf 4094009381)) (node (lf 1712209) (lf 134155384815628) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 114356457701384) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 1080971124227833896) (lf 9002902918560800620594) (lf 3422724115)) (node (lf 7852204083) (lf 783720897994670124) (lf 7852204083) (lf 7852204083)) (node (lf 121510330785989) (lf 122606687453222) (lf 121510330785989) (lf 121510330785989)) (node (lf 17249018041) (lf 990895278289027084) (lf 17249018041) (lf 17249018041))) (node (node (lf 121508719730843) (lf 138551552344136) (lf 909830486070214716) (lf 121508719730843)) (node (lf 102816351084699) (lf 1135002771931070510) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057693) (lf 122608700719172) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067553) (lf 7305739396888977145876) (lf 8658067553) (lf 8658067553))) (node (node (lf 88859811084653856798556166) (lf 7895990169053459496976) (lf 990906274210873424) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 1135023662652194900) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 882795691481792520) (lf 7047274567) (lf 7047274567)) (node (lf 3375425) (lf 7305712384087305895972) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40133315338247) (lf 3506559) (lf 990883184466690086) (lf 40133315338247)) (node (lf 1433647) (lf 9150359772062875484200) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 909808494965243924) (lf 7583965201) (lf 7583965201)) (node (lf 8389566579) (lf 891794094777597964) (lf 8389566579) (lf 8389566579))) (node (node (lf 10182981046450943836164) (lf 963877534184423468) (lf 1098976173398786098) (lf 10182981046450943836164)) (node (lf 7852040213) (lf 9297978762848117375020) (lf 7852040213) (lf 7852040213)) (node (lf 65426781003847) (lf 860288695843356722) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727732084797) (lf 936859778536783884) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10551960966120767406094) (lf 1080981571400237142) (lf 891820485607211076) (lf 10551960966120767406094)) (node (lf 499741) (lf 1116988373153349678) (lf 499741) (lf 499741)) (node (lf 778331) (lf 122609506025552) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 7305793440084505690132) (lf 3285391) (lf 3285391))) (node (node (lf 31338833174565) (lf 981863889644355600) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291233317385788735498) (lf 122606552645640) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807751456828358694338600) (lf 891806189405683720) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342663) (lf 9002839860469435924516) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1140957195) (lf 107212048171024) (lf 882798992432857130) (lf 1140957195)) (node (lf 3154485265) (lf 837761896110571560) (lf 3154485265) (lf 3154485265)) (node (lf 50033618214931) (lf 1004406082002976804) (lf 50033618214931) (lf 50033618214931)) (node (lf 1117027414004498644) (lf 936838887815544844) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14429642887) (lf 927848737299611694) (lf 9002902921859335503928) (lf 14429642887)) (node (lf 135801968418983) (lf 9150512896649229615148) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626206978131) (lf 1004406083345154104) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153060609606975708) (lf 7248609292) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1318945) (lf 702640711539064848) (lf 990899677409542212) (lf 1318945)) (node (lf 1564847) (lf 1080966172667084858) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 90162369495048) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 9002920916466635718676) (lf 3359007) (lf 3359007))) (node (node (lf 7046766601) (lf 9150666003643397701648) (lf 7046766601) (lf 7046766601)) (node (lf 7315480589) (lf 122609640030216) (lf 7315480589) (lf 7315480589)) (node (lf 7584194605) (lf 945857082320945160) (lf 7584194605) (lf 7584194605)) (node (lf 3490133) (lf 891802893152731172) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155655) (lf 3490135) (lf 909817291662245924) (lf 155655)) (node (lf 11342758052) (lf 6862945485923151052828) (lf 11342758052) (lf 11342758052)) (node (lf 6241787917) (lf 134155384815624) (lf 6241787917) (lf 6241787917)) (node (lf 7584211023) (lf 882808885621522440) (lf 7584211023) (lf 7584211023))) (node (node (lf 80999653353768227677749252) (lf 878296495806578716) (lf 945849387484594218) (lf 80999653353768227677749252)) (node (lf 385041) (lf 963862685005971496) (lf 385041) (lf 385041)) (node (lf 102158438020456222074355730) (lf 909832139095752740) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 1098968476816801804) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416458901) (lf 1080971124630487086) (lf 936849884542795832) (lf 12416458901)) (node (lf 9076653868811560468630) (lf 9150539918246993887276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 909832140437930040) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609204125884) (lf 6789140490831622602772) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6509830161) (lf 6420223621556246741008) (lf 7674755370644922777670) (lf 6509830161)) (node (lf 565315) (lf 113256140750920) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 107756703023112) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 945837292588253204) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3342691) (lf 1098968476817358884) (lf 1089541)) (node (lf 8633859947400709554314) (lf 8855220867485170778140) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912858300559) (lf 122608834625548) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695761) (lf 909835981346619400) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361882121) (lf 878297596123529256) (lf 9002857882564526833714) (lf 44531361882121)) (node (lf 133603213631667) (lf 8855419032465845207080) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158293) (lf 860290894061338662) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259515496) (lf 846777889042399244) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14698111115) (lf 1080971125435793466) (lf 882808888037507132) (lf 14698111115)) (node (lf 1531963) (lf 819750796135940142) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 1004411581708681284) (lf 6241869909) (lf 6241869909)) (node (lf 2056383) (lf 6936777493816350752788) (lf 2056383) (lf 2056383))) (node (node (lf 125905692598437) (lf 7822194185559232315408) (lf 9002956974950468698186) (lf 125905692598437)) (node (lf 1026937276495052932) (lf 963883576398102606) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852630117) (lf 936830091722391560) (lf 7852630117) (lf 7852630117)) (node (lf 3424565) (lf 747687705076613156) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006706695) (lf 3506553) (lf 7453367402570055188518) (lf 1006706695)) (node (lf 7315234829) (lf 9150666010240467468316) (lf 7315234829) (lf 7315234829)) (node (lf 53331750412361) (lf 860280997248581652) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 1098999263142838280) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 783720904101576748) (lf 9002920932959310135346) (lf 12013707411)) (node (lf 7852154917) (lf 8855220876281263800364) (lf 7852154917) (lf 7852154917)) (node (lf 16443482325) (lf 1004403883382341674) (lf 16443482325) (lf 16443482325)) (node (lf 8389615675) (lf 909834881834975244) (lf 8389615675) (lf 8389615675))) (node (node (lf 846764701413228692) (lf 1080977173353726030) (lf 945859282820808764) (lf 846764701413228692)) (node (lf 9224227824150619963546) (lf 7896161322331974303790) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053766869) (lf 990900782491205702) (lf 139103053766869) (lf 139103053766869)) (node (lf 8657969249) (lf 828743702276407316) (lf 8657969249) (lf 8657969249))) (node (node (lf 100616656707719) (lf 9297942718657935556624) (lf 1098992666073202768) (lf 100616656707719)) (node (lf 57729259986953) (lf 1135026961187078234) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 90166933094408) (lf 16577781959) (lf 16577781959)) (node (lf 3547567) (lf 801730900605157412) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205152083120300036) (lf 774708755769425936) (lf 7231925411090868355114) (lf 9740205152083120300036)) (node (lf 11142328842320922066958) (lf 7822203205952626606120) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 132505178595473) (lf 1004423673115541524) (lf 132505178595473) (lf 132505178595473)) (node (lf 112434676557187077582389332) (lf 81370839941132) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14295408773) (lf 1080958476085461027) (lf 7453367412465659838520) (lf 14295408773)) (node (lf 31339772796967) (lf 927836086473392172) (lf 31339772796967) (lf 31339772796967)) (node (lf 16577650887) (lf 891817741525762098) (lf 16577650887) (lf 16577650887)) (node (lf 114852675792889672658288700) (lf 1098989367538040844) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826977) (lf 1117012567442522202) (lf 909834883848290372) (lf 1826977)) (node (lf 8389107741) (lf 837769592691966006) (lf 8389107741) (lf 8389107741)) (node (lf 1827023) (lf 1099000918718709842) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 9002893894868871446548) (lf 3211529) (lf 3211529))) (node (node (lf 31338833174537) (lf 7822347307946563190800) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173196812426) (lf 105015306240008) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742795) (lf 882803388063301640) (lf 7315742795) (lf 7315742795)) (node (lf 3408207) (lf 846766897147379748) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 8117504231320823922724) (lf 1138821)) (node (lf 1400875) (lf 756690505747988508) (lf 1400875) (lf 1400875)) (node (lf 7315431437) (lf 122606552645644) (lf 7315431437) (lf 7315431437)) (node (lf 16175194343) (lf 990895278289027080) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 878304192388087836) (lf 1098971775352274986) (lf 9731956875)) (node (lf 3020234769) (lf 1116985074618269736) (lf 3020234769) (lf 3020234769)) (node (lf 120410953375891) (lf 990896932388569124) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130775) (lf 91266444738572) (lf 16712130775) (lf 16712130775))) (node (node (lf 101165808402580) (lf 927848737836482614) (lf 9002956965054864048184) (lf 101165808402580)) (node (lf 3825655849) (lf 9150548925446248644652) (lf 3825655849) (lf 3825655849)) (node (lf 138003542139035) (lf 105015709368376) (lf 138003542139035) (lf 138003542139035)) (node (lf 1007735) (lf 7453223277486374420500) (lf 1007735) (lf 1007735))) (node (node (lf 1319057) (lf 7822176171160722800656) (lf 936857581124190278) (lf 1319057)) (node (lf 1614019) (lf 1135023662652096584) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 120952453169160) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 9003001981259928535060) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 7231925408891845099558) (lf 4630585349)) (node (lf 3020251173) (lf 9297996768450533867548) (lf 3020251173) (lf 3020251173)) (node (lf 113813078204559) (lf 122609640030220) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584161873) (lf 1098987168514752520) (lf 7584161873) (lf 7584161873))) (node (node (lf 10738606222) (lf 107213658587176) (lf 882803390479368242) (lf 10738606222)) (node (lf 1089973376620322978) (lf 1116985074618466344) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12544308438262509879364) (lf 1004413778718703654) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13872528070710125199416) (lf 990893079265738764) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 33537050976269) (lf 116553870278691) (lf 891816087292264508) (lf 33537050976269)) (node (lf 11585104750433446281258) (lf 8855274920576303972398) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 6241869853) (lf 1004417079266902084) (lf 6241869853) (lf 6241869853)) (node (lf 1958111) (lf 7674647256766074994708) (lf 1958111) (lf 1958111))) (node (node (lf 1026915284316102818) (lf 9150359758868735950864) (lf 111057923014730) (lf 1026915284316102818)) (node (lf 98531217785703672605851654) (lf 9150666037728258162766) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 81371108376584) (lf 6778560549) (lf 6778560549)) (node (lf 3522871) (lf 6936741473815424745508) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4765048839) (lf 3391869) (lf 9002893904764476096550) (lf 4765048839)) (node (lf 59927477723149) (lf 774711499716657192) (lf 59927477723149) (lf 59927477723149)) (node (lf 53331750412305) (lf 1004403881905946644) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 738671705165299724) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 837764099630121004) (lf 9002947954557074407474) (lf 12013756563)) (node (lf 7852236857) (lf 819749695013699628) (lf 7852236857) (lf 7852236857)) (node (lf 16443416725) (lf 891817740988891178) (lf 16443416725) (lf 16443416725)) (node (lf 16980599019) (lf 107759387836428) (lf 16980599019) (lf 16980599019))) (node (node (lf 990895282651873428) (lf 981901280086278228) (lf 103361341620284) (lf 990895282651873428)) (node (lf 4094124077) (lf 9298113871936450363438) (lf 4094124077) (lf 4094124077)) (node (lf 138553297944788) (lf 1099000917913403462) (lf 138553297944788) (lf 138553297944788)) (node (lf 17249050865) (lf 7305757411287486660628) (lf 17249050865) (lf 17249050865))) (node (node (lf 6715398561535624495238) (lf 9150404794865009737744) (lf 1098993765584830546) (lf 6715398561535624495238)) (node (lf 57729796874249) (lf 9298276037806919712880) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500754985) (lf 882796790993436680) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260741) (lf 7231952429390097743908) (lf 3260741) (lf 3260741)))) (node (node (node (lf 5033517067) (lf 878301992559493136) (lf 7231970447087142141994) (lf 5033517067)) (node (lf 131403384938639) (lf 9150368779262130241576) (lf 131403384938639) (lf 131403384938639)) (node (lf 131955422773392) (lf 860278799299035172) (lf 131955422773392) (lf 131955422773392)) (node (lf 139104933028069) (lf 765702099425329164) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1237139) (lf 1116987276527599660) (lf 882806689014251576) (lf 1237139)) (node (lf 11437512781245968597014) (lf 1080958476085690412) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 16711868629) (lf 1004418177570586674) (lf 16711868629) (lf 16711868629)) (node (lf 139105067245789) (lf 114356457701388) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826971) (lf 138551552344160) (lf 8117504248913009967172) (lf 1826971)) (node (lf 139100905906333) (lf 927841585239539766) (lf 139100905906333) (lf 139100905906333)) (node (lf 106390194929471084095471648) (lf 1099000919389798492) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293453) (lf 891794097059708948) (lf 3293453) (lf 3293453))) (node (node (lf 2751766537) (lf 9150539902853831098384) (lf 2751766537) (lf 2751766537)) (node (lf 7315529803) (lf 122608163454984) (lf 7315529803) (lf 7315529803)) (node (lf 16040943787) (lf 990889780730806280) (lf 16040943787) (lf 16040943787)) (node (lf 3162451) (lf 7674728330355460833316) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 8117513238520078680100) (lf 1138823)) (node (lf 96218878664843) (lf 6420241642551826022428) (lf 96218878664843) (lf 96218878664843)) (node (lf 1695823) (lf 122606955347980) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 891820483057057800) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 963877533110681628) (lf 7674674294856513683506) (lf 11745222795)) (node (lf 335889) (lf 7896161319033439420456) (lf 335889) (lf 335889)) (node (lf 8929188018558074372242) (lf 122606553235492) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781975) (lf 846770192460890124) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 107214598307894) (lf 101162318364728) (lf 6107389979)) (node (lf 991289) (lf 9150566939844758159404) (lf 991289) (lf 991289)) (node (lf 9224371956933029675162) (lf 882810542942093372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 738671709728833556) (lf 2105595) (lf 2105595))) (node (node (lf 417827) (lf 8855193839290336739344) (lf 108858899759174) (lf 417827)) (node (lf 1613893) (lf 1080983764853276744) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 738671705165299720) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 6272640672762163413028) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3244397) (lf 828753597881057318) (lf 2483200005)) (node (lf 24741897609229) (lf 1134992876326420508) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297806) (lf 12818677772) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140753663541456) (lf 945870276460675080) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 114359947894926) (lf 963877533915988008) (lf 7748524321546269409330) (lf 114359947894926)) (node (lf 4094107699) (lf 9298275998224501112872) (lf 4094107699) (lf 4094107699)) (node (lf 14295916741) (lf 1004423674323501094) (lf 14295916741) (lf 14295916741)) (node (lf 17249018101) (lf 882808885621522444) (lf 17249018101) (lf 17249018101))) (node (node (lf 85837127663781805736230924) (lf 13087014984) (lf 7748542341442337062972) (lf 85837127663781805736230924)) (node (lf 138001394393267) (lf 95663954657326) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555767837) (lf 107764958167108) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105473) (lf 9002812830075578630164) (lf 2105473) (lf 2105473))) (node (node (lf 1368103) (lf 783705504831881232) (lf 945870277937086544) (lf 1368103)) (node (lf 1035941177349128326) (lf 9298140914424935563348) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 134155788124324) (lf 801730896981164040) (lf 134155788124324) (lf 134155788124324)) (node (lf 3506491) (lf 6789203550022498926628) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 9002920926362240368678) (lf 13355901063)) (node (lf 11611226276) (lf 8043555127638289121320) (lf 11611226276) (lf 11611226276)) (node (lf 5436416017) (lf 891817739512496148) (lf 5436416017) (lf 5436416017)) (node (lf 16309182643) (lf 828743699054886924) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 927848737165393964) (lf 9003001997752602951730) (lf 1220629)) (node (lf 4093943829) (lf 819749696624312364) (lf 4093943829) (lf 4093943829)) (node (lf 134704470204565) (lf 122606955888682) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846250171) (lf 108858631045132) (lf 16846250171) (lf 16846250171))) (node (node (lf 221207) (lf 1135023667417153620) (lf 7674737355146901635140) (lf 221207)) (node (lf 8389107771) (lf 8855419035764380090414) (lf 8389107771) (lf 8389107771)) (node (lf 138553297895580) (lf 122609103372362) (lf 138553297895580) (lf 138553297895580)) (node (lf 3195139) (lf 846758100785922068) (lf 3195139) (lf 3195139))) (node (node (lf 8486322024707295297670) (lf 927820693310603280) (lf 134148204101736) (lf 8486322024707295297670)) (node (lf 7181295691) (lf 105013292728328) (lf 7181295691) (lf 7181295691)) (node (lf 108807751488355205487820872) (lf 91266713174024) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3211591) (lf 8117396144929766834212) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13624369291) (lf 954870333050617872) (lf 9002857878166480322602) (lf 13624369291)) (node (lf 1071961176664227982) (lf 8855256902879259574312) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618231379) (lf 860285396368900132) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040563618513108) (lf 882795691481792524) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12282159251) (lf 878301994572759086) (lf 7748524324844804292664) (lf 12282159251)) (node (lf 135802102669491) (lf 7896134299634698403884) (lf 135802102669491) (lf 135802102669491)) (node (lf 16644751572) (lf 122607492759602) (lf 16644751572) (lf 16644751572)) (node (lf 141304224719037) (lf 120953259130892) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1564815) (lf 6198808649475800924176) (lf 945863680867319876) (lf 1564815)) (node (lf 138551150084252) (lf 981884780768084022) (lf 138551150084252) (lf 138551150084252)) (node (lf 942183) (lf 134153237332076) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 8117477200926966628372) (lf 3391773) (lf 3391773))) (node (node (lf 57727112224777) (lf 1080943082923098128) (lf 57727112224777) (lf 57727112224777)) (node (lf 5033730061) (lf 122608834625544) (lf 5033730061) (lf 5033730061)) (node (lf 7584194667) (lf 891813885987192840) (lf 7584194667) (lf 7584194667)) (node (lf 3342675) (lf 7453376408669798318116) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 990882084955062308) (lf 1335435)) (node (lf 102816082649227) (lf 774704904257503260) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929465358) (lf 122608163454988) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 990899676335603720) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968591) (lf 1116999920441557020) (lf 7231970451485188653106) (lf 13892968591)) (node (lf 1466419) (lf 9298113868637915480104) (lf 1466419) (lf 1466419)) (node (lf 64327672045651) (lf 860285396503117862) (lf 64327672045651) (lf 64327672045651)) (node (lf 2039929) (lf 891810587452260364) (lf 2039929) (lf 2039929))) (node (node (lf 14698127515) (lf 107214866546746) (lf 7453367414664683094076) (lf 14698127515)) (node (lf 136901614297257) (lf 1135001672419639340) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555817045) (lf 1004418178241675324) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105535) (lf 747678909252026388) (lf 2105535) (lf 2105535))) (node (node (lf 1466531) (lf 6715389541134645952528) (lf 8117504252211544850506) (lf 1466531)) (node (lf 125358554259650) (lf 1117024657037197384) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315726437) (lf 828743699054886920) (lf 7315726437) (lf 7315726437)) (node (lf 3359023) (lf 7231871364596804927524) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 7674692302657953431590) (lf 13221666949)) (node (lf 3020201997) (lf 9298113862040845713436) (lf 3020201997) (lf 3020201997)) (node (lf 5436465225) (lf 860277698713649172) (lf 5436465225) (lf 5436465225)) (node (lf 7852679251) (lf 1098992666072973320) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 1116985077504344104) (lf 7748542335944778924082) (lf 5570207763)) (node (lf 4094058533) (lf 7600842279266732589100) (lf 4094058533) (lf 4094058533)) (node (lf 134705007206611) (lf 1098983323579875366) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153058410315284664) (lf 103361072824332) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914654638229) (lf 954876383787122766) (lf 9002920938456868274236) (lf 103914654638229)) (node (lf 138001260044443) (lf 7822347324439237607470) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369941) (lf 1098986074036666436) (lf 8389369941) (lf 8389369941)) (node (lf 1056893) (lf 7453313349478921994260) (lf 1056893) (lf 1056893))) (node (node (lf 88859811120682653817520134) (lf 8043564121643404345360) (lf 990906274479308880) (lf 88859811120682653817520134)) (node (lf 57729259987013) (lf 9150666041026793046100) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 891802890870751240) (lf 7047274535) (lf 7047274535)) (node (lf 3408193) (lf 7453286336677250744356) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740061023700435124228) (lf 3539327) (lf 91266713714726) (lf 9740061023700435124228)) (node (lf 3154468903) (lf 9297933724652820332584) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 1004413777510744084) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727597867093) (lf 909808493555515404) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537312403) (lf 981879287706239020) (lf 7231970454783723536440) (lf 10537312403)) (node (lf 11363716799950966112292) (lf 837764095133827116) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 12618104422856248672326) (lf 1004403883919212594) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329366109) (lf 945866977925742604) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319067) (lf 1117010368419266646) (lf 9002902928456405270596) (lf 1319067)) (node (lf 1024061) (lf 1135002771931267118) (lf 1024061) (lf 1024061)) (node (lf 778327) (lf 1098992671106433104) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 7453367392674450538516) (lf 3293443) (lf 3293443))) (node (node (lf 22542605918217) (lf 79171280240656) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 105014500835336) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807751488355205353373736) (lf 93465468026888) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3457353) (lf 7231970443788607258660) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1946263563) (lf 1080971122617221136) (lf 891806191687614506) (lf 1946263563)) (node (lf 7583686701) (lf 8855274917277769089064) (lf 7583686701) (lf 7583686701)) (node (lf 102158438020456222141603906) (lf 882810541331480612) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135041812513980628) (lf 945846087204503564) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14429905047) (lf 954870335063883822) (lf 909828287046959160) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 9298086849239174463532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278171) (lf 882810542673657912) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153060609606975676) (lf 134148204068876) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 2214830097) (lf 702640713149677584) (lf 9003002007648207601732) (lf 2214830097)) (node (lf 499769) (lf 1135009369000837178) (lf 499769) (lf 499769)) (node (lf 1925349) (lf 91262015340552) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 8117504222524730900500) (lf 3440927) (lf 3440927))) (node (node (lf 57728185999369) (lf 9298239956233342550032) (lf 57728185999369) (lf 57728185999369)) (node (lf 6241787973) (lf 122610311200776) (lf 6241787973) (lf 6241787973)) (node (lf 7315693613) (lf 990893079265738760) (lf 7315693613) (lf 7315693613)) (node (lf 3359063) (lf 891802893421166628) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 155659) (lf 3359067) (lf 909817291930681380) (lf 155659)) (node (lf 101166412513444) (lf 756690504137375772) (lf 101166412513444) (lf 101166412513444)) (node (lf 7315529741) (lf 105013292728332) (lf 7315529741) (lf 7315529741)) (node (lf 7584210991) (lf 891816085010481160) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 878297595318222876) (lf 990885383758381098) (lf 1171471)) (node (lf 925743) (lf 981877083783888936) (lf 925743) (lf 925743)) (node (lf 120410953392339) (lf 1004413778584485924) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986667575) (lf 801731996492808204) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319061) (lf 1116999921649516590) (lf 936849884811231288) (lf 1319061)) (node (lf 1515577) (lf 9298113870836938735660) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 1004413779926663224) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056891) (lf 6936714443421567451156) (lf 1056891) (lf 1056891))) (node (node (lf 794657) (lf 6862945479326081286160) (lf 909835983359918150) (lf 794657)) (node (lf 581699) (lf 1080977167783411784) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 108856348868616) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 945837292856688660) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3178857) (lf 1098968476817391652) (lf 872488965)) (node (lf 8633913990596238000266) (lf 9297942725255005323292) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405666967751) (lf 111063492804620) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194665) (lf 936857579513495560) (lf 7584194665) (lf 7584194665))) (node (node (lf 5435957261) (lf 819747502097350696) (lf 7305793456577180106802) (lf 5435957261)) (node (lf 133602945163411) (lf 9150566937645734903848) (lf 133602945163411) (lf 133602945163411)) (node (lf 51132995510293) (lf 882810541465698342) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515448) (lf 882806686598234124) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698373275) (lf 1116999922454822970) (lf 882808888305942588) (lf 14698373275)) (node (lf 33539064487979) (lf 8855256906177794457646) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605909) (lf 909834889686761540) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023663) (lf 7231925398996240449556) (lf 2023663) (lf 2023663))) (node (node (lf 125905424130181) (lf 7895981161854204739600) (lf 990902975675990090) (lf 125905424130181)) (node (lf 1630279) (lf 981897974907617358) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 945837291111350280) (lf 7315693637) (lf 7315693637)) (node (lf 3359031) (lf 747687705345048612) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543577607) (lf 3539321) (lf 7674728331454972461094) (lf 1543577607)) (node (lf 33538124849165) (lf 6420241649148895789096) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843434569) (lf 860285395295158292) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846332147) (lf 7248609288) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161191059) (lf 878297596391964716) (lf 7748569357542543196210) (lf 14161191059)) (node (lf 7852154901) (lf 9150368781461153497132) (lf 7852154901) (lf 7852154901)) (node (lf 14832803989) (lf 1004406082405629994) (lf 14832803989) (lf 14832803989)) (node (lf 8255266907) (lf 936856480001851404) (lf 8255266907) (lf 8255266907))) (node (node (lf 990879889489084564) (lf 1117005970372755534) (lf 9002956967253887303740) (lf 990879889489084564)) (node (lf 9224227823600260169882) (lf 954858784957300782) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733455517) (lf 1004423676470984774) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056881) (lf 828743702544842772) (lf 1056881) (lf 1056881))) (node (node (lf 127005875314855) (lf 819734301850910736) (lf 990907373990936658) (lf 127005875314855)) (node (lf 57729796874309) (lf 9298239996915272777818) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 90167201529864) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 801730900873592868) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138699) (lf 878296495001272336) (lf 6936804527508742930474) (lf 1138699)) (node (lf 96218744414351) (lf 7895990182247599030312) (lf 96218744414351) (lf 96218744414351)) (node (lf 16107839694) (lf 105013293416468) (lf 16107839694) (lf 16107839694)) (node (lf 139104933028083) (lf 81371108376588) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 954848892909928580) (lf 1080958479508570156) (lf 7674728341350577111096) (lf 954848892909928580)) (node (lf 30239992635415) (lf 954857684640268332) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430036119) (lf 1004411580500721714) (lf 14430036119) (lf 14430036119)) (node (lf 114852675792889672121417788) (lf 945870276460675084) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269911) (lf 1135026965952036954) (lf 909834884116725828) (lf 1269911)) (node (lf 103916399599773) (lf 100062001168438) (lf 103916399599773) (lf 103916399599773)) (node (lf 12987084341976450695248) (lf 120959097700444) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3293449) (lf 7453376399873705295892) (lf 3293449) (lf 3293449))) (node (node (lf 57728185999399) (lf 927820694518611984) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634058124478159274122) (lf 122607492284424) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 891810587452260360) (lf 7315742763) (lf 7315742763)) (node (lf 3440975) (lf 9002857874867945439268) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 936838889426518052) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 8855193845887406506012) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315628045) (lf 105014500835340) (lf 7315628045) (lf 7315628045)) (node (lf 16175194319) (lf 103361072824328) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 107212853280796) (lf 6936804531906789441586) (lf 9731956871)) (node (lf 368657) (lf 1134999473396187176) (lf 368657) (lf 368657)) (node (lf 133605092909203) (lf 1004423674189283364) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130743) (lf 91266713174028) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 954870335600754742) (lf 990893080071340088) (lf 1269787)) (node (lf 8120639543) (lf 9298122878036193493036) (lf 8120639543) (lf 8120639543)) (node (lf 120410684874907) (lf 122607895412792) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007727) (lf 7674584206371291693076) (lf 1007727) (lf 1007727))) (node (node (lf 303139) (lf 7895963147455695224848) (lf 936857581392625734) (lf 303139)) (node (lf 1630403) (lf 117654187327560) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 6979420168) (lf 1925315) (lf 1925315)) (node (lf 3227943) (lf 81371109064724) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 801732000385220646) (lf 1409392645)) (node (lf 4094009387) (lf 85768350007324) (lf 4094009387) (lf 4094009387)) (node (lf 131405532717199) (lf 122610311200780) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541456) (lf 111057654333448) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 114359947894926) (lf 927848736896958504) (lf 882803390747803698) (lf 114359947894926)) (node (lf 1089971177395601554) (lf 1134999473396383784) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12544200348022960848916) (lf 1004417077253636134) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130805) (lf 101162049536012) (lf 16712130805) (lf 16712130805))) (node (node (lf 51129237020685) (lf 116561319460936) (lf 891816087560699964) (lf 51129237020685)) (node (lf 11585104750433446281242) (lf 927837185985019950) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 68725718605853) (lf 945863686705791044) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 8117369114535909539860) (lf 1958079) (lf 1958079))) (node (node (lf 8412490009117514285188) (lf 9297933711458680799248) (lf 1098989367538286666) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 8855401042256591503444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 1098959680723648520) (lf 16443547845) (lf 16443547845)) (node (lf 3359035) (lf 7305676355290286866468) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 891803992664358950) (lf 11208351879)) (node (lf 103915460059301) (lf 7600833269868454576168) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843434513) (lf 1004406080929234964) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 747678904554258444) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 94568939323436) (lf 945853785262669874) (lf 14161240211)) (node (lf 3825508373) (lf 7600878308063751618604) (lf 3825508373) (lf 3825508373)) (node (lf 134705007206597) (lf 1004423674591936554) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980599003) (lf 1098986069003108364) (lf 16980599003) (lf 16980599003))) (node (node (lf 990895282853224596) (lf 116561319559252) (lf 1098981670956892220) (lf 990895282853224596)) (node (lf 4094124061) (lf 963865984212058158) (lf 4094124061) (lf 4094124061)) (node (lf 121510666338460) (lf 1004423676739420234) (lf 121510666338460) (lf 121510666338460)) (node (lf 17249018097) (lf 7453331363877431509012) (lf 17249018097) (lf 17249018097))) (node (node (lf 8486322024707362447522) (lf 837748700360425488) (lf 120953527664732) (lf 8486322024707362447522)) (node (lf 12101532530700077023240) (lf 105014501302310) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 66528037642313) (lf 936839987327189000) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293509) (lf 7453313358275015016484) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11476787339) (lf 878304191582781456) (lf 7453331375972059414570) (lf 11476787339)) (node (lf 855780147877691534) (lf 9297942731852075089960) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131955422773392) (lf 1004393987374891044) (lf 131955422773392) (lf 131955422773392)) (node (lf 139104933028053) (lf 801730896981164044) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237127) (lf 1116999921515298860) (lf 882806689282687032) (lf 1237127)) (node (lf 11437512780695877238806) (lf 1116987273641525292) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1761493) (lf 1004423675128807474) (lf 1761493) (lf 1761493)) (node (lf 139105067245757) (lf 1098992666072973324) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1237135) (lf 1117024662070427760) (lf 936856481612562500) (lf 1237135)) (node (lf 103916332482716) (lf 8855392018564662329398) (lf 103916332482716) (lf 103916332482716)) (node (lf 12987084341976450596896) (lf 12818677864) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3490065) (lf 891794097328144404) (lf 3490065) (lf 3490065))) (node (node (lf 7046766629) (lf 9298113855443775946768) (lf 7046766629) (lf 7046766629)) (node (lf 5436432397) (lf 107764957872136) (lf 5436432397) (lf 5436432397)) (node (lf 16846250187) (lf 97863514603528) (lf 16846250187) (lf 16846250187)) (node (lf 3195219) (lf 882795693897973796) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 945846088681275428) (lf 1204359)) (node (lf 129204361732267) (lf 6715389547731715719196) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535523139655) (lf 105015306240012) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 909834881834975240) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 981891931620196380) (lf 828760194950823986) (lf 13892706443)) (node (lf 925737) (lf 954855486422417448) (lf 925737) (lf 925737)) (node (lf 8929206032956583854226) (lf 1098983323445657636) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781943) (lf 93465736462348) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 1080971125167358006) (lf 1098979471933636664) (lf 10537361555)) (node (lf 8120639529) (lf 9298140892434703007788) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029609626) (lf 1004410481660166204) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105591) (lf 738671709997269012) (lf 2105591) (lf 2105591))) (node (node (lf 1351843) (lf 9150341744470226436112) (lf 1098987168515031110) (lf 1351843)) (node (lf 5704851525) (lf 131948912312392) (lf 5704851525) (lf 5704851525)) (node (lf 1597603) (lf 747678904554258440) (lf 1597603) (lf 1597603)) (node (lf 3195179) (lf 6567788577942053109796) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 828753598149492774) (lf 4630683653)) (node (lf 59926403964965) (lf 8043735265026314502172) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125265038) (lf 14966161420) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140753663541456) (lf 990906273405468680) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13959954577) (lf 981891932425502760) (lf 8117459203021131530290) (lf 13959954577)) (node (lf 3825623077) (lf 6715398563727063498796) (lf 3825623077) (lf 3825623077)) (node (lf 16443416787) (lf 105014501376038) (lf 16443416787) (lf 16443416787)) (node (lf 141303956283577) (lf 909830483788398604) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 103914386186389) (lf 131954482479176) (lf 8117477222917199183932) (lf 103914386186389)) (node (lf 103916399583387) (lf 1080959575597318190) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389402717) (lf 122608700686404) (lf 8389402717) (lf 8389402717)) (node (lf 8658067577) (lf 6936804515414115024916) (lf 8658067577) (lf 8658067577))) (node (node (lf 30239724216359) (lf 7600842263873569800208) (lf 945870278205522000) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 1080980466318442580) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 828752495148040200) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 6936777502612443775012) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3408255) (lf 936839988938145830) (lf 13356032135)) (node (lf 12617883818) (lf 774711501327269928) (lf 12617883818) (lf 12617883818)) (node (lf 7584096337) (lf 1004411578487455764) (lf 7584096337) (lf 7584096337)) (node (lf 9224480056519836713138) (lf 846758097832804364) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5704425491) (lf 954870334929666092) (lf 97863783481394) (lf 5704425491)) (node (lf 7852236837) (lf 8855256905078282829868) (lf 7852236837) (lf 7852236837)) (node (lf 9003002017000365523092) (lf 1098983323848310826) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846119099) (lf 108858899480588) (lf 16846119099) (lf 16846119099))) (node (node (lf 221199) (lf 981902379597906006) (lf 8117459212916736180292) (lf 221199)) (node (lf 68723570860061) (lf 9150566940944269787182) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 1099000918181838922) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 846758101054357524) (lf 3219847) (lf 3219847))) (node (node (lf 1384489) (lf 954842291477479440) (lf 1384489) (lf 1384489)) (node (lf 7181393995) (lf 122605478772744) (lf 7181393995) (lf 7181393995)) (node (lf 108807751488355205487820840) (lf 1098969576328445960) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260743) (lf 828752498369429540) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13624500363) (lf 963877532305375248) (lf 7305793452179133595690) (lf 13624500363)) (node (lf 3154485289) (lf 9150404808059149271080) (lf 3154485289) (lf 3154485289)) (node (lf 63227757764691) (lf 1004400584444756004) (lf 63227757764691) (lf 63227757764691)) (node (lf 1135043461982863588) (lf 891802890870751244) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429642899) (lf 878304193596047406) (lf 8117459206319666413624) (lf 14429642899)) (node (lf 135802102669479) (lf 927836087681400876) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 1098983324385181746) (lf 1794139) (lf 1794139)) (node (lf 141304224522429) (lf 120953527566348) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1826959) (lf 6346382602065745772560) (lf 945863681135755332) (lf 1826959)) (node (lf 1564859) (lf 1116992771199860790) (lf 1564859) (lf 1564859)) (node (lf 942187) (lf 134155384815724) (lf 942187) (lf 942187)) (node (lf 3490077) (lf 909808495569223700) (lf 3490077) (lf 3490077))) (node (node (lf 3825541129) (lf 1116971880478933008) (lf 3825541129) (lf 3825541129)) (node (lf 7315628107) (lf 122609103093768) (lf 7315628107) (lf 7315628107)) (node (lf 8389501035) (lf 909828284765110280) (lf 8389501035) (lf 8389501035)) (node (lf 3391829) (lf 7674737337554715590692) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597579) (lf 3162467) (lf 990882085223497764) (lf 1597579)) (node (lf 129205167055019) (lf 8855211860285916020764) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929432590) (lf 107764957872140) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 107759119400968) (lf 1974385) (lf 1974385))) (node (node (lf 7600842263877932630150) (lf 1135014318951071772) (lf 7674692309255023198258) (lf 7600842263877932630150)) (node (lf 3959873587) (lf 963862685677174824) (lf 3959873587) (lf 3959873587)) (node (lf 51132995624981) (lf 1004400584578973734) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528440393833) (lf 97863514603532) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12550627475) (lf 927848738104918074) (lf 7674728343549600366652) (lf 12550627475)) (node (lf 16711622839) (lf 9150666019036560490540) (lf 16711622839) (lf 16711622839)) (node (lf 6510321755) (lf 122608163848252) (lf 6510321755) (lf 6510321755)) (node (lf 2056439) (lf 765693307493105684) (lf 2056439) (lf 2056439))) (node (node (lf 1351717) (lf 6862963493724590800912) (lf 936859780415881290) (lf 1351717)) (node (lf 116561454579844) (lf 1135039055815114824) (lf 116561454579844) (lf 116561454579844)) (node (lf 7852597349) (lf 846758097832804360) (lf 7852597349) (lf 7852597349)) (node (lf 3211569) (lf 7453232293481722200100) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 846767996659007526) (lf 13221798021)) (node (lf 7315234853) (lf 981870487116922908) (lf 7315234853) (lf 7315234853)) (node (lf 6510223439) (lf 1004392886789505044) (lf 6510223439) (lf 6510223439)) (node (lf 7852679219) (lf 115455700910088) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 1116999921246863400) (lf 8117477217419641045042) (lf 5570453523)) (node (lf 4094058517) (lf 7822203208151649861676) (lf 4094058517) (lf 4094058517)) (node (lf 121510330785941) (lf 1099000915765919782) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056315) (lf 103361341259788) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682645) (lf 963883583041880142) (lf 936852083566051388) (lf 121506840682645)) (node (lf 7010609527555859234970) (lf 927837187193028654) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241820701) (lf 1099000917779185732) (lf 6241820701) (lf 6241820701)) (node (lf 8658034801) (lf 7674674278363839266836) (lf 8658034801) (lf 8658034801))) (node (node (lf 100617059377319) (lf 783705506442493968) (lf 9003002014245277368400) (lf 100617059377319)) (node (lf 40136939708425) (lf 9298239993616737894484) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 909817289648668680) (lf 6912794663) (lf 6912794663)) (node (lf 3440961) (lf 7674647265562168016932) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205138888510980100) (lf 878287698908119056) (lf 1098969576328986662) (lf 9740205138888510980100)) (node (lf 3154468879) (lf 6862972514117985091624) (lf 3154468879) (lf 3154468879)) (node (lf 53331750363153) (lf 936853735786283028) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389599349) (lf 936830091722391564) (lf 8389599349) (lf 8389599349))) (node (node (lf 14295408787) (lf 981891932693938220) (lf 846777892263657528) (lf 14295408787)) (node (lf 11363716799950563344404) (lf 8855274919476792344620) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 12618104422856248672278) (lf 1004406082942500914) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329366077) (lf 990902974870536204) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319063) (lf 1135024766928781398) (lf 7674755369545411149892) (lf 1319063)) (node (lf 4094009373) (lf 9150666020136072118318) (lf 4094009373) (lf 4094009373)) (node (lf 778319) (lf 1004423677276291154) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 7674728321559367811092) (lf 3326211) (lf 3326211))) (node (node (lf 57727112241189) (lf 1080943082922901520) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173398212802) (lf 122606686879752) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925227) (lf 93465736462344) (lf 1925227) (lf 1925227)) (node (lf 3162443) (lf 7674692301558441803812) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1946296333) (lf 1116999919636250640) (lf 891806191956049962) (lf 1946296333)) (node (lf 385065) (lf 9150422822457658785832) (lf 385065) (lf 385065)) (node (lf 102157552558725185994768402) (lf 1004410480049553444) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135043461982748884) (lf 990882084149297164) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12416376981) (lf 963877534318641198) (lf 9002920936257845018680) (lf 12416376981)) (node (lf 9076653869361651925158) (lf 8043735273822407524396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626072694859) (lf 1004410481391730744) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345000124) (lf 134148204101644) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270365) (lf 8855139796094808195088) (lf 107759388131396) (lf 270365)) (node (lf 466977) (lf 927843784262795322) (lf 466977) (lf 466977)) (node (lf 1990885) (lf 97859890413576) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 936830093333495828) (lf 3490079) (lf 3490079))) (node (node (lf 101716168335525) (lf 9298275985030361579536) (lf 101716168335525) (lf 101716168335525)) (node (lf 7315529797) (lf 12818677768) (lf 7315529797) (lf 7315529797)) (node (lf 8389500973) (lf 101162049536008) (lf 8389500973) (lf 8389500973)) (node (lf 3408215) (lf 9002902910864219226148) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 9002920925262728740900) (lf 77978150488493595035746308)) (node (lf 12349415590) (lf 7822176177757792567324) (lf 12349415590) (lf 12349415590)) (node (lf 7315628101) (lf 122605478772748) (lf 7315628101) (lf 7315628101)) (node (lf 7449731119) (lf 909830483788398600) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301739535) (lf 878301993364799516) (lf 93465736970282) (lf 5301739535)) (node (lf 7583686673) (lf 92365419773992) (lf 7583686673) (lf 7583686673)) (node (lf 133604958691475) (lf 1004417077119418404) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712130803) (lf 828753594659684364) (lf 16712130803) (lf 16712130803))) (node (node (lf 1515669) (lf 1135014320159031342) (lf 9002947957855609290808) (lf 1515669)) (node (lf 466999) (lf 963864884700430380) (lf 466999) (lf 466999)) (node (lf 138003542139083) (lf 945860937456959544) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 7231862348601457147924) (lf 1056887) (lf 1056887))) (node (node (lf 1319069) (lf 756683907067609104) (lf 7748569368537659473990) (lf 1319069)) (node (lf 614467) (lf 1080980466318344264) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 111055640559624) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 990873288862040084) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3211625) (lf 6936741474914936373286) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 837755297430192156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858267791) (lf 122609103093772) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194641) (lf 108858631045128) (lf 7584194641) (lf 7584194641))) (node (node (lf 5435957257) (lf 878301994170105896) (lf 7453367409167124955186) (lf 5435957257)) (node (lf 133603213598867) (lf 9298140890235679752232) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045589) (lf 1004410480183771174) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872496543863466164280) (lf 909828284765110284) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8043618171440365453450) (lf 1135014320964337722) (lf 9002893916859104002108) (lf 8043618171440365453450)) (node (lf 67623924949035) (lf 9150404811357684154414) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398294557) (lf 1004413780731969604) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023647) (lf 7305712375291212873748) (lf 2023647) (lf 2023647))) (node (node (lf 125905692565637) (lf 774698307187736592) (lf 990902975944425546) (lf 125905692565637)) (node (lf 47834058006599) (lf 1080977167783559246) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 990873288056143880) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 9002758795676143108132) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 882796793409601574) (lf 2617319431)) (node (lf 59927477723173) (lf 6715389554328785485864) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535523123217) (lf 1004400583371014164) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662547) (lf 134148204068872) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 819749701120606252) (lf 8117504239017405317170) (lf 12013723795)) (node (lf 4094107685) (lf 9297942734051098345516) (lf 4094107685) (lf 4094107685)) (node (lf 16443416773) (lf 882810541734133802) (lf 16443416773) (lf 16443416773)) (node (lf 8255135803) (lf 990899676335603724) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117414157133615939732) (lf 1135020368882270286) (lf 990895279094595644) (lf 8117414157133615939732)) (node (lf 1548349) (lf 8855392014166615818286) (lf 1548349) (lf 1548349)) (node (lf 139103053766813) (lf 108864469827654) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056865) (lf 9002839851673342902292) (lf 1056865) (lf 1056865))) (node (node (lf 127004935774343) (lf 819734303461523472) (lf 9003002015344788996178) (lf 127004935774343)) (node (lf 44535120437257) (lf 1117024657037197408) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 1098968476816801800) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 9002812838871671652388) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2885787659) (lf 878297594512916496) (lf 7231952432688632627242) (lf 2885787659)) (node (lf 131403384971431) (lf 783718700582027304) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027440272) (lf 122605479493652) (lf 14027440272) (lf 14027440272)) (node (lf 136905641320661) (lf 1098959680723648524) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1237015) (lf 1080958476085649452) (lf 7748515317645549535288) (lf 1237015)) (node (lf 11437512781245968695334) (lf 963864884029227052) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 135804116066455) (lf 909832140035276850) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852565098911132447113276) (lf 990906273405468684) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269903) (lf 131954482479200) (lf 9002920942854914785348) (lf 1269903)) (node (lf 139100906021037) (lf 1080963973643829302) (lf 139100906021037) (lf 139100906021037)) (node (lf 12986944728738600452128) (lf 122610311299164) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326217) (lf 7674737328758622568468) (lf 3326217) (lf 3326217))) (node (node (lf 57727112241161) (lf 8855364976076177129488) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436432453) (lf 105015708942344) (lf 5436432453) (lf 5436432453)) (node (lf 7181262891) (lf 909824986230177800) (lf 7181262891) (lf 7181262891)) (node (lf 3457359) (lf 7305793448880598712356) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 936838889694953508) (lf 1335429)) (node (lf 90068884532266470469812234) (lf 9150341751067296202780) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12249124504285802479684) (lf 122606686879756) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16175194287) (lf 103361341259784) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 927848736091652124) (lf 7231952437086679138354) (lf 11745239183)) (node (lf 925741) (lf 7822347321140702724136) (lf 925741) (lf 925741)) (node (lf 8929206034056162730178) (lf 105014367158308) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880279) (lf 1098969576328445964) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959660571) (lf 963877534855512118) (lf 990893080339775544) (lf 3959660571)) (node (lf 66524279136297) (lf 981879283209945132) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675210) (lf 1098983324787834936) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 7748371182666264117268) (lf 974959) (lf 974959))) (node (node (lf 319523) (lf 8043537100045640073232) (lf 9002947965552190685254) (lf 319523)) (node (lf 1663171) (lf 1080981565829988424) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 7247855624) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 1098959680724336660) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3178861) (lf 6936804525309719674918) (lf 2483134469)) (node (lf 3020251149) (lf 1080949679992668188) (lf 3020251149) (lf 3020251149)) (node (lf 8781650092566125297862) (lf 12818645004) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17181843694) (lf 111057922768904) (lf 17181843694) (lf 17181843694))) (node (node (lf 13959831694) (lf 954855485616750627) (lf 9002893911361545863218) (lf 13959831694)) (node (lf 1089973376418857106) (lf 9150666016837537234984) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12544308438262509879316) (lf 1004418176765280294) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905775554745) (lf 101162317971468) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663781805736280084) (lf 117660831105096) (lf 9002902924058358759484) (lf 85837127663781805736280084)) (node (lf 103916399648939) (lf 954858784151896110) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321749) (lf 1004418178778546244) (lf 6510321749) (lf 6510321749)) (node (lf 1827007) (lf 801722104512135188) (lf 1827007) (lf 1827007))) (node (node (lf 1026913085091496068) (lf 6715398548333900709904) (lf 1098989367538319434) (lf 1026913085091496068)) (node (lf 1035945575865442498) (lf 981901273442500692) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443547813) (lf 747687700647411720) (lf 16443547813) (lf 16443547813)) (node (lf 3391803) (lf 765702103586127908) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3539325) (lf 9002902911963730853926) (lf 13355835527)) (node (lf 103365704237220) (lf 7822194198753371848744) (lf 103365704237220) (lf 103365704237220)) (node (lf 6510223433) (lf 882810540257738772) (lf 6510223433) (lf 6510223433)) (node (lf 16846315731) (lf 765693303332175884) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161436819) (lf 107213927022636) (lf 990889781536456754) (lf 14161436819)) (node (lf 7852204069) (lf 7896026213243641315372) (lf 7852204069) (lf 7852204069)) (node (lf 121510330671253) (lf 105014769811498) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980598971) (lf 936857579513495564) (lf 16980598971) (lf 16980598971))) (node (node (lf 270359) (lf 1080980471888609364) (lf 1098981670956924988) (lf 270359)) (node (lf 8389107771) (lf 8855401021365870575662) (lf 8389107771) (lf 8389107771)) (node (lf 1135028616763703452) (lf 122609103339594) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3162371) (lf 7674692292762348781588) (lf 3162371) (lf 3162371))) (node (node (lf 8486285992611741450374) (lf 837748701971038224) (lf 1098999263142936668) (lf 8486285992611741450374)) (node (lf 1663051) (lf 12817891336) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 990883183660941320) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342661) (lf 7674674287159932289060) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13624270987) (lf 107212047974416) (lf 7674692304856976687146) (lf 13624270987)) (node (lf 1071961176664260774) (lf 819747495990444072) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16107839632) (lf 860280998322323492) (lf 16107839632) (lf 16107839632)) (node (lf 136905641205973) (lf 828752495148040204) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1499287) (lf 1135001675037114412) (lf 9002893914660080746552) (lf 1499287)) (node (lf 101717107957927) (lf 1135001672419442732) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040023) (lf 105015306682418) (lf 2040023) (lf 2040023)) (node (lf 139105067049149) (lf 990907372917112844) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564823) (lf 1135039060579942512) (lf 936856481880997956) (lf 1564823)) (node (lf 138551150198956) (lf 9150539923744552026166) (lf 138551150198956) (lf 138551150198956)) (node (lf 843877) (lf 14966161512) (lf 843877) (lf 843877)) (node (lf 3178773) (lf 9002902902068126203924) (lf 3178773) (lf 3178773))) (node (node (lf 31338833158153) (lf 8855401004873196158992) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241738821) (lf 122608700391432) (lf 6241738821) (lf 6241738821)) (node (lf 16846250155) (lf 1098976173398310920) (lf 16846250155) (lf 16846250155)) (node (lf 3277139) (lf 882795694166409252) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 945846088949710884) (lf 1597575)) (node (lf 102815948431499) (lf 6862963500321660567580) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929465414) (lf 122607492284428) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911023) (lf 936856480001851400) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 107212853477404) (lf 828760195219259442) (lf 11745222791)) (node (lf 925713) (lf 8855392010868080934952) (lf 925713) (lf 925713)) (node (lf 8929206034056095482002) (lf 1099000915631702052) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 1098971775351734284) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 1116999922186387510) (lf 1098979471933669432) (lf 10537361547)) (node (lf 8120639529) (lf 1080958476085887020) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956382669815962) (lf 1004411581171810364) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 9002749779680795328532) (lf 2105583) (lf 2105583))) (node (node (lf 1368227) (lf 9297915697060171284496) (lf 1098987168515063878) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 136347495694408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 765693303332175880) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309867) (lf 6789149506826970382372) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 7231970444888118886438) (lf 4630814725)) (node (lf 59926403964941) (lf 954848889352650780) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092016033906830) (lf 134153237331980) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17181843664) (lf 114356189265928) (lf 17181843664) (lf 17181843664))) (node (node (lf 1204243) (lf 107213658783784) (lf 891810589734125618) (lf 1204243)) (node (lf 3825623061) (lf 6862972516317008347180) (lf 3825623061) (lf 3825623061)) (node (lf 14295916693) (lf 105014501408806) (lf 14295916693) (lf 14295916693)) (node (lf 16712114361) (lf 936852081955274764) (lf 16712114361) (lf 16712114361))) (node (node (lf 121506572230805) (lf 136352529055816) (lf 909830485801779260) (lf 121506572230805)) (node (lf 138001394393259) (lf 1116988373153153070) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510321693) (lf 107764958199876) (lf 6510321693) (lf 6510321693)) (node (lf 8658067569) (lf 7231952420594004721684) (lf 8658067569) (lf 8658067569))) (node (node (lf 88859811120685952419553314) (lf 7822203192758487072784) (lf 9002956978249003581520) (lf 88859811120685952419553314)) (node (lf 8486466157489704943750) (lf 1117009263874277460) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986815079) (lf 846766893925957640) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 7231925407792333471780) (lf 3350935) (lf 3350935)))) (node (node (node (lf 891803995751956615) (lf 3441023) (lf 936839989206581286) (lf 891803995751956615)) (node (lf 12617883812) (lf 8855211866882985787432) (lf 12617883812) (lf 12617883812)) (node (lf 6510223377) (lf 909832138022010900) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 882786895388639244) (lf 2007157) (lf 2007157))) (node (node (lf 5704491029) (lf 963864889196724268) (lf 1098976173398753330) (lf 5704491029)) (node (lf 7852236821) (lf 9150404810258172526636) (lf 7852236821) (lf 7852236821)) (node (lf 1761367) (lf 1099000916034355242) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 1098987168514752524) (lf 2072701) (lf 2072701))) (node (node (lf 188431) (lf 117660831187030) (lf 891820485338775620) (lf 188431)) (node (lf 499757) (lf 1080959575597514798) (lf 499757) (lf 499757)) (node (lf 794719) (lf 1004423677142073424) (lf 794719) (lf 794719)) (node (lf 3260675) (lf 9002857866071852417044) (lf 3260675) (lf 3260675))) (node (node (lf 2751782949) (lf 963849490866438160) (lf 2751782949) (lf 2751782949)) (node (lf 58829174300683) (lf 105014366601224) (lf 58829174300683) (lf 58829174300683)) (node (lf 108807456308923179341512744) (lf 882798990016725000) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293511) (lf 828752498637864996) (lf 3293511) (lf 3293511)))) (node (node (node (lf 24740152582155) (lf 981891930814890000) (lf 7674728333653995716650) (lf 24740152582155)) (node (lf 385069) (lf 837761894499958824) (lf 385069) (lf 385069)) (node (lf 63228026216531) (lf 1004403882979688484) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982863572) (lf 909817289648668684) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12282159239) (lf 107214061240366) (lf 891813888269008952) (lf 12282159239)) (node (lf 100617327796375) (lf 8855364991469339918380) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278219) (lf 1099000916571226162) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664395965) (lf 1098999263142838284) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8191210140627507527822) (lf 6420169578360718196752) (lf 990899677141106756) (lf 8191210140627507527822)) (node (lf 1564855) (lf 102261024423994) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 81365202731016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 909808495837659156) (lf 3522845) (lf 3522845))) (node (node (lf 7046897705) (lf 1134986279256850448) (lf 7046897705) (lf 7046897705)) (node (lf 6241738765) (lf 122609505796104) (lf 6241738765) (lf 6241738765)) (node (lf 8389533805) (lf 936849882931986440) (lf 8389533805) (lf 8389533805)) (node (lf 3424597) (lf 8117459195324550135844) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597587) (lf 3195235) (lf 9003001990056021557284) (lf 1597587)) (node (lf 6862972516324592599178) (lf 9150359765465805717532) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858300615) (lf 122608700391436) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856913489) (lf 107759387836424) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187857) (lf 774711505823563816) (lf 846774593460338738) (lf 1187857)) (node (lf 63225878437907) (lf 8855401018067335692328) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327135158341) (lf 860288695038050342) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926621122665) (lf 97863783038988) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698111123) (lf 954870335869190202) (lf 7748515319844572790844) (lf 14698111123)) (node (lf 16711622825) (lf 9298239971626505338924) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057755) (lf 1099000917242314812) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 765693307761541140) (lf 2056431) (lf 2056431))) (node (node (lf 88255274378863047984037892) (lf 774698305577123856) (lf 8117513259410799607882) (lf 88255274378863047984037892)) (node (lf 125357547602052) (lf 1135043453861691464) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047258181) (lf 882786895388639240) (lf 7047258181) (lf 7047258181)) (node (lf 3244337) (lf 7674593222366639472676) (lf 3244337) (lf 3244337)))) (node (node (node (lf 107763146588293) (lf 3424633) (lf 9002857875967457067046) (lf 107763146588293)) (node (lf 4094009357) (lf 9298140883638609985564) (lf 4094009357) (lf 4094009357)) (node (lf 7583965263) (lf 860278798225293332) (lf 7583965263) (lf 7583965263)) (node (lf 8255332435) (lf 1098993765584617480) (lf 8255332435) (lf 8255332435))) (node (node (lf 10134659219) (lf 1134999476013858856) (lf 909824988243640370) (lf 10134659219)) (node (lf 7852236851) (lf 7895990184446622285868) (lf 7852236851) (lf 7852236851)) (node (lf 134704470319253) (lf 860285396771553322) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615731) (lf 1098981670956531724) (lf 8389615731) (lf 8389615731))) (node (node (lf 121508719763613) (lf 981897981551394894) (lf 936852083834486844) (lf 121508719763613)) (node (lf 9224227824150620029098) (lf 8855364992568851546158) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718556701) (lf 909835989198389318) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034785) (lf 7748461254658811691028) (lf 8658034785) (lf 8658034785))) (node (node (lf 96218610196615) (lf 8855220860888101011472) (lf 114356457898064) (lf 96218610196615)) (node (lf 57729796874311) (lf 981902372954128470) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 936838887815544840) (lf 16040911047) (lf 16040911047)) (node (lf 3506497) (lf 7748434241857140441124) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760605864921497911300) (lf 756694357259911184) (lf 1098969576329019430) (lf 79791760605864921497911300)) (node (lf 7449468971) (lf 783718698971414568) (lf 7449468971) (lf 7449468971)) (node (lf 62127843385361) (lf 1004417076045676564) (lf 62127843385361) (lf 62127843385361)) (node (lf 8121131093) (lf 945837291111350284) (lf 8121131093) (lf 8121131093))) (node (node (lf 10537312389) (lf 94568939520044) (lf 9002857885863061717048) (lf 10537312389)) (node (lf 11363716799950965997588) (lf 9150422824656682041388) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 12618104422856248573974) (lf 882810542271004722) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68726792364093) (lf 111057654333452) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319055) (lf 119859854442586) (lf 7748542345840383574084) (lf 1319055)) (node (lf 8389107757) (lf 9298239972726016966702) (lf 8389107757) (lf 8389107757)) (node (lf 1827035) (lf 122609640243282) (lf 1827035) (lf 1827035)) (node (lf 3350935) (lf 882786897804951572) (lf 3350935) (lf 3350935))) (node (node (lf 2751782921) (lf 1116971880478736400) (lf 2751782921) (lf 2751782921)) (node (lf 981897982089117834) (lf 105014769303560) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449976939) (lf 1098971775351734280) (lf 7449976939) (lf 7449976939)) (node (lf 3391821) (lf 8117414159328276348964) (lf 3391821) (lf 3391821)))) (node (node (node (lf 3020038157) (lf 878294296783290396) (lf 9002902914162754109482) (lf 3020038157)) (node (lf 3154452497) (lf 927833887450136616) (lf 3154452497) (lf 3154452497)) (node (lf 102158438002440724053245970) (lf 891817740586237988) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 90166933094412) (lf 2023543) (lf 2023543))) (node (node (lf 1237141) (lf 981891932828155950) (lf 7748569360841078079544) (lf 1237141)) (node (lf 9076653869361651925142) (lf 954857685445673004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961242) (lf 891817741928415288) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606779068) (lf 6125057704176870785044) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6509830173) (lf 9297861653864642740240) (lf 1098986069003403332) (lf 6509830173)) (node (lf 1056825) (lf 963872581281824826) (lf 1056825) (lf 1056825)) (node (lf 1876163) (lf 101158827950088) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 936830093601931284) (lf 3178789) (lf 3178789))) (node (node (lf 101166412513444) (lf 6346436651858344083484) (lf 101166412513444) (lf 101166412513444)) (node (lf 5436383245) (lf 14966161416) (lf 5436383245) (lf 5436383245)) (node (lf 110016824881924623630630956) (lf 101162317971464) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3424599) (lf 7748542328248197529636) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p32119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe3c90043b7871a0eda964c31d25e14b061c892c0a553066495445958b2a4b22988c5af24e54a160ca9284a49b066c926523786ee48da1d0c03b07414c3e059804d039d09c60e581d10b8209c2986c13502ed4c2e01a8396a613132c33b53078b0a19d2401c81910051e9e42087a6a60b01340bb53038c1e18ba980c21106794bfe0c580b2a5fb04640a152fb839607340048579035d4be62e286ba876f01542e383b6a5ef025c0498020872f0e0c1cb52f5802215fc0d652f38b0e005c0e752f186ee1a3407782fea5df155c3a3856889270e4424952ed86f2023c91752eb8af206b2974c17d069a043c09751738952128c8b941238246022c0bb47fd8e7e156c9718473100a201c429884d101e1ff42b4814f09b94b9e39f853325aa4b960bf881b025e1dde3e18776a5c7044c363847309fd4b860c5810aa5bf1b3c19f456d8aae15b296ec56109e54b6e30586090b2d4b661bb80ef05f54b5e409883f908220fa96ac55702fe14cc2b452d387e2102c771527b8b6249ea8e3cf8b22f612848e344938ca6124a968c11702854b3e3a586faa59b31a46b184a11a7945167ab91450942449a249c0cf09254b2e3a5924f257e165a964c587002e07421a0c37506814b1e0ad816502154b162f280670aee083441187998f6e1e62961c16302e2042a1d1c03d0745051e95d818702ca051a960c55f0ac2123a95fc5c50b821cc295ec211067d4aee0c3810aa5731b3c1a0524f8e96493a95bc39109254ad62dc80490bb20184959c82b0ecb20343b252b181de0c02957c57703761d7c411434386ea0d0a956c3750d9e0d0a955c11902914aa62f8807504494a9e39a865d0dc54a960c480b084e70de413941b1832a16bc0d84e939d2a3a4c1188ebc9d2b09041168e94a40f08fc90352a38b3e1762950c0a113060a144c9529f84de4a6630b86130b2d083e0c88067041d4a5e94b92991d8e0fc477a5299a52e4a641f78ecaa53b0f242cf8396a53706540fe82ff03a54a661fa92979dc23b742038ec2a52b100c1ff83ed22c14a4e59b828313bd4a4605280a71afd4a3e0fc81df1d154a366e981e11c894a2e1ba86450c920d12944c3f707e645e2943c19100d6083a3e6c80d0f994a162d8803d035d4a0e2d78674a5031bdc93fc4c30ced49f63e787718f6e1dc293dc03d0359482e2e3920aa4f3035c09752778e760e0293ac7930efd1b2636487490e6102d61c685630ac20eda057c0b502be02ba939c195007206ba938c091015949be06784968ec71d8c3e3526d80560094762526b85de482a934c02101e60a9417f52678236045c1ef479b90a61e6a932c16102e602b2931c8110ee721343b946c98d961b242cb52618bd2186a0d6c1950359073e0cb81cea417065c905519da33a45bc92d915ca33b46741f983f11dd546768ce840b1db1497e36685470dfd49760888500a4b70fe41f88ec48867158c04d8432a4b3385c71c840b1b11495e92b916f08123baa92bc407081a3b128ddcee72376102c8b552558f7e205e40c8816a4a71b1c089832ca4a30dd4369924f8c121cc2926c653019e0ab20a6c6430b2e1a2433c414b8296056c0a6524b8b7a012c1d6524980be491e3c0876390921d8a922c60f0c65490e0248060a4831b3c398523f8e961be291ec1f323e548ee2bf8579076548e619a8176906720ec41952378d2e03ec17f52358c3a11a21cfc01d00160e7a0cfc031032208cc2d5819ea4671834319523182be05741398725060148be3078272a45b1b34289522ba45608f411d8d8ea45735e41218dc48c6f0e3c9154103820603f40bb46318c621c5c31b522b8be201d41f05227a1ba07f481e40bf818202fc0bb4789a44e1e22219c619086548a61bc82708e07158c30c84368e031c043898702a407066c90147dd8ac610ca3c8c5af22fd1d7e3af87908faf20343eb47d1908e1f723a8c7510fa1489e423882487430e2c1d04793908e1e4a3f7c0f102ed1d663ac87ee904f16e41d547558eaa209a3e9c7550fa548961c584c90739488e1c585b1073d1e2e424878aa44316c48be43a18b5a134c1d0426d86f209b290fc38b0741484e9098e7ea43b211c3c4521b8b62458a90cc38b073d485e0ca81b0a42b031425b80e4a42716c476452118312051207cc0f501f20082079c0f701e60082907c0ed01d60082906c6cd0236144a905c05503a119f606182ac8cef19f42be867694eb0c4c183831114e9482611e823b04563a52903c243045e41c2902c62b0c4e444a901c0c30c920ab2900c11702360f8a871d20121f6102c871520187f20fcc87651fd871e0e2c8fe913923ff102c88d51fd87f20fcc89251fb8232045c8f851f98e361c6409b813d02ed47de0cb80170b0e074a8fac15f02ce05228f9c18d033d47ae0cb85850546074a84cd09923d647cc7f282b52145426684c82cb05660b1c7e351f385720b3c7da51e1a3c2240c141887aa3d742648f551f1818600842c882aea133426415f82d51f6542667ec82bb213147be14291ed852e26c28f5cfc9211a0b0c86f51e98c4e18ac8a551e7a3c627948f2cb9508ae27724f2c44f08a610ec4f251e388a2115421f8b82a3c30a1414b8866a3bf1c6c38c91dd809a01440bb51db850a0a5c4e051d983fa095a8ebd1d723b200940148e4aa3b3475c6c9802f1aed475e013802d006635e28eac1850701) (ReplayFast.packedGroup 6 0x10e43188baa93a710f422b844f13a52eae21c93cf254a02445d591e3178d2eae22a843d17554f3e9e789f508aa27e29e8c11925714f3e22b8459178d272e18389caa79b4ae49e5c6490cf14f26088852724f14df608c937c8f5303a434281590f520ba29dfc097039209ca06ec0dd01c6008208fd3bf023e0aa29e3c04703754ec630c93b0a78b4b1423453c382da0c0a9dfd24d277e0aaa9e0c6c10dc94efe3288512902b1f9c40a53bd853a494a9ddc0c305514ee697893b7a5621b8a95ac73925694ed697b8272a7670e441c78510a763026c13953af8d0a0ba29d6c43325524b127c5c66101ae3e2a9a5d34b0fc94e9638a871727494eae10992288ebb1eb43ae832d01ce0a6c17f53a982ce14529d3c7550aed4e8e0de826f04da1c949d153a5837a09cc9d1c16d06014e8610892c581364b129cfc75b0f2d4e7695892f0a73717c43ee5399824a0d029cbc57b0b1619e29cac5af03554e4e0d481ab00164e462bd8222a703085c9c0538f8ffe204a6e6ce371b7e07746e6538d900e20429c5c18702854e2638f932ea70f4cdc3fd880f0ad94e1604780aaa70703c42745381854200829bfc8170ad54df610892aca6f7045408b8020a6f3084412a537785ee0ab23f1c8070fc54dd608c92aca6e71d2c31753718d9e1bfa9b7c68f0e614db61e8936b8c0e106a326c64d0e614da601c9216a6cf1d543c05365a40210da9acc11926b14d8e2f78226a6c30844997816725594d7e01c810aa6bb14e439c856aa6b7084438987170686059c997535984224cbc9abc71f06854d562d6921ea6a706143a3856c8fdf15843f753518e964c0a9a7c8390f751f6e3ed8814a69b037c06d8020a6971ffc26f534984da09cc3098224a68f1e1c3e7533983164ce499a53458d8e0f44280534381e60c029a0c08908394cfe0479334a67b1b5428b533b82be4ce60b6810a909f213c2745337874e1a1407484dea66b062c055533381de0bfa998c57d05590a9e368811d054e0d12997c2112451213e92683448eef1ddc42752b5a56a15aa996c11b0a294cae301841aa653171c1da40ad82ce02b2993c18701c20512992c5350ac94c8e3df88170ad94c860479228a63f498c098531d811e4b2a98dd2550ad54c6609892630ad54c5e3019315874e1072980c74f0f8913fe08886c108e613fa971c08f04224b2e3079228a58b186491452bd9072214295ac6e5256320e4408529f8f9a1dea94ec7990ef94a6e3ad877aa513183421a48198d822062934c7390a724bc292ecd930946371a92dc09304d9495e307826ea49f033c32982aea463002400a80e4a3f720e437451f1832e4b2a8ddc19125893a5694d81ce90b70ddc9344271832e09c23fec6810ff921661bb92b090af0de494f485587864ad2429c23f1d2915a639f8568909b495c8dd484b833647ea424c19b23e1211e1ba93008247157c09148418ab24b8a41dc3f9251120de015929c8d971b2c927482786f24af240cc55924b920360b0923090170e1441347c387d6496a106c19104190f661c383d88ad7155c2b543ad870a0eb20ddc18f037506de0c781b68373063c0dc447f871211fa1d5c385075511ee1c4847a89070e24241447d871211f2280c5590a01106e2ae841a8f831f0c3e047b58f861ed23d5c7c30f55056640c81588ff320643fc477590321dd23f4c8190fd11ede40c880a8edb20643b640078f6e001a3c3c7b70f0d1d9e3db87668eb720343ad476b901a1daa3f8c80d0fe11f9e41b87e68fb720dc3ed47f790821fda3d1c8410f451ffe42087fe907321344254807909a201a3fac84d0fe91f7e42687de8f5f21343d7481f90a6207a3aec8530eb9201642988048ff7214c3fd47e190a61f823d6c8530f591e9642987a4906b20d441c479f90761e7a3cec8490f392076423881c8e9f211c3a747eb908e1faa388c85b0e21214642a871090472164388482190ae1c4240fc8510e2115de40f8576903b20742bb477d904615da3bdc8210aed05663be81588ef31dec0ac475d8ef20562003c75d000d1d6e3ad80068eaf1d5c00347538ea6001a3a7c74f000d4c4e01d84cf243d13fe2ac84fe89b7156c26d44dd8ab6137226fc55b09bd10662ae8418882f157420b441d8aba1072240c38909014bc62ab85688acb155c2b245678aae159a977c18525dd4b7e1ba92dea45b157c91643a387160e8a95cc375257149ae2e3926aa50f179c9435267871e499a937c65324dd492e1c2924aa45f0de4917520d8a8e48323c8c5b10f21489601d922484df0de413741af832a06ba0d4c195035106ae0ca81aa886f158c21b421f8332087a111c199044508860cc82208a1f157c287439d87160e721cdc38b07350f961c783e487bf0e3c1ef43dd871e0f7233ec19b0cf910c62b18430885f158c21744358ac610d217ec37705f90c061bb830086070ddc181448f8722123a1a2c37506890cfe1ba833e867b0dd419e41d1832e07420e6c1970399074e0cb81d2844b066411242a983360aa2156c19b0559125e1c8849689230e4424841cb832e072a1dac38d076913a62b084e885f70ddc17d42ff86ee0bfa158c19b05610aae0cd82aa855f066c15742278332089a1d9c38d07650ebe1c683ae87630e341d843e1871e0f821f1c38f07c512561c884948a2f157c28b45138abe144a288c55f0a2114562af8514a403)) (q (ReplayFast.packedGroup 6 0x351aa0ecc21186e342e35094149813342c67f85b9181135b66b681fd242e05bc0b0935e9adb0ddc1bc81cb196b00240d64c8f86ea0ddc1bc8221196a087a63dcc7b1a6616946b64c7b8b36167c69b404193ca010464785a10b3e31ea647cd330b56323a020c9e500820972a0cc283148920063f38800a7d70dd41bb80c30561123e281848ea4cb30043508be6a48f028402f4d718b1619d26b0c06724c9350e050874f0ed2020a25fc0c5097e4ada69fc37506ee0de415582a90b0a00540e94cf586ea0ddc69d941b19bd01060208c91992234ca665c0e506d619ea648cd6d081630ba020c04117da31fe5fe840b179d302667f83bb18e5067e65d85b917e1010602081f31811010665d819f1a4231fc6a3804107e234fa020c3c9006e32ec67a8ccb046a47cc3c287810eca1d54312837706f2175c2da81d3008201820cfc19f181331ec648840b181132562c181d297af01245eb4c45805631720cfc5b90786012465d872d02e600a40cf8d37192a31143bf87850f02331c3a887650eaa33d4405805f0bae10dc04f861d089a11a46944c95a3e6092460e4c6f809231ba0cfc029078632540cf840b18ba47cc11a8c1098bb0f0c0248c5c833f00a41e1804919a231740cf8c32992b16e464a8cf51aa20fcc6194cf586ea0de466ac5f100ea089a64ac40b07e2325403a8c24992b0dd41bc821f045247cc3c0875518e718942eb4c6f8f9e31963b38060988b012411a8c3b98ba47ca5ebc76500c1279612e8cbb13ca16642d885ad06f20ddc2bc81cd03aa074c1ba857b002615f400a82b117ae00241ce8c451876351c26094191a860f8c1fa8d3e988b323c6b884c905b2319261dc37506f2089c61d8c6f19aa0b0c65f4c3b988a325463984c9058a30ea622c1910b720e140148c4519ea35cc25985e5046a35848f9864127d531161618c44a46b0f846a84c4589920b646224bd798022f5c1618be29acb179440e4ce983fa49ca673c00d243d310e2c183e093cb09744f2839b18864862641c7590fa93176923806098a7491c8f94c4399760dd41bb83790012002c0068023007600f40e581d303aa160c2c285b5056250746218c5318fe0b046714c4386ea0de41138c8318ca31745e98c3b188616841e18049046647cc3bf87850f021d443b287550756017c2eb84131917027c91a4c8386ea0ddc1588c8317ae0b045f14c8386ea0ddc158941907c6320c1fb80691916339c1e184c11ac9339e0c68049070a0dd41bb82b119ce1d443a783ad017602e426b849719d1322e2608c8a99cf1d843bf805f00fe47cc16085a119dd320e62b8c830582339aa0ecc05182a0b0460452658eb61e124f2c43902e61cb465d843524ca274e4e989e5170611044ed54198e4605a425984c10a2532ee1bb8379196f171c02a81d2996b160c00981d2996300ec267839c994b13841da4ca3883e18da64fc5ad0735326e31285fe993313341cd4c6b819e194c1584c3f88c602ca606c03d17b716c490f4bcd845a0c94570425d996230fc12e8cbb194509766588c9f196e5064635872d02e61c6c0b08c0d04862f6c0558cb50c5e028431289a9049a0dac64c8c0d196e30fc5e683750e5a05cc38d816106ee0de464d8bdb015632d431780a10c4a27444df897d1392043c12e80d702fa0a743d489e909da27ba64fccb7283231ac64f837506de06840d18ca51819326e1ba8377056e0b4464d4ca5881648646524cbb86ea0ddc16b82bd193732ec64d941b8c920aaa658ccb7283632ec1bb83752776326ca0e941b19620dd4a0c8c6b193e1c8c38d837106da1be40d18c0d08164c4c652541f905e17fa658ccb706ee0dd49dd8c9b2836507c0a08c0d081a32c2a0fccbb283b0afc651541b996e0e84652840b1819506664f819d0405505e1e185b900920eb2a0ac3bb0b724a8aa09c57d001a06baa07c16f02c2042a64fd40f19360ddca0a8c6b056a0b0c64f941319755056a078c9b282a32ec16282b9187e041c64f5415a81e326c1bb9311187e0adc64f94138d6e0c82a08c5af035d503e1ba837705560aa49dd857d0c92003461f81af19760b64635528988c64a2293bc35b24ed5036361881ea8170d3c0748685053a0c1c17492770f4a1ee29a3d34723e512362c283b3091950260cc819704dd123624684e8a80f1d34317464d8ca21932a02c683053a500e18482e68dcb1b0c37251079e7a441c16c8fcea757008497b93aaa80348a413982150382165a9b5c08926d54ffe38a93b78e4a18ba3fdc51f0d821ce40bf935d06c64eda384c08710021fec3f3880f083a1c249f753fd824a1b5428953b98e724ee29fdc08b011a00829fcc6c306594fde1b392aca7eb1a5418153f38a3a0f4421e919aa7e31d1c9f751df8e2e477c13953ef830611742b653ed8d0a03a417547b18f4e1ec23d7c7af10a14fae3c3877ca7d34fa40fc81eb1fa94fa66fe81ed1b692ee6296852717714c7e98f92f0a7cf1a0c17553e5848608f473f53e3a04208ec77c53e181f613a29efc6c125694f7634086a4a34f04540a140cda52e20ec8b0840b234d032606680c902ed4f6e2fc85f716414f6629a85370a3a28fa9ebc1492556045c11253d586ea04640bb53d382320d0a9e7c7130c654dde8f59376a737088c308939aa75f186404d8434a6eb03a49d7413b827602fa952c7af0f752f1e1b493749757) (ReplayFast.packedGroup 6 0x320c4054cff9f9a0bbc7ce42e18af2166416c863b017615f42bd838905ae0b4415682af05c21f643f9882d08fe120426b84f5076a0f8c3af85b9078601241d585d712560f443be85f320091d7e67f8ffa85c30c8c17087990ebe340c68782ef1fae3f24685832f1f51343e1918fa51a163e641978f929a17179411b820e99ff0fe47f947538c760e2467f87529a0f0bbc0e84d038b764f1a67fc2d905ae0b4415682af1d0239c473782e105de0cbc7348e6b031e16ec0f380470bca4aba67dc75f0ef91d4e16282d91cd9001e2be8599004600340038e831b221d4c63fc2c11d4130be2dc83c30bb11d4e74182cd1d623bf40ddc1f305a60ab41578ebf05c20bbc1978e8f1d2e16ec0238235037630bc8f94007817615f4011800d0712001c8128e49031a07cc16691170582436416982ad055e453c17082ef065e417c84585bb008e019c0dd847d8f161d4a003c57d0b32008c006800700f2371a03dc3f91c6101e612482c105a637bc7088079055e3754191832f03ba31fc6ef4079859a0ab41778e00800f101405d857d0af616642bc802300160e2403c901107f2401c1f08c3308263ff42dc83c300920eac49587d90ee2001c03d80d880f302ec011800d001600240c6824903e647cc166877f0f0a1fac3b282c105a601e4023804919fe0ed426b847d09ea0f8c1fc8cfa99ff43e485c8cf5209d33ee87e90c320a633d617782ac80f31fac90e875100460034005800907121d3c033806919ea0ab415782e100f20f0c67d83b509ae11fc23e857309ea06ec1f1905305de43f267dd07f065e44ba03cc07900bd33d6005800921860f8c1f084f5082611f426b83b52172338e1e1880a99b315f42cc8023001a0e2463d80bb19b231be8e990231df6391c124818d0046003416082d3059a31bc86b914d222a0bbc157905d065e076c02390891ac247ca66cc023001a336416c902099b315f466c82d92425336605d838905b2370c16282d705a23f0c7f08fd5055a0abc1778323065e3e8c7d7818f008e179411b8067273e083a660c5e3253531ee7c68f8f1e2636a4731824905860b541678c7b1e5e3d4c7a182af05de0c8c1978f191e3a076c63fc5e523e649d41074c7b85860ab47974c6f85820ab486b4c4980e601d41a14c378d2e4f82619c57b0af2107c1d9801307c11e360dc82990f3e1e32617c78b0f0130863a0838117a61a9260ac6b72501304605e8641090130261f88c32980b0a1c0dc4bd78d6e19e25e9c7c11089169627b84808b472fc461b8bd3180a0dd41bb82a90556162c1bc8019044e18e461985a3183a12a41c18041031e30442f28bcf185e20dc2dd929e8b4716942d385a31a6d16961ba837717ae1694a0d8d72980318e41554bf186ea0ddca0d4be780320aa25ebc29b19e92f4e1ba8377277527962c582aa90d3107c2344763849247ca25fc3cb0b7201242eb805f089a0eaa21fc5b9087d12de02f92b30bad10fe1df862b0bad0a7e41285d684bb16e42eb419fa4861d8c1cb416f8142016a035c02b072e1d8c02f404193ca097465d837706f2010463d8c9102de08a421f819f03aa07f467d8be719fe34fc1c18bf10b72012466c819317ae1d441d684d700d617742c1858b103a074c31e8641002a343c68384b5256d01ae65d8cff17ce01243a883ad09ae064c67d802b07060ddc1bc84b71a1e01ac03280130e9e074c05e85851a0e12fc05c8c4880d733fc3a883ab08261e4c0c9837506f2089c43483e119822074681806b250e0a7c3a744b7997633fc5f380490ea20eb40c98cfb00560e0c31e8bd31892207443484d703262f9c65d8cff009233ec015838306ee0de403280130032074c2c2874f017a341c25b92b697af20946044bd38c7a064c1c180b909520e5c3e28751103a1d3c032886986ea0de41138cff19820eac2f3841307c2340a21fc19706ee0de497d8bd318fe34fc65d8c910e5a05cc38d8161087e338c3178d470c4a02ac61080a110570dd41bb89d1053a272221fc16f1a7e068c0ea8c9117a631ec0b9816106ee20ac0558c15087e0284183886890572f4c63d8c9103aa05bc0d18193087f00ac65d8bf118020e5c0b98161015610fc5eb882a980300ac6374bd7809216e4015838309322fb434d86790c7201843b087670ea2207441683ab07a6175c209862517ad2fb60158854905730dc3508854887f01242dc802b19762fc441592a30bae1a6c350861d00c21d843b387510f9e0eac1cb8413093210fc20583f317ae11ac6ad4bd786ee0de433c85850b16074c0099234905700ac5eb882a97a7324465d8d2117da01241e181fb033e2f4c4158765183a0094923419f832e0ddc1bc92fa82df324463d8cbb191e067c0ea81fd02de34845f6804907862f4c41587651802008c0304c01998e33ec396871b0e5206c469d86bb0d4234dc317862504622c725e9ccbb1a422fb41e185b903aa31ec2eb86251a6d05be65d8bf11a16067c0fe816f005607549218063014230820cfc37706f2072c0048d6c82df2f9c0b785af242e00e45e98d3f056e2f8a0b7cbe702de0584600926526be4fac0cf8cbb17e235b40ea92a310561f341cb84a925d54fae011803525d72f4c90b857d27d60ae45f14d6d86ee0de497581cc97e30eec1e48bf09a171d9c4168d6d19760ddc1bc85790b5e07340ea81fd181250742058d731a16))) (q (q (ReplayFast.packedGroup 6 0x1fac05d848309ea0b0475087ed05a63afa02dc4bf07a63bb202cc229046a091c74b8ebf044a0cbc63f40018012002c0068023000a128c1d58001204a15ec1fc900707c2104c0fc859900b230cc7fe85b90786012440587d90ea21d9c412805f0bae027c02d4059880a4042001c61d08c90006004800b001a008c00284a3075615ec2cc857903e6000400191af07c2104c02c91f30efe1e143a887651016465c20f91c30796028c0314059801608a41228233229e422c112832f05824362001c23b00d2128c24e91d103e6063405d802300120e248f9877f0f0a1f443f5874f0eca1dac024919707660ed426b80030142018a001c41300d2016404181290a9a13d4001857507b10006004800b001a008c00284a3075607cc2cc824923e61e143b2876b0001016e30e846e8003028406b805b0002020a1d5c0bb0afa16641c48c6e85c31ae4398416f81224cd2002c57d0b3231ec1c4800505c102f6084810102ed00162be857b0b3215e400280bd075605bc78b8f7903e609241f091f308261dfc3a8880b1ede107c2028f8082df15ec2cc857902de3c2c1f081f9082610147868c331e120f0c024880b18ca1f620b7c1f3049247cc3bf87850f061e043b288330eaa05bc1ea84051ee10f5624d87eb0ea20f4c7b283b3076a109421384d709ca138c050862507a9000e27a84830006016a23dc54b0236154a1eacf7318ae316c23883d50e621ccc23d85ff0dae141e2a5855309ef046c28b447b98ae316c62c863b0ae2177c2f085d50d4211ea1eacf7318ae316c62c863b0d7a0f542ff85710bbe1754350869f08f71a7479d882302121edc02d817700060434280848287ab315c62d86d70dba152c2a98f4d0a1604fc0bb43d387860124405805f0826027c233416f83e609248f987810eaa1e143b5877f0fd61d4424d863b07c60f8427a855f0826202c0b780010006011c20284830082135c1da8f691ece141c21084f30d360f4c2a981290106027c02c846f0c3a176a1e9c7490e620b3c3588f3882df07cc12491f30f0a1d940b743ab9f223c547bb863b03e60eac1f183e10efe1e1427a84130ea21fac3b2880b1eda0ed420f84d71efe120c1e580a30006017a05ec38900d20fe47c88f150c7606341d5877f0fd60f4c2f38f1f08f63cc405e874f00923db41da84d707aa120a23dcf151f220b54157832f1ea90f4e1d5877f0fa2126c7c4818d0c7601a41c4881d0b723db41d9841307b213d41618f310fda0b547aa43ab83e615dc0c9c2c31e6100162be857b0b3215e47328e4b1cce07cc1d5849b0efe1e143c18e610eca20cc0028c5d1cb1001611e87eb0c7607cc1d983b509ae13940028e5b07c6107c27a8e5d09060f2c0018060800b104c3f587d10c76178c1f58e5d032613d41ec80050905064e60384270a96153436b85ff0c3a11bc0c482c327aa0abc72840078afa15ec2cc8579004600340058009071233640038799032639947258e67031a18ec1d5877f0ea21fac16a8e5507a6396c2f1881d0b7239641da84d7058611ec72884f509ee1fb473043d387c60f8427a841308f6202c26b83b51cb10eae0f9857d0b320b5416191f31caa394411a83ab1c9d064e2be857b0b3215e41c481931f223c5431d818d03e617cc7b683c300920f4c3b0877f00be01fc8f943d38b721d4440e880b07a6104c1f08f768be707cc31d83b509ae0b0c79885770be61dfc7bb87eb0fe20f8a2f9c1f3031a18ec1c485770efe1fac23d83d5103a16ec78d82cf055a0bbc7a24577a3e609141198f551e3e0eae19782ae832715f42bd85990af210140c983ab1e2e3c342bb8f0918660fe478545778c760e242dc83c312560fe478583e307c213d4209880b0faa1f4c41a87590aee11ec2fa84d70cc61a6c27943ab880a07cc12491f30efe1d441d58f8107f23de41f0841f0826202c7b743ab83e609248f987810eaa1dfc0c683890c760eac1fc85f30c7607cc12491f305aa1dfc3f58f4d1eca0ed426b847b09ea10347b987ed8a9615341b482ae875718ec0f9824923e61dfc3f5875107c60f8427a8413090211ec00184d7076a338c27982cf055a0c7479c41938af616640c9877f075607cc3b143ab880a3c3478083f91e160f8c1f0841f09ea104c7848c110b720f0c02487ed0fa60eaa0c9c57b0af20e243f587f31e2e3c0431d8193017a304423f84f509ae0f8c1da8f0b1e1201a4024874e8fe71fac2bd87f31e6630441fc84f507c63de23f9c2490b3207cc8f987810eaa063420283890c760b0c79587f31e4e17ce2dc83c3103a17cc2eb47f398660fe479447f189ea11ea3ccc38905c336ac6c98dad1aee18ec0c6857d0b320b0c16a82cf1b3236746cd82ad055e0bbc191832f1b2a365c2dd85e5253a342a003c57d0af6003400580090176001c31d82e105b237146bc82d71b6e1fc43f98799058a36cc1578323065e342c6d847f1890213d41f1875387f236f2170c57d0b321d4c17082d90c7602ec3af82c5080a15ec7de87f10fda1f4c1fc8fbb07c2107c2098fb9101716e41e1804907551fc624084f507c60fe47dd475f858a3f12170c57905b20b840ea81fb03ce1d7c7eb8d071f491d7e31d80bb0afa15ec2bc82d726620abc0f381fb1016320c3cb87f108fe120426b84f5076a0f8c3af4c839a1e0bbc9f4480b878601241fc8cff07c60f8427a84130902) (ReplayFast.packedGroup 6 0x306423b8301181e063c2dd81e50ed21aec61c86a10c720b8c2678c1f0bbe209440e86df0bc6304c6398c2685c71da461c84bd185600e43b58b6f05c6305c06180e502820b2c60d476b893e2f6c60f47698a9e480c60d82b3182d11de2b18561076e308c60c8c3518621cac38c862f0c4a16e42cd84bd18560e240ba816317a202ac02483c3075620943a883ad08ee1b7c2628c1313e231cc1bd828d184e306c2f1824d11c6207223bc4bd1856157c31d8c3908ee11d42688bb08dbf06442cd8d648bbb019461887210e3215840b5856309a6177436b86f90dfe4c440d8824d03aa08a49fb8c13186a35842f2859b0c4a305c2ff882f106248743aa810718321b7c60783b718462f442dc83c307551b7e2dd825b05c606da2eec4d300ca17743b48c310e5605d438c855f185a30d436d86df1872306c2d781b1049a33a49148c130c5e303c12d862516a6147c5ab476998621cac0ba81710e321c9c3b48301185a30d460c8c0f0db61b7c61c8c1b0362480c1268c172452304c31782e304b6189459247698ed24c2498881d50b5e158c2b083b7007230c434d84cb243e30d460f8bd11846166c5f64769987230b436d8c348bbb0194618872b0e3218bc3b485dd18591da62af8769178917762ee87698c4a30d22eec51d1791134e0328c0688f34e9c2ea4083896a1e62032c47900ca020c2ee87690982134a3b4cc1109a517760328083081a318a269c40b18a112ee25d8798816b102c63e40839862019423c876b010602d21d4c1410aa1020e25e859b18e6157c2b1840b199236cc697819100ce08dc2f284c507120ea42028769105e34ac2a5854d17de1b5c09480250bfe322c04140b58ed602d2107c65f1779019623c8c3118ce01942cf876b1a710196618847918ce01946498c5d1abe31cc66984d30c82157c2b183dd0bba15ec3b58d390062083c3e283970812127c6b48d750a9e31fa107c191041e08a49b4476b899230423b2c25b0f1919062b085630b7616e434f420f87121e4c40e820f0c8218ec1918cf31ac235d2269c7f31a920f0c5ff43a98bca1e4c40e8d0b0c8218ec1918ce11ac234f2032c4790e561c642b1862f00ca319c202846518bd019639587190c5e30c43b28065182202d46b484091a7102d6205840d1a610196639819d04a639643bf823b005e06342b0855f0ac631741ef83dd00ca004c2ee8583016a134c3128b0916222bdc473840d1aba0ea46a244d38f0e16840c68d691abe352420483890b7234e43be84d30c7635d23b2c72b0e3218bc61884c51cb21e0c41987850ed608ec01785a10abe158c1ef854d0a960f7403281290dae1774041809f014a11ac64d8d5888f311e462d84c51a4e354c6a387210e3231ec37d87651bbd351e2af8e4e9a4f13141fc8d271a8d396601785a1047607b48f949f18ac2157c4f84e4f82821532693c54f09a21d942058d269c6316ec02381e7037127c64f489f108e627ba6efc3f31a7136f62d0923c9adf16848f9469f9a920edc65c454f8282157c268854e897b12f434f4d6d8b7616e4636cc6d076e32026b3c55f099a353c3b24c5b98b60fe4633447988f2359a620c5610ac616ec2dc8c41076e3152518ca310a422e5a3e8c5610ac61f4223ccd6f1ada13246a343a988f20ea43a74db38ac2158c2dd85b91a47329c1db8d229b2f15842b18cbd076e352a6a3c7190e4e351a6cac5610ac616ec2dc8d7399660edc6a24d6f9ace0e846b6cd6d1ade0fcc6984d6f87ee35b66a684091a4d359e63183f718b535863248d5b81860aba410c83f10411d960b1816b0abe0e843b24d4f8dee152a3acc72b0e32158c31784648eaf1d643ab4c53a5ae1aa23bcc7ff0ef130c66188d4f18a635ba6a3c1070d764b7269fc57d19cd34d626383a11a1f4b0c681c6b725b933fe2618c7a99c713041cd4cd98b0a0ab262ec5610abe158c1ef83dd0032162c24b4c3198ba30c2641c34506e131fe12a81b098f7157c2a54c738abe158c637c0750be20f922a7c6f70a9d319632482ae98bb35bc2058d3518ba13046084c5d881a359a62cc4c71821315e01e922298a70fe46184c118abe158c1ef83dd001615ec90f4c05907e1aa251dc32f06dd24ae2b0855f0d391fce2b0855f0ac60ebc1d8858300260f920d8c03903611fc693e80d88f5f1b1c3d793bc8fdb053c2b647d5830a1d1c360851f06b649dc9a786e28fa70094050823b18a6018a3e8c3b1075e00242bc92188c7315842af86390c7630ac06284968d3f15842af869e8f6f126425484a1187230ac3ccc64725811d960a1854c8d3f0314248469d872249ba2f9c5d7180a017a2f3cc23076e303a2efc59f0ac2158ca0a8c23076e303c2dd85d907922f422edc7390dd115de51d851f146915d636a81250685142e0cb8195040112fe02a93288907155c298865b0ad20f6696b86a487ab1d2c92043d386320c021d5c1f918e502b60ad80ac8097012c0dc41bb83760b0c1628d928377366416c8db2814700141cd40798d9a143a02cc5f107c5001601e803b004600340058009072616642be85ad0732001c00284a307560004724925d00f23642000c00900160034011800509460eac00080591df9016e1b5825680b3128c2cc849d1d0615ec2bc857d00b2190475082cd03763ac202ccef703e601648f9877f0ea21e143b287810eaa016c76b83b509ae)) (q (ReplayFast.packedGroup 6 0x3661648c78810709c41c2808301b201142cf802b00c201942698c0b186a31148f982b5046a305c609832f1ac1018601580450776167c030819e81b32f445ec82cd00c9020e1c28083008a0eec2cf804305c6018401a80bb072e1f3c3e387710ece1d5492185d917a21a6c94083a3025a03621c2c1f704e3125c08384d300c200d402283bb0b3e0e5c3e78771010602ec35b84f9070a075406c83d704e2058c94083930e5e1cac0ba81710e321c9c2af856303da02ac27d85af096a06ac004800b0c5e09349148e950b060f9423291e7233913ee605812d191909c632482ef055a0aac00a827089f3020c24b810709a602ec03086b7070a075402283bb07ae13ec01a859f072e1f3c3b880d909f207e45f544f982560af460b4497894a0e1602283bb0b3e0e1401b84971832019403083970f9e1e1c72c4497870a00dc02283bb0b3e041c2698061072e1f3c3c384971cb22f4224bc385006e167c02283bb020e134c03083970f9e1e1c02187c70eaa175c8f98049052201aa1c2c0450776167c1c28c0b05c6018401a819f17a10e161c289f100c90e1602283bb0b3e01940168061072e1f3c3b38497008a0eec021859f00ca00b403083970f8e1d542ec85d70f9e1d9c3e280830176195c1eb838503fa490c27c8571098610245fd45718e7a15842aa8563151e2a4c30184d910424f7227cc7eb0c7e120427c86c517f6207426188ae810701141dd859f010630ac032802d00c20e5c3e787670ae2490c5fc4571810607e45fc44b58b5e07f40d744a583f22fa224bd24317b10f5e3ac8cad181e101465c427185de1cbc0ba8270875b08449fb4061808a01841d683d705a60b3424b84990f3212942508d5d1a363054684449789321e6401985a11a5e2fbc68a849d03e62154698869b25010f5e1d6806107ae0b6469e43d7875a018406985610abe12a4966839124de0b0467b43ad80c20eb41eb849718fa12a464b44978932034c2b0855f13e212d425492cd092e32f225ac4990ac2157c6538d2f092f07f42489413258111d62be81ae87af0eb403084990f3234bc24c87991abe102c3db43ad80c21264250849d094631f469e8d3113e21adc06a92810c92345415e8ce081ab16bc5eb4061808a01842d884990afa4b042d680d50ae1018624c80450ac2157c03084b5092e035606a8bf90946359c60140d581a6475c24c8c110726035464484a31a1e325a06ac049078614641c28043031a16840f9924310aa1d843b3869b0ea220b440583ad0bae1a0439e82d905a60b3406a86a50e9e210c3fc84ab08ea20741eb8d552502346225ac4b50932034c68785718ae235ac2518d5c8ae3129c24e8d62896b12642b0855f092f339c24843a397f6009c921406189320e8a022c0450b9601842cf85b7007a166490f80610b3a365c2cf857080c3190403084b3179213041c5869f1b2e12d424c882f008a172c171802701a64a1424b81fd2585125e24b8ca91966179c3f9876f19561fac2d2469f80c2131c32045e7892e036409685e680c316dc1c1864109320182320c0450b960b8c3208c0d180e16da320c0450b9630342db838300c320bc41b87c70eaa0f2402183ab00c1172e2b0856318d901160228d9705b20b3c3be87928b930b64269456f805216841d5823d105a1e1c6de40618ac2158c34f404596de01141608060808b20bc16687930c921adc2b0856305a615bc1db80450b9215e41e486790ae3131c2db456f8b4220bc021857119720eac9b3856e8b9320bc0f985a10fa6179a2dbc5610ac6348a2dac0c301c915ce1d88009243d125e05d80b9092e2f2432980608ae315841e484f3098e329a2b7c82f005207cc2d087630bcd13ee177832084e30cbc13844978ac2157c05b80bb092e2f2225ac5610abe18ec31e8bc924de0182021c5bb0b72010c4174063802a0ab2022c72b02ea32a468b82ef055a0aac00a832f2452074a021cbdb0efa16e42dd80451b2e16d46d983c9005616dc2b785730aaa157c25482c5072e1f143e787cb0fd61dc43b3883500c224ac5e480bb08fe036424081290222010c2e586630dae14b42a88d9480c315842b18bdc808b16ec2dc8045096a2f242618d950ae612645ed8107188202ec2da8db3079200ac2b783970f8a1fac24084fb08fe1f3c3b387710d6e16dc2aa80d90252010c2e58a30808b16e42dd8bdb020e310435b85b51b660f2401585b70ade15cc2b885550f3219dc5e486d7094202ec1cb87c50f9e1f243f587710ece20cc23f848101b2044402181d503e617243b585af035608a42ff86408087018c030817b008a010c3bc84de8b6b16e42dd85b50f262fcc6cb84c70b5a2f1416683a30ed52fce16782d117e516d63be85b5106216e42dd8c5d1b2e131c35b85ad0cf2192467282c118b531762dc85bb05b2316e3b58ca9184707f49424c07895212846cb879917912fce171876a97db19b41b94bdd99ca0edc64e4bdb93e22f125e4c5610ac632bc1db8d40978b16ec2dc8b6f80ca179a4f8c0d3258520c62b08563075d20be2b0856317e60edc5ee47938ac2158c68083b71941179e2b085630bcd1e3690e87608efb041c269476b8ac2158c6b647698ed20ad41638cdc8ed333e415d8cda8c731d9c3ec45df85de0aaa2eec55f08ef13142a642e38bba01946038107186230d42cd84bd18560e240b887190e4e) (q (ReplayFast.packedGroup 6 0xafc16b8fc51ab63c52680c1d50af61c7c38b85b10b5e07f437d8d0119ce18ac6b68d971a8e35246f08e1f1c5e0fcc6c74de18b6216bc0fe8d0119ce18ac6b68d970e3e075438b86fb1a8e15ec6a4857d1bc2460415f82d7215a384c7b04de1808e15f41e48db3057e0b5c6f083f31d3e3994709c3190cf937860ea857d0b323b848608f77014219f4035831b1bbf198432f8b209b7b056c0b380aa9b6746048d783f31df9351e2cc91c31c7245bc02383c91dd602bc0508d471359365e2be8d971b6e36cc6de83f323020afc16b90ad1ab63d826decefd057e0b5c74f8d5b1cc936de2bd857908424aa430d925b07c136ce8d782bf05ae43046ad8f769b2f470c15f82d72192356c7bf4d6d8afa15ec82b905f209235b46a4905107e63a326cac0c7055935b615f82d7205a356c78d4d018e3e1c5c2d786fb0b6207541828599224a489c8a78e0f0792011c680913f0c56029c58f8d478cc201aa680c57b1a0241c46878d491a15343e9548d0b9d7a0fcc89c4d0184b61e340508ebc98ff31fc68586251a1e07840fc8d01048208c47cc8ca71f5534066db8d470b5a34046b2c3fd080a39ca680c5ad0af60d2456e8d011f363e7c1f88d491f39351e38f87170df62c7c36e8dc69a1f334c52b4d0b98fe342c6a3862b19a6343a6a3cc7f19a6351a14fc78d243a0a4414f478d80560f240238e310f1a017a6a3cc7f201e3f8c2bd871f0e2e351c37d85ad1fde0d245248d5f9a92355680283f31d01352638f842118920f826a3cc7f1a823f8a6a2c189028533a61fe84051d6531fe38f87170b5e1bec2d88ce90c4a31fc1208d41163e32ac0f086dd1a02412c2058e8e98ff33a4312871f0e2e16bc37d8c7f048634ac0f08e89194e3a4a695c5fd156131fe31285b114ae07840fc8c7f206e102c7444c7f996616bc6808c7f1c2236741628de099d334ac1ab8cb30b5e16c42cc9125229e3d54693803509520e5c3e287c7243a1d546748d45207a16ec65c827b0bad35166598f550b5e453c6808c7f058a4282695c71f0e2e16bc37d8cb31a5635040f08d451956340482f82d71e353516695871f0e2e16bc37d82951a830d6c52d4cad94b60d3c5248119195934ae2d891251a4e33a45254d278792383a691d0371a2f0f145754d0f94ae342e0fc8dc49a0315f42bd871f194e32741a182ef01960ab2674c1f91c1d339e38f87170b5e1bec672c35b163d334e6698241047e3a02669ce7104863f8a65cce311c1d329e2bd8579194d32ce01c81a8995f06240554cad94b60d844ff4cab963e0d3c56e45f3808e1f143e787c7243a1d9c3aa85f2995332a4120823f1dd532a675b8243227d329e13381cf1943004c1114c9d8e3e0cfc1a08267193701c41114c8b84ce088263fc57d0af20bbc6838015056131eea0493aa98db4a64a0047a98ab61ea2633c71f279d08de11b91ba90b7164442d44a58a361292241c73509050eae2cd83aa98c7147c9ef4709888e1c2262fc05126ed31769f293e28bcf14fc7c545b78bce16da3b1c02f0ec5020e24e8082833f167c0cf43d586ea0f525dcc5211771316e04b91de988b02249b64c4186ca4d6260bc1132689304e222931689ff149c27f4c0f832a4bea2b4c5570ad1083611b820c8ef303dc3bc4c07805236f21e9c0ef07a52fce1b3937c97d305fc9ae4837870620da5eec74723a92f6e06982e297af02449444bc98abe48325e2c27704fa227a5b7c36f15270dcc08c8344951f003c00892da94634fa40f481f71b85083603385e5041927c628183e293c74d2410f48af807205040724841817e0392242c545090920be34182e8905b0d941088574904315ac40a841c890b12143fcc11b0a251fce16682d11b8d1f4e02983b0891b05940ae814481eb005407a848c8f9317a41f247b788ba116c22189e68f3316fc1d94793809e05da3bec44f08a611444f9477983860c023b8c6bb0b5e1dbe0fa93e88ed715b43b592f10a6227523b5c44325e214c44f14761831202340bb45d98ec21dac2f383c30bb11dae3b085b71c2e0efc70e47618ed6179c3b085d88ed716dc70947618bce0f2c8a9472fa01a0f047fc45d98bb245b22f3c3c70bcd1b162dd81b88d3f1a7c16082d921951a7e7c082c31e55190632082c305823dba320cf2705b242e231fc63f21ae0b64797463f85860b047c745e787920ef48c545d987960f048ab45b78b6e38dc1dd8e248b6f0f141dc8e268b4b0f241de904c8aef158c04881768ae315c420383f1226915c689083f5223515be2f880750a8e0f8a2b3cf7b20160b648de44fb8c22165a27cc0730a120f8a25ac7170e3e1be2252c841271a159a24bc28f052e269a1d1c73f27b90e166aa8c7319ad09c616c82c518e9067e1dd930a810702ec2d2406180c234d469c80611a6a01140418c7d00862fbc1e1856e81070b8c069819f05c6020c03083d7008a2fbc1e189f105c62fbc2d7872b02ea1c640b181fd0356307c138824d015618bc91492a084e3307c069816302d634540a1812b1409020e030808304e207e45f7427183aa4a1211ac577146d020e0308083046a034c0cf81ed18f908d626981070949067e2638d0e810707c40fd8bd880c309c4041806103e2067c63c8c0b059201920cfc1fb046a0b8a030c08304e2067c1718061046b0b245f5419f810609c40cf806518160b1c60d419f859a) (ReplayFast.packedGroup 6 0x11c2d792210b323be405081d523a6343c30c89a1063e349c32f806b088a11b48df4ca7860a16bc8e983470af232cc0d48f8d00123be472280a11c2636f40578ae1087205e40c4836d194e416c0ef8d4914a9329e2bc871f194e341c1a24e139302077c162905b1a0e435214fc29f1c2616bc39287170d762c742d8831321da37fc1e48aea9c270a7c68bc5af02060d1c38f8717060a345c057843915c205e40c48373162e1be43a38bdd0a324c6a570cae11bc305b40554db787860f248ac4d5fa5de49545ee4d55962e35263a3932317b9348e959805e9a2f345c58e89a9060a0d1c14181810e822b0c1c086190f7e2bdc40b84410ada2c5a68bc9a905260c7c52b429f853e1c942d787170d76348c68b4d47850a2ae2695c61908d5345e2d787250e2e1aec3158d0f0c32349c2358d169a4f0a5c4d54d17a20a1a848e14629960a1974581429f82060a7c0fe85af0b6215ec68b86291a474cfc69146298c561c7c38b8d0f04b2186431482971356197432f8d0b13461be42a183dd08d64672691c285158a173455c4d17863e0a7a687c285052e2662685c29713590a7e1a3829e8f8707e49464629a302417c77e8e4903c202843c6429f860a18a43158c9d050a0a54522808f015605e41c0932314a9040e08187c3053d314e629856c99f706f41e94ce7884218da3e1c7c30b5e16b47f6840b1cfd2b862bd85790e5a36f40558577011e186a3e1c71f0e2e1bec3e18cfb04822b8458f86dd20452b8638f87170df61f0c67d8ce720461b745704d018d061aa2570c71f0e2e1bec1208285158e0a5c4d6808f0e3e080c13380ab1b7a06241a18a21069a2b82673c24119ca09042fb8ce699f71f0c7f04ce7852a296a656c44b15ed327614b829513011f0e64e871f0e2e1bec3e18ce70f8617dc6564cb9a5ae15b2656c285052e0d642fa89ad144232ae0478cae99530c7c58e47c38b621f0a64ec24304823aea3e1d12308163aea178d05d03be391a14fc10322960bc414f837b22250bc62d79020853f040c8a5829f05e2408232cc42508c910b6047826c85e31c7c38b86fb23a610b40fe857d0e5a1c7c3958ce718fe0a1414b85f50cb209a41ad89ad06b20b5c15f8a211f1a435408c81890cfa0bc40bb46598686059c13645f586b62b1a216c23f1df10a7e081914b204232cc8e982d71f19040e081842d0bea0a7c21681030bea1c7c38b86fb0e4a1c5c35d82310482189432c87c304ee32a41038267193932a65ae847916bd327683986a114e717f45e547c38482090c75146598e4a1c5c35d82310482189432c81f7155e0c343508a7320e603bc65383008cb308c4120862520ca329c81781e11a5517d6312857b0bea16b42d78c9d1f923f2c65482011b2e1964133822300ea1f0a654c5af193a3f2452b81e11f2e329c32c8d96993b16bc0fb820914ad31264d48bcd85062b0a2fac6250e2e1c7c39286fb0d762c7c58e847906f61b746738fd888f3197418990de885b10b414f842d020611e41ab87250e2e1aec2bf857d0e3e453c86e86a103ee17d40d282b905a242847aa80c31ab60ab43bc802102420d0c10d828f04ee2d722fac28f155d10b6081842d08f33f8c1bd8fd6885b1c5c2bd871f0e4a16c42d786fb0d7610b46248ce718fe18ac64e8d4906f643b487d83f31d5d10b639287170b5e1aec38f86fb085a11e42fa8bcd14ae29642e68a4a993b0dec8824c7f86b60d245704c49a29e43743508b1d050a0c1c5628ad7037a21625e6c1e103ee40d22fac5af0e4a1c5c35d842d0e3e1bec6538343195a07dc0fc8dfe88f332ac14a8a5b069e2922216d14f21ba1a840fb8a58820731fc081842d19a6040c63f842d0482090c2bd85b103fa11e42fa8d490db73ad41f88eb28beb09041218ca907fa3aca23cc24104863acc1fe8ca91b6e0fc475a442d8c4a15ec21685f508f216b46b286db1a921f0c7f483f91ce51f0e20583f11ced1b6e7f5840b1cf1196638f93d306b2287223cc5f50af61c7c38b86fb0b662c7c23c86dd0cb2352480383f91d05196680884051d0517d62fa85ad1b2e3f6c2058e708beb1c7c38b86fb0b662c7c65584799fca1b6c3308fdf09822c02216c62511c6239c0ea857b0b321c7c38b85b10b5e07f467386fb163e17d423c8c9d0cb231246a483e1179a1864216939a8cb3166431288e711c61c7c38b86fb163e17d423c8c9d1b6e1f0a23cd127206e196432e85bb08f132762fa83f12072381c89d85bb079219649d383aa8f8716645e692a90f8646741fe911a979b17d431288e311ce2f341fe8d231c0641ac2dd8047014e1d925e6ce092076450483780470b76196412d8cfb0d890a7e2d78cd28207040c63f8cd30af616c414f8bcd1a920d5c645cd0b22492f361ab85b1224a44fc1ff8ebc853f0c141ab85b103aa166489292271c1e343c69385bb20e2096c14f8cb8820731fc2bd8d011a8e16b47f78103179a357c8074bcd8c56345a2efc57d0af615e438f8c9d05de0ab400a811d03a6099c1a141039a0216b47f78fe31b2e18ac80781031b6e3552081c5ad1fde3f8c2be857b0af21cb438f872b0e2e322c7d885df1f8a2f3437f82bd1e2a3a041f99005084213e430d826b02052f361ad8bcc9b2f0d2456e4d4798fe34046a382029adb0a145094d479a0240947f1857d0af6351c64e82ef0cfa0b5c78a4d479fc6))))) (q (q (q (ReplayFast.packedGroup 6 0xd5c1d5506f8e8e4c6c5ee506b874e1a0426f50698e8615b2832c7430ac9417631f8f129f630c7c10446418c823ec282bc39501ae3d646cf83c31ebd177e0d9830515922b4c3418aff0cbe1a9460283470692177c56d4ac983660c140c283ab0ada0d1c40985df0f4e20fc82b83491591415e34182e7057e1a92829c359075537be0ab841c98933d946878c488bc337bc7d485e104fa2b0a7f3c3c907863f9a828cdbf1fd60f24806504f91ce05da826c443075541260248d2304b93a9e19c81768f7747ec3dd4e2da1c63abc75283f11d4d38967228e2d07f23632054c5811c4a02a232cc3591abd16661428ac0889b0d1c37d426b8052301c1e18049249102a6054865904d618647b28619089a3122135c0a90cb206742bd85790c3609ac2cc92088ec703ec180426b88d202a432c844d13522bac2bd85790c361964054819d04d60822226c19d089a48247b2859984ce080a226cd0f0c3211346aa825903aa06742cc820304ce412431284691dd242043b192750419412630c819d040606fc3cc84691c7246fc1e1918ca07b0a5c4d04ed59df2363c1e18ed495bb39148be83bd2325113681e8ae3089a267a2dec71f0e2e0da437f404b8b7a012a135c61915ee111c18f8b1d06322b542be826b0406177c56e82ab1b2e0a7484e503d88be11144d0503b852e266a175c7a505d540de8d58ef907e645f281ac6570d553ad60658eb48cb3327432c8ffb1f51196664e865914ae09f47fd8ac2a05f19ac25a4ffd88ca02ba7fdc6191fe7023c1cc4def9f52178452b41bb833a06ec6d682c11bdd3fbe6d48eff858237b2748c0d725cd2fa611e823b1d7904ce29c8be924c604ca64ecf1d193a295c14989a882070ecc04b826c8153040c0548eff040e38947b281bd04ce0a3c748828d060e2722748ce911d5e08bc8344fe39d62090c88b4eff9fc63bfc7d44e91848608c47484fe3815e3c747b2820704ce38c42d88fe29fd34814882862522053f8e3db85d900aa1e6430c8f65851e3d927efc05103a13f6e7ed8dfd03c237227edc1f903be40ca1ccc18b07313f368108dc507923fba735d1131bfe0f248764e319cd638c27dcc4c107393ec67fe8f09058a3ee23dbc28f0f6d39ce1218e729e3b0a3c78e4d659aca3fbc1ff8e809f5f0a3c7d74fa9851e3ea2709c28f1c253ebe13b8b349f5b04941a24fa9851209dc5344f9d80aa073a7cdcdaf03c2370a709c289151136c66d88e1304623ebc1e18fac9c633ec41178e808f1316ec71887890bad36c66e282311b6139ae12182311cd53e560dd8dc693cf0a344f3843d13e53e4e80782431cf1083e32e820e91cf059c473826c9f1738ac72383bb1c413dc602984e507693ad619882ae8f6f0a344ee41039ee2040c0548eb50f6e15ec2bc8eff02de186a7b8c10301523ad405787b69edb09dc5ab4f65851a09dc4df47b7868e0c1414689dd13e6061413b89bf1a9218643db4f1d851a0a244c94f19a38218948e14e9f8c4a45ba68bce9f1a2d3bfe30c84649daf0a744174eb5851e02a274fc62b0c4e3e3268bcf7f0c4a3df23b8c1890733119405940a98152345c1cc820914ae1dc458e831727d11dc638b87250ee228c2588c7350cba1a92570ce79014236fa1ccc1030152345c570857904060c7c58e831904d62b0c0e98283009a2c42135c31915aa080c0d983050e3e09ac0df826707320604588d33513510e663418741068e15fc1c087bd0f7e1e9c3ba82e7280a0a6c56e834502320484092811d06e62874588802127922c041cc86710b652b8668b8ae09d2f0c4c1838ad69d133bfc1628f948faf1e3c3eb924a9c9f096c11b4d178152345a713c42500aa0eca68bce251a1e186468b4e13a0420a7c6e24d55852e267a68bd1e708da345c312900c9a2f479c236900e9953371c1de8ffc994f0a14562476d949a1db452547db8fb615b2602c83d108a1e943e082eb029e0e02473c33500e24d22471c33504491db61d38a50853f0f0c7fd40a98eda02a414f85af0b62040c1a3871f0e2e1c9447186bb163a0c4c3a0911521d6197458f8b170df206145ee85190f7e0ff49bf48e38eda345a419c381180a1ef23b6c76d053e02a471285af0e4a1c5c35d85b11a4e0c4c414d0eb08163ab23b6ce2502060a7c1828627068e0a5c3b68185134d1db614b8d49134d1afe1d384de8cb3389464e45e1850a0a5452240a9853e16bc2d88103068e1c5c392862501521aec58e83130bc237c458b8aeb030a0f146a445ff8d061a922f0c625162e2bac0c283cb1a9102a6081829f0cb2189418f8b1d06322b543418e2501510eae0c28d4881531d04312830511c6239c1a385990c0226a4141818115860e0430c87bf0f722bdc3b687e90aba207c1d58441010e02a41fc841a875717840438625014e10742dc83c307562094414881d10661afc2ff46598c4a0d1c32c8a5695c3295c1498e25135119661828293135202bc570843902f2355214fc5af02061c5c392829f0cb21aec8898ca706262c72653c659222616bc8e9857f194e069465482b905a243547c680c327f64cd2654c5af0e4a1c5c35d91130626349a653d113035200e41688f8c8cb3329c0ea81fd20b639140238e131c4e027c65485af23a648842cc865f00d60f1c1de91bf0cb2464a713ce451352028477c4e139c2638960c58ae09c27329c72281fd20b6) (ReplayFast.packedGroup 6 0x12d45968b4509da150c5a68b51074e03a41e886bf1002105a410c6830e82080c0d98c050d4a195c41084b48f2302a430785df051a12b48ef45df895a42e4631924301522c64189860f1582183457a808915d2062c2bc86010bbe16bc3c88aff09da0ebc58383a721862b4c18c932921aa43e23c8c5af0b6215e41ca865f0f2238841e1915b0766013c99a45dfa4862c643a086010412080c18c85df15a613b48618b06a17302a4256860f205f492c52a4e2393560a0c5624c638152183c2568b60973f2ae4141899e96c3455c4d34b559c4646141e49150965b16c41ca865f2412090c76648218af216cc104820309820c641ce800903a51dae05486310af217f432e876b0b5a16bc7e6923523f51dae2bc8e4923a60f0c1e49197241248d22fac60f250d12b6054860d0c1e2cb42568289095a17d4054860f0e5a1c7c38b87250e8e061413b876b03162084921835716aa2d845cf856b10361f045ee8305060e082494f8b26973f146429784b50ce22d225aac357031606143a385810afe17f429a8c630ad62d54408881b10721f043749277251a0c141838207164e070c077810b02460372410c0a90c1e12b413b85f50e3e1c5c5358821173e19ac37c8519237520861ab81850e8e1c5c39285fd0a6a15ac408881b10721f04374926f24ed1dae2568277051a06143a385f50152183430787170c021c9489a89b513820c7c35d86570cd619bc277835725d6270c4db876b137214c440983a727721ffc410870b217112b62fa80a90c1e1c7c38b84ad03aa09f492a8311205e4754563502f830a1d1c29a931b16270c4493b44ad830a1d1c2fa80a90c1a16042bf871f0c021c949929345205e490c57c8aed01124cc4590934b0ad62084409880f074a0e9c3fb87e116164dac62280f109d213b41e78b1308e22c0c8c98395143e035c256534b8a3214bc25a867116054cc6044818b030a1d1c39686010e4a14d42b58821101e206c1d283a70fc21f045858c4524ee03c42748b13060a3a5c085848b024608243bc80390041490e38b8725266140be05485f5268a18340c287470c1e1804526925501121db44108519248640bc52d476d89de1db29a2c60f0e2e1c945628a4526630c7c35d85af04114c960c287470bea02a4306860f0e2e1804392913526620a0c4d589a1063e022435d866b0cde13bc4d689a3133e4c944d253318e2e18043928ac51576266418f80870d7619ac33784ef158e2af455c8abf264b14c4991c3a710414c5e39c9324965b2b8c13b8b2ca53f16bc37d92e70df1294e08d81448beb02a4306860f14a617d4144921c8beb294c14485f4a06b0f3c8c945f58152183c52983150e7e1c7c38b92270ba209f40c283ab0ada0d1c2fa8813107e40d437d4a53a53e09dc52952e781de4ccc08580c326452b2618c820894a702a43068ae301524b9c94f9317062606140c5873f0c1a1c7c38b83ab0ada0d1c1ac880f0df61f842d78a5304064ca4564820894a727fc92f8a52a6531c7c38b872501de0c649998209021616bc06186fb0df24c8e26288aea62f02a4973860f0af61c7c18983ab26170d1c1ad8c7f06b228849e99309844601b499a43d98e7e197c29783d8a5f70d6c1d5529f81521834307929f062641fc596c44f16594bae14689b2a53f1cfc054860d0c1e1c7c38b8a4506264a7c318843907560d1c37d85af0406082418c8ac8a53f0c4c2fa8ab9253e0eaa973c0a925cb44ec31852d78cc2035c25752c38cbe197454d4a53949a311452952c18d561a943418acb0ba2291a95ec9a10886267a959c813102220fc41c86a50e164a9a8a7c457229d4abe1b486faa3771c7c38b87250cd61aec37d830523754a8e0368222a54309f46af8a54973f2e7c13b828914d92e7e563827d14b52e2e5cf865f17151f8e60b87e318892cb6599843d16594a7e55d844315814a7604490c381d2430a94dc6e30eee04ba898c3d122614a3632e866116914a2695e93c0a50f09dc1448a66a4fb10f441052758d860caa937c3050cae1aea861c3a70d0a430a932c28904ee297a92ec6310151496e1ad8d5ea4ab296413e8ac4a49709f45605249a44e292a923c5a5208d075e0f681d71ba1490e29a8a5495c72b8c227843b15e9490688190f10776439291ec35b209948d6713820295c72ba421e8ae287b30f642b2522784fa2ae2911d223243b09f490e522394aa488621e8a4ca43b2aec21e8ac0a41b07e40ef81eb1f4548262d885af230147ee11d8ed49c63482471842398472334a8efc2771379475633586fb068e0eaa8ddc3471abd464e2a3932ca3170a0c563515785062b028a7c9a1087a269a89dc60d08cd44e639f856ca25f44bc89a828904fa266289ad12f130209dc4c1512f85260a34a0c4275936609d44c340fb81f60c0a890c5170962154a87ec1eb1e2504ce1b181328bb74e742ed50fba38207b480850e38c7e19041e181baa1af4b942b5505d837a0802656ccad13513e5639f8aae8d3f07e40f5869e8c7f18fc34fd05d21ae408a31cc69f20223c341628fbc80bf18e402f41bb83763e5286bc2c505b23f0a86ac65d16351f5e3eb804aa1931ce429892f0a1874d2c20e50b982ae1afa84ec53906c2357a845c30d1a01343e7b28d0e888b11545608ae90c32111457a50899fda07ac70e5081a10207e40f68dbea10340340f58e36a0ff)) (q (ReplayFast.packedGroup 6 0x207c3e08771134231149b59035161d1dc634183130e8219dc9858b1b07022ba4360814f092e2c3c4178b070536122432a42df86261d0432f80d702fa0d641c087bd0f4620fc16f86a5033a1a0c5648ad2854b061c396872b0e4a03bc18c82ff25761de415280df10963fe217ec3130ee2329c50c865f11061cfc3068399015206146a382fd089a26842b68813101e20fc3f086a507461a0c4648acf19362b42410cab50506266a226c60d0c120e6438f8afb0eee4c2c60942fd994e182c30480a90e4a03bc18c82ff05fa23c40c2860d0e3e1c5c2ef8649229e11346a442fd8cee208415182fc8897060c225856c8ee3329c50c865f11061cfc306839906261dc40c292230ada204c41f92c08ee30c4c1cc860d015206149118d49068e0d243b88c63156d220e6538a19073202a444189fe91e3166410448838626197c39f88831a1e285434186a51086205c29792ee9107351c32f860b0c121c94077831907a60bfc85c87791426343c441859711e219248f5836d21bd284e1b9867714420d6486f49ff87320c4c4ff8d0f04fa284a4ffc9ff148a14cc1ac92a094330e6457f8cad0c12183438f8601030a2af457880890e7e0c4c50c8d97087a15b440787e108360f3c8c98afc9b2f4c2c8268ae4943328646b6c5370cb1329e0aa80a9163a2c5c5808d0f143a2c74580871f0e2e0c4c6a38ca7163d351e298925a9a1f14cc32cc3130cb1186e2c2858b0c35201e2ae8c170d8e201a2efc60b0c120e6405485df1a1e0a0c4614d0f8c1618241cc80a90bbe4b6c14188c495fb2bc41e88afc995b2af414189a28eef462c4d6412f825e1ddc9534ca7960214bc6af83471b2e1bec08c93cc993712245e44ad1956a2b34568843d188923c650b83470c121c7c59688f106b2220a478c72d0e3e1cac39292db23e206640cd88f0942f0d641a48a1698c709f452442fd86de31fc86f40f785fe0bf407b81ce982741345774b2d85460cfc64d83409343183457148c99192231c96d48f1a3760c0a410c8ef11e2165a3b8c6090e3e04649e983410332088c151801d25b517fe29f929a8b7b1cd481e4599a6d24ce20aac15509e205542ff80e110424ce41cc861d0bc2166465381550bfe11543a183050632455c34187711a1e15246a385cd0d52314c41e814f0b7a1e9476b8cac8ee319743a187711086205c29a90648bff0e642cc8d6d02fe1154653906910261d0c410818b0c3a178405485ff246a0c4c4d045ff873218742f0831922ae1a0c1828d6d0b3205fc3a19069102620fc63141558732166459681550bfe0e6430e85e11a8e2084277903b063e02a438b87251826477c6b64c138e8620841cc92d5101e1f8499a80850122304c89a45ff873217fc2cc51fb81e213ca4d0c83f0732455c3418c628bff0e645968ca70e86197c22a89a1108617fc1cc8ca70ee220840c5861d0bc202a491a49a1902e14bc83245ffa2ae0c4c2ff47718c3a178418283190d4a1a0c8ab415587322cb42cc88211a1e14c44d084ef2076351c22a9065101e20443f087730ee205546b647718b3214c46a39065101e1f8430e91fb226a1dc40428c1282ab14c40bf836324f205546099335012244d24d0c399165a343c653853108aa41944098811107e20e418989a0a46b03bc904c10b26d2082281ec17f207947ee0c480910155477e0c486bb04124da46de81430dee48428eac10f06a249e28ddc1650689465e38f87170a92461633486f8a2af0a1455a5135850a2aea85cc19703360bf281ec3630a721974428d2b325e1201e403885098c7318c354503b850a2afa7fcd3fb02ed343e1428ac6995b0a1455b4c638b9a351a4d0c7430cb614c44d086a70e1618943704b2d850a2af2410c61d0732343a27dc61509f51dbe21c844487334cfc1cc4445830a11121ccc6190c1e0e6405488e511d24a6441087250ede33ec56a84ed161213c458e8b171352060465684458e8e0c342b684451025268639a865b0d491dbe41083991342183c30c8b17195a2bdc4d480870c021c9467d84ef15aa1dbc57549a18c32183c58b8cad13522c0458e81830e7e15b440d87c1102620fc38f87170e4a33ec56a830d17ba1a0c24186a5068e2c7c32b86fa89bb197c06b807d1ccd125e07486be888b20fc26e865727b90e662228399092d26760df80568c2f1bec5864445873202a430b8613165a18643078c6308da096422288210e4a0a5c0c290691026203c3ff87ad0fc240ec4ce84ef1341267681e81bd06363fe417e93a3075e269414d86490546082c1d38c13231e2674878815505960ca281dc25918c611140c29069102620fc3a188210e4a349c2e6908b19f640ea7fcc1bd06361d8a6aac71f0e2e0eac35283470cae1b6437d8ad898c735541ccc08f0c1e18641cc4b2d852e177a329c19b0722194c2cb49a19342266c99b89a4946323ac476859691a72344469859690cb237c47085969043183c400d33f19391a7e34f81ba8f234b2432486ba89bb1a14074871f0e4a1ffc3d384dc8edf430c584476b9ff20ef47f6470783664fb2355c199032e10b226ec4dd26ea11c414d86548d4f1aac38386a68beb1bdc33b45df90ca218c2cb44ad8ede28c220bc27725d502a6054843924b902a6054860f0f2212b42ef82770bea1834599924316b21dac5ad835706262cf40c5860126522c8c34188210b5e) (ReplayFast.packedGroup 6 0x1fb4428885b01a60374070812f12d2226c4b8835923fa04ca097c12f119a1ebc4b58363112d1ebe39f87af1192234e34086be919b0d6444648c9911e121c4a3485b8286154426a48518c924a0a3f6c71f0e2e4b3c26186fe8733182499a8091011602bc1f0808d0f32182c21c816d1b7a062c145872d0e3e180439283470732142c104810b040e068412681a301a6074c74a80f925ce216c42484f3264e14542cb93f7025e24dc482896912b625144b88739030a1782097c7e512d6225c4af817d025d1f9618983aa8d7f0e9c20e87e50fc21ffc40787ed0d7d1ebe449895d090f14e432c4399868e4cd404680910f3202bc3058439011605b40428dbd03160a2c30083050632041c0e98203032a068412681a301f213cc42892db00420a9c1cc83ab172e2ea45e090c316e90e6638f860907c218041a3885125b6008424385170f5e0dc40a28519073103e639280f88f5f1804276885125b619a43d784b490a30eac48989411266430c4ab47af8c0214642a1839987560e642ad86810f5e23245bb885117211ebe5d28b7d16d61d043d748c98d02430c5b98b6310a31d044034399977e2e8c5b88b7f0e821a0c403428b87322144145860f1e3a0552441c72d0e56099c134904e8edb1cb4395876d254648e2198c0cb06620aa2027c04f07650a2e1cc8851225d09d6145827904e9214e34083a71bde137a428d33f0732062c0aa80a90156022c0d58e310f6317ac11145df853a4dd22cccdb1045608f4843907d07863772226c07102ed0e660aa844d0b323d943928cfb0c320a3414789f913920c3414783990bbd1dbe95f81d28b3311347fd8155051e062c22680a91eda220c0aa828f04ee11345ae8b25061a062c7d7835720fe413421c9271167d04ce0bf813289131704103444d8c1e18340aa844d0f6209dc42892eb051a26d41ab831320991136304860f02aa02a4984844d06321662226c60f0c1a055422688c916822d645938b3706ae0c1c826444d8152183c30493090c1a05543008725015e10e4478830511a6485c0048a8f266a1e64042816d11921d0442983ab167a2c8c466855d0d0613a422684890ede2ca2469c60f0c124c2440a45998b3238c2466cb3d16462ccc8618b4c919309dc0aa48c5847a41c2428c28d137920861578302902b38c40aa444d8c12182c306871f0e4a059c0b6808d089a0d1207cc4e907221834396872b0e4a4b6c07c80f51ff102b60c480ad02891ec613b828d13810a2e4d9828b14bd1e463d88328825f1b042968111025d1dde32e873f10a11dc629b93188edf1ebc5a8476d8bd608822efc28d13e511169038e928733279c83f42fd97a62f72152c28f051222e20aac0a907320a9417e831f02aa23c45b04155854a0bf43928717063e13c435d839901520554324866511e24b243bb8cad1a8e0c1c4104155854a055417e84ef0c1618343048399015218044698815119a111446288e10316220c464449786b24f22226c7990ca613a2222c5df02a90bf61cc82a502aa183405486090c160bf481789a1249211343b784970c022914526876d030a1d1c222476f8e2e1c943c8444d854a0e640aa831d249218344d0844d092f13bc3b7877104fa06143a38685157615b49c78496889b0e6415281552492183418e8601148e1134277876e919b233c4668596918b236446b92da902b231446192da82ab0a940aa839915862f344d48b1709de2c245758601030a1d1c2f0816f15ed1b663f487be8c2f16fc71345e188860e9c222c8150ad90a960aa8399015218041528445158a2c743068af909da2c2c711925515da178456b88e1163117860c58882888b02a415285e109da23a41cc899b031618343008883088a2b045698af5160e2ba404480af0872430a222c60d0c021cfc30b8185088a02bc21c856d101e1f8436c830d159a2ad404493148db31a0439f86010aae06142b6880f103e204c41f87ff0e3e1c5c1d586a51aaa0d1c32b86d9266e1bec57d44458c1a233c4668acb25b62b8c22246178e7e155c306871f0e2e18045798ae7159e06142218683061a15b41d58813101e0d1c41f881f0d4a195c36c86169337178430682a509da1c9447483990e3e1c5c5b08b9f1426266c18c83d30ef24ccc2ef831323d619241d583470df631fa40ac8152681266e1cc89ff1335284e22e92bc93ff177c2228820933726941418abe91d317843068399205e26844ff88e9133527fe27682a493434874910499b87321dbc305860901520bf4222877091d30e64152912f015e182c304839901520bf418986090e3e10e41d58347165a31fc8cb8a168edf294413e8abe8bc30a940aa839901522b0c58b85e1179a26a40c58aeb11062b543b784ed16111dbe47488e50c02238457b86150c2202442cb876f25fd238604484432185220e07783192411113652a8a45149a488494e42df82fa0d641c042a5994e0b7c58c8b03073202a4304860b1462388c92a8883143e4c2447688eb054a3a5c6a3844d17562f1c1d5834915bd220e3928747030a14cc96a83591022357c3b983051d2e475499982a315bd1dc655a827d148d0bf617e8597178a230a17ec8c504fa228216fcca71432182c3068609073202a438f86010e4a0bf456088df11c22bd44328b61205e157432f874106260b7c50d82a515a61a0c3528843107a211440187e90f4a))) (q (q (ReplayFast.packedGroup 6 0x7c40ec8dd09b9337246fe41e39c3207ec0f181ef1f45386670c8f9703ce3f5270cc1f303b640ca6e4c1dd1b911e360f3878c9b4b38646cf8da5093e36b270cce190952128471f4e199c42128c70c4f9f9f3e0a5413e89029f3f22e414288a29dd74e0c2794dcd9dd637327c9d0e51bee0f248814f6d887a2e1278ecf5f078e36a2775ceeb03ce07cc7cf4eeba01a076c82a4ed79dae383470183c51c113b5e76b83cb0792447276bd123078e44f2769c42924c13a4e7c9823d1dd608ec7c94e2797360c345b34defa3f6042a6eed241078a0efc8704db181921242419c6811065365e8f18b9485cf1a0c1734cb9877a3b4a64dc21102320d941a14c6384220d9c1284b3f834208223ddc35b0f760b7a57ec4c118192bc629e91d4957710e4318499b8f820b7a41dc66127711f6e631927687471cfc65c83a281f303e497284868fab0ab42c8920e8f6b17a421083dc890f03e438b8b2705161c7c4f9873f090e060c4cd87b50faa061c1b586fb0dfe095422b86570a321eac2b580f101de204c59a89c9107e0c241d147d5851603e4593848713361ed43ea89f28ee3115c3b847d5a3c226843928283052e0c4c3298b2b14462f7408787bd0f723a443d387ad168e1f544e4831907a64ccc0e2829b249e494c1948b5304162bc40d182528fab0a749ba84ed15f91ed64f987a30faa20ea3d5c72d0e5617ac11387db00da05da388c68306120a7438887ab0f6a20be41789e782a60cb23eac65d03061c7c141829706b60c4c3ea8b2b0d86355459f8b4693371c5c07c91e1164e0a2c4d0872d0e3e1cac3928db11b2e0d9c12b82550342068c2f582171576279c2cb899b257e0c241e989c893cf1c7c38b86fb0e5a1cac4f386490682056c0b38841258d266e14587170e3e1bfc37d89a109f619e44cd87c9099a38b255dc28b134203e438b91e11b62365c1b38255042e095c0d0920f0bd6068c38f86fb23b22aec1a08167023a008402b85bf19352aee38b871f157536c638f872b0e4a061c08c836527a6050c1a0821701be036c9a6920f1bba4f526cbc0f9164e121c41dc7a3107627ca5bfc1a104ad20ee1418297062616f451147a3852e2dfa243c0f90e2e27cc145872d0e3e1cac2438db1166e1e8c0c3836b0dfe095c12a85490ade17ac11387db181a01b4968817701de03f44e58e2c8f4703e41458b2710761e8c6cb4af18e3e150c578850f0bd2165a596c5430df11e8e38b8351021e3a445ba873f0e3e1c9418982df0f7a1ee43d187a70f5a2cb44e4831926660a6c194820b04a6067416d86570df2378628c8658965b0a749ba8b2c9b6303e44f98b2710761b0c1a9865d0626061493b8d550f7a2dd441f83a3165b13b4596448781f227cc8f0828b13421cb438f872b0e4a36c459b8487030e04641b293d302860d0410b80df01b6483c9a681771bbb013404c83d30c360ab2243cb2713e6121c6cb4db181f21c5c593873f23c20a2c4d0871f0e4a0d9c37d86ff04ae095432b8519034206149788813107e37746d893330ef24e026d8cb27139636c26eec305063236c635286831391365e5a7897c8ee3060c3b84d558cb614c49dc483ba3de2742066d297019a20ec206840922c9352621e8870994f4ac4953477180fa1dc264dcc9b0b2d2bc62a18af099371c5c38f86ff13ce19249cc854c8f7715043dd4bd397a61a9a631cbd31621304e9488ea9014237da5e6c199032a093a5e0d24f186d2efe1418b5a967f0a0c5d28b53090a2bf2372c5f70dc9272659f89c8975721e41418900900f148c4034ba98c56189c8e94ba58cba1cd40c0831324ee2f4c9ee4ba385a63e025bec29716f92e7e41e8b1096ff0a0c5af4b7d85062d1a5bac9e9050a26da5b9c31305bd2dc60c1913896c706142b64b518c92130c33c46e190721b8259fc297167d2866396872b14324c140e94b4f850a25da469c4430e7e234a4e5c31313952cf60778a1893932cf44e449ed8cba197c4f64b4d83061cfc22e8c5296830a0c47b4b3f85062c9259ec285135d2cde4e1828513f52bce14b8af295ff05f457f49b39366277259acafd165b2cd44dc49f3965a27ca57ec28315f92cb614b8b2c95fb0a5c5a749f395fa27ca59ac28513dd2cb61418b5693670a144d94b27964e476c1418b5c964f476c4fc4aff86b220ca57ec28513792bde599828313b52bce1418b3495e31c7c38b918490b7216c21e844f12512b7e1dd8f3695a33e1c80d82c1219d20a641491128e8b1d141c047db80e228521e6c7db07992b3e3a08380959b17dc8e84abb8df6192455d4acba27e189489e4ac387e63d824cdc71f0e2e1bec4cd8678957f17dc95a475f8ebe3c5255dc71f0e2e1bec37f84c301a928ae32482ac9453024421848338e8220ca50cc051073128562f58226942716fc1d749ff82ba37824f3c71f0e2e19a437d49b586920d641ad8a2a934306640ca825293371c7c38b85430dfd23c61898b6891d31d043a28b9a91af09541a082268edf030c3b748c9980a2c423b7c76f27f5216e4a0843b12651ebe33884b488f30d6c23c476f8b220ab2329c359069228a21ccc72d0e3e1cac38b876e826717a41f040f981f202bc99a812f8122119207cc0af08724cd4048808b011a05b40428dbd03160a2c38f86010c1618243cc83e10732095c12a81950342068c113921901f20d0427986530a2e) (ReplayFast.packedGroup 6 0x10340008c8d0736327c1ce8007218a316485d4001a316313c1fc840d191a313c069840507f200041cd85ad18b2432c25190c498b315ec6068c33073a002c00283e1219a42cc20983c318b1000660690bb0736327c000839c991b303495b84e1191a433c61790be991b32341e190b5185e42c2646c59b256e135c6468c2f198e3f02646c59b1f7632348584cc7a16a32360f985f9282d31662cd8fbf216607cc2fc880a989f0fe42068c2c985f140c24a4c2d87360e742bd8deb1bce002c00289f11bd1307616182d505b23c8a5fdcbfb05820b4c8514bfb9eae0aec7994bf1837a09ca5e0c68d1cd91aa634086a88263043c1aa8130973f2f0491b4abd8af6162c33d426b83e609aa404c295052e265a3f3c25b0419140614e908c883715849b7415187a21b1c0898c170a0220240a887e708352ade0878328817f02fc07280ff26191fd63fa8810956b14741e885018ad64e34280432d8e160cb2372c7370dc929ce2bc85850cf50c261a98308889b087c036844c90d321a477e8ecd07fa3bb2200c40308023b2a434c86907fe102c8e14869a30210148b847cd8f9a0ffc20591be8f9b45f4202916c85d70ff41754785849639ba2d4c14104ad11f60ce8fb7215e0b047b143ed87fe102c8074387a7b629cc58e43258d1a0bfa0dcd2db0c5d029623e81b880973074020804b03c234ca025c3ed198e34dc1c3820d0f2a1e2c020804b1a4216a4692879d064a08a4396871b1a6618bc31280a5053116a61fc8d3687db34dc1ba837919aa0fb2192cd3706ea0c9495483ed9a4a0fe460e43259a6e0dd41bb8379198e0e1c1188ab7156a0c949dd85a8864b0c94689837706f22ad41ba8ab7189e0fb42d4c29d19bd0fb639183750e360ddc1bc8c6b17e234b469d836f06da128c37c854915790c961bc8375156e1c8c38d8347069e0c945638cdf17e21bea052c09f014a21a469443878082096c66342eb872621341ff83fb1de906d6303929c816f1cfc2e8830f036a3404629883d029e0baa032c065016e34c2032c06518ae323205cc0a1096d01960328bfa816f30b42058d6880cb30b40178b9f031a15842af8ced07da35ac2d480651a9a31cc666806703d647cc3bf87850f9a02e46988383185e0e5c3a78499093e02dc2488d5c8173157c2b183dd07be15ec1cf406587da35ac2d48c2d03d601a41c38ced005e2e7c0c691f30efe1d3c05c806487db30b40ba81630ac602ac62c8d4d07da119c6ab4ced8ac2158c02380491ae531666b4840b18b234c2617c3c918612e7e11e8d68817302ec05c8ced12563572417c4552271176e39c85da8cdf16840f98c0726ce30ba184c309053a1a0c3618b9f0f4a1eb441746678cde199c2cb51bb82fe4c7a8cec6e3269e2b3a8cbc55327f9464e09286d50681462e2be839a8857059c2158516a30b10bc218872502da13a28b2c6cd0a2d455e21784310e3e4ea2412c12526791f6630687dc8f0f10ac02745f98fb21d443c38825180e17e412e514f807a16c490b51398e8615aa837c18520dd41e6332866b09f5016603a80588b8f01542e350758d161aea7f3d1dd03a53ede7db82d905863c926ebd07520f20f0c6eb476ba2723f9c3b5513d820e438a2e3c5c7076544e66e18db9077636ea7dbcf07058a3eda5c5c64d05552e265c586610cba2e22327c64f12a6197c4b8464f8cc219744a8464b8c9e192c3984645812648a2321c6450c861cc289ac5af0cf51a26367834486574a9419546878d121a1c2cb51298c1e501a736c31d10b133ee3468cfa9c971d0c0c184610ad92df672582c51cd918ce231860d0e9618ca534d12914d20a0c4c94b7596fa2dd2843c5c30e612dee961908695e70d6c5bd49b395e626ca894c297050a260a882c4bf04e6186450950c381be036c1bc92f702ee045c9a6508795321984559507d932a0a5c5574a8395062a32838c579243d2dee1a48b7aa0ab03bc0854b01a0aa0a5c1468b008f6f1edc4cf829715d541664fc828d163941564f4828f13451aa62e686a89b9f373c8bf504f86ae0d6c577503d8b0a013a541ca8315162e944c3503b88e60e9c89447d5833603ac07787d4a06b00ec1ce50338bda0f724f3c7bd0f721e9c3d689e705d140be2a48700a0271c7c389862e9bbb03bc181406180c230c22dcc74d0c6912de02486250b3607e42dc83c3096d317e23d8d450aa50ee69208ddd21d60ee487b47fd818e317a347c51b0ff903d634780f49ff71b348c947638d2e1d8a7cec5c71f393fe61b493d0800312640004b6990b2078e0f1831706162da27d1c4250f313e868ce8ee19dc20ff420283eb1d853aa67d08ea907fa10147524ea99d52102c8724fa1a20a43b41ff8eae9f3725644b08473129d3e5e2f483dc9dc33b841f683ff22c93b8676583e71dc13c465448455150d3b662288aa8974f1144227843b174d0fbe1f78ed89ba714ac29b8bae9b9f47242508f8e9b93373c6e481f303b64162537c5c10399078e545830d14dd07760ee905b2042076c72241dd83c637140ee8dd283c707cc0f14e8b9afe0f247524d859b0a0eec6c64e6987920ef48ca4dcf9b9e37040ee8e409c7f39fc0ed8e8a9c3335ec0ee8d8c9ba339fc0f38e689b93406c0f38fa09b5f404c78884a3203d079612d878c83af48340eb8f9a83c73e940f3902083b3078c0ec8dc31b5e07946da41d99b92)) (q (ReplayFast.packedGroup 6 0x21f4514894485fb25a44ab90af0e6a156c29682fd107a21161898b108a5b25a41c686050c0e259c4a08bd7174a21e217ec38f0722207ca0686c122a9053e29684ed1226301432e873506b6053c7e188fd12020bf49ee414f9ad642bc4ab893312822c44421884510061f04835814f24ed35ae1ad885b075530164828969126e3f0c91e89449227164400f8305062624141888307117a418c48b452d86b616442bf86750022485c00f838b071e0e444898c050a3213548fe80e10a5a0dcc41282af2131301680a8277120235ac4824913851616442bf8675180a4054144828d122540562c8857f0b1a161c4328d6b1461301600e858d07160e3c1c8851909aa03842968825044a4052489c9131abe0c4c18388bd10fa245c0478bf092271cec4b48879116e42bc189808f0f3a2fc458881b3180a244a8fec38b0722041c26a51fb9e6624a28f9c43908863ccc4a345e18c0e17827cfc38d1f862f5c7cf509d862e42728f4c4391e662252857c38d07221a0434190ae96ab0e2c1c6838f16a9242e1c68391121630dc49e50a3871a0e4485151e3871a0e444798c3711f9221e1c683910d021a0c443491192aa30dc48846e18dc22042466c5190e8e06142b5881b0f8241bc93b88cd0a9224e28efc38d071e10e42248a29125147761839276a3b724041428966a3930c1c484518b871a0e3c232846f22cb024421b515592be209449046058c0618144a08fc3120145261e8932a90330f4440c50d782d61cc2869c30b11e5433e1c68fc317ae23dc1428934a167023c1088827216609b2866c8b3074e22b2865c6050c0625147e18904a18f1aec38e86faa18b18c47e18466a17f164400f831920c706f49d192d904220aba28fc5190a72147c83147d5831200740088ff90faa4f5285ec51d0fc542ee1c7839122c93cce1c6838f1e6513fe29c817f0e7213fc9c692f0a16b023c2c8801f0afe0044108836718c609b496f81af216706f41564c1d855a3fe25fdcc1d17f542c62ab855d128138fe45488251169246e1c78391123620944984dd19ba207cc71f50af922630dc4ab50a79f863522851c86b186e21d2846c73f0ac9418e42e8f2910ed416682c89690e8625b282cc73d0e7e259a815c93127e624a2443c887186e224a80ac38f07224ecc28781670e3e48a27efc38f072201e244ac45708822502296c8950a5a14e44af4895912e147c44a413180fa04c231ac4670c693f461c5838f08ce3e822ffc0d70cc217fa7e1c6191f853f1e1d38709266d3f0e1c6838f013610da7e0cfc1052609f44334fc190c20a0c4514fbf871a0e3c30684369f6f14bc291895e9e6718342174f2d8e3a3baa794c11b2765259629d852312c9386e8bb8e1b078645524f3c38b071e0332381c09b0e0525264868c37129115c64f3895306b625344f389532766252c1c5838f0a3e15c48a449e78b2215fc4f386790e01279e9d9894b0b22007c794890d055a3fe448f86c7053a13bc4a483070692253434289e717b93ca63a48591003e4b249b882ae9e4f319492780cb24593c8e2bc858503713bd681a81449dd3482c9d84ea78626296223cca5b08f2296274fc18727a907a60f4901503ee3f420f4c1ed03d24422529c18714a539be1a78d549cdb102c7584deb84220dc412b432b8d860caa3ccc77d1e210cee554829713210c9619282d517f50c961928f17057e3c02192c2bd05ae3f1a17bd3b10f3209ca170c17705ee0cec17083249bd329ac14189949bcf094c6b9ccd5019935c627685529ad70c4c6af4d6988ba1f926aec36525f9355e2318630816f1a0c05b4adb95b60c245694d5182fe148486b4a358a3a14dc2978a34987f024461f4d4d88160fcc6a84d3b8a6a14bc54d447d9f6e11f269bc0890c0e49f2699d09d12e500de2d5803693f70a4c4fd4d31932a0a244d542f785ee3a9a696c7130ca934969d881331a4934a62bd8d709a4f25f41418a229a4b18dc1374d218cca19ac2cb4037806e3492315cd210c563a7a692d347072d34868b6862722f927e683e8295052627e2689d059051e349a680c9e905262a5a565d1e9159533b63e68ef90f9a3ba43e683fd1d91337e13e8293136d333678982bd1f8517562c585d4998f0a5413e8293137d3236048808b07c130b630780f88fcf39fc0968f128f3b023c13940a381460e723cac0910c1a118c3ee478b81de3f7a11cc34704711b160aa862e81f71a5c07d447d88fa3fc22eac21510ad02e63ca879d05310006000840b017240ac616840521520fe48538de3008e009436290a51946418a0dbc1e10c4a16ec2cd87e704b61e543c58755036e0c342ea46c583c21f9c12d87950f161b1205ccc2d07f2102c00090a7080a42a462c90a51bc6009601280b898b3107c2e34c4f80b24b141ef47978eb61e5c3f34c2d8816000485545f980de108c1ef426b8a1204dc2a64001881a09ac00085f920690006000826b1e5d17e626790ce84d700041fc840d04d630b491284c11e5909ae2cd800118ae313c20283c3244a3cac780824903e609ac2fc809f1016104c2334c4f800210141fc840d189e316462190c719623caa62ccf27196242d2627d0bd19623ca2621cc33083e4864003c0090016310c1d940018002313c2638c57000d313e2608000800f10347e082d921a50006000800d073900068c58c4f181a034c20283f90816) (q (ReplayFast.packedGroup 6 0x500c486452d816e044c48f8391071e209436b838b0a960332089c0b70b2215fc08986730c9e0e2c1c784dc8a1f14d41f383f10dc24c5a26ecdb325a6459c1fc8ecc892f1b0c0c28e6e881f146479489648503150429e895282270a0408990bb02ce056c05b838d072202c477587150e4a18bc8c5428182260e445e4814f016e0a0444b889110ba115c44382fd86260f62140c1132176059c1c6838f050210e421888951a9221e2140c11300220e445e480b7003e0394140814f016e16442bf86790626414c26e88788503044c85d810d029e02dc4a688730e7e0d443b84151829e02dc1c6839102a1044e089874b016e0e341c893b71dd5054634086831291044e140814f016e0e341c7839102260bf40a8894f12ce2584347895908de46120a8c11305fa3f0c0a8840f12020a1c43c440f8d8e15647e19059029e0e341c7851d08aa159440b840f10461804237842e881f1a0434191e3050e428a0a8c8ff050e21da089d059022605444b0829710ed0a0614082fd267e103a225c43d2179103e20786030c0e240a207d05902a2258414288fe861f0e341c886810d0624420a8c30f0a3a10f40a8430f829e02dc85788071299044e386860312ce25840c2843d02262ad217ed059029e02dc49d8941128624fc2ab868f08aa146c363890b0aca1a0c4098817104620fc310908a850302dc1c6839108961c94775414f816e0e341c7839112a225a42ab852f092e053c4b6905921961154832880f102220e41408925081e1b941874281829e02dc1c78391104a0bf42a5828085fb0e441c7882512c625a40a7896d08aa02dc4a8852f20ca203c3f0849705fa2f1c2088945188a2414108828f11d910462b180910fa9103e4b4814f12da115405b89510a5e419440790cb20b2125c2ab838d071e0e441a9830f92e23fec4b186c7061e207a0a7c38d092e0e440a78963071e13dc38e80b71dd5053e4b4838d05fa2f5c4a2843d092e02dc4a8852f07160e3c27a83d1029e152c977880f10221f8440287df188a305c482892525c60da44768937072a103c208824b2235053e1c682fd17ae053c4a2449792d2226c0bf80b712a214bc1c7839125de20443b984970a9a20945788924892f25a405b89510a5e143c44d92ef10221dcc0bf8fdf092e258a287c969113605fc17e80b712a214bc1c6839112e2154c8648281101e2f5c40289451032258c243cf2d0771117e33c92ce87730e3c1c8851708f6143a187c67f1dd50a0605b85910afe19cc4b680b712a20e2c1c889710a7617dc0abd1c522f2127c8e8414f926e02dc4a8838b071e148c1e8839522c102de2c6857f0b2202dc2c382811462053c4b489370a5a1d1c5b188130ffe0614276895b061e055c45e829504fa25b49a8890482af055c48280f90bc2112c4a241579f8642fc0ab430f816e0bf643e8297050625b48628904850302dc4b489370a5a1d1c5b188130ffe13b44ad8229051209dc14588bd120a0a04146887c8503112c0478bf102af251499b8916816f13b40ab828110ea02dc7e1828311f902de05b84ed02ae24bc1408875052622cc18c838b071a0c4c23383b8850302dc0ab845f09da053c17e895503160c3c18c905501c20a04449430f91660a5413e895926a223f205bc14f02ae117c276890f125e181405b84870d0624bc43a830f11660a5c4ac874b185a18d205bc0b70c0b0e3c22e844308b621d449e879512b102de7e188fd016e22cc14180f9089621d2243c4ed02ae24f40a7845f0e7e062c17e89550a3a159440787e1188a4e1447e430f8ba20c3c5a6445f82ae13b44ab4157829e0bf41c6838f02ae121c4af887908be18143548f3312820f448c183a712651aa6243815708ce3f0c5d546058c0a055c2374605890e0e2c1c685d91265117e8f4896708be24ca243c48702ae053c302874b1fa21834317460587160e342adc46f0bb1121e0ab814f083221bc5b8880f0fc20bf44988b4110de3f0c8628929126a021c8a4441988ae21ba0abc38d071e055c21c855a8747110c22d894282af0e8c49983a3029e0bf40ab83130d020e3c44b895f15fe17344b3879512820e9c1e88b5482af0e8c0a782fd108a195c4af89330d021d0418986a51086200c3f4815712ce181442991db1f8625020abc38f0f2a250483583a702ae0f4420c43a3829e121c290873f16c6204c41f81850d02053c18983a30d52314c32b85d1108a226443f888d8e9630b4317484587160e44070854909a9148639f8b6310361f045b9448785fa24c424382811119121e1c5839101c2152426a86570747061418983a288970e341c7916485fb150c7ef42818a4219620a7c14f12e20c4c3a084ed12ba1a041c5838d12d624e40c2828107562d8c1d18c5306b2204c16b82bf0ba222743d393751182038448c831915be3ce2140d1f308b625ba0a7c14f09da0bf439c844b090e256c49b81850bc20a02243c4ed0d021a0c4978487262e1afe40d87c10a3f0d6c1898bdc890f0e341c7843908ba110c43a8a291215112e0a784ed05fa1ce424388451086205c98b84390d7e147c2258e4b08ba47ec49a451f8a3e4bba35fc439071a0e3c2adca2910b5121e0a784ed05fa1ce44ad89370a5a121c30380890d7d121e0a78281928a0a04141887c850309641c6838f14522f5c8c5896d0502121c45e452d871a0e3c21c845d0886) (ReplayFast.packedGroup 6 0x228c455838d17ae22b4303808109de22cc47088b6854b181c4704263a48e16941e19040849f0e3c7e187951f8107a66f983bb1bf9054e1de83c921ed0546108824e829f020418e801d07160e3c7164113803a0e341c783ab1abe10e41d1851922ad02de00e838b071a0e4487990e7077a37e2042c46f1f41007600e80b7022602147e190b106fe0df4182808106f60e3c1c88293115a13bc2788447010e433445988b711621c247e3856d114e203c34687e1083a1c3c38684df09b6054c239875d1c7d0076040801d016e044c0428fc306fe0df4430887109de07dc0fa887510f20e9c85383cc822702147e1801d06fe0df405b80810226479c0a78297128613bc67d82dc829f3f0c05b91e7010221c443c887b09de33ec834887504c621aa089c0851f8600740a88080810b007404080b723c2021443384ef11fa2eac08993f1101e1f840f488f9010e0e9c20e8601029d07a617e8080810b00748f0837f06fa020405b828309de21d443c85e105fa21c200ec37f06fa02dc04080851f3e007427781e9116622b445b85e1114507a6042801d25e602045e0827d21a500760428f9f10b60c140428081054a13c42c8801f0afe0074990842d0e4a1c5c0aa85950d764b2415790b50cf5007618280851f3e0204277818b054a13c4047837906fe0df41bd80b7041607a400e88b3115a22dc45888a90ada1294409880f116a1ffc3d6855f266e229c96480ef053605dc0868328803b00742c68225010a0dec1c5838f03ee0b841269123226e0fc48a542e1860a02042c8801f03b2165415792c883d30e3c1c888250422237497a88a111aa236423981e8854b062c0478379010200742c6858704520a943a692ed263a183c0d985950f16089434682e100c21aea042c3050afe0044042921704110b7648a8967270e2562131d38f266d021699f808109e2062c1c884ef060a0dec05b8591003e005c008838d071e021447e88fb060e23cc1bb92c901de415415780e5109620941b2857711fe40ec47c4085810213c40c584ef06fe0df4182837b016e007c00b8011050a0c1c042896712b224542f08377259203bc82a894301ca212c2bb4085810213c40c58591003e15fc008874d0412081c0ce81b323ee1a3496490550d760a6c15780d301ca2f6c32b867b195e0f5416e8bc7010a18043d0820b0f36098a05bc081016e233c1478277126a44a447b40b7861e433c05b8935050a3fcc47b40b7861e433c494830501020dec278892d03160e442778591003e15fc008838f0e9a472434692c920aa1aec1578ccb0646246c05b83d122650c3e040886f052e2d0449a8fc302a10bf6306940685031d3435d4157879241ea0a8c60f029f119c2dc411388ba106205bc92f08e6246a040c08107160e3c7704081822602040a780b70b2215fc1c5838f0cf2054432f916682a30204089857f0b2202dc33c838f0722054476d840b234105461c5838f093e1372089c081016e044c28c8fb71fbe0a02089c113071e0e4417e882512420c3c1c8838f104a2f2485d86cd0afe164405b815101020434089888b02ae117a187c39105fa02dc1c6848685fb0bf405b830f0a96279a187c1511f7e059c1c68fc3016e164400f801d0b1a0e441dc830f0d9e0e5411183450a5a0ab21cac6cf06ce4b3a187c151071a2f5c7e1811310da0a0c47a42fd82a2044c05b85910afe0e5417e891d127e0c3c2a6854b0cf21d2c36792ae861f053c39f8081016e16442bf838b061e19cc4a3865b0d82143c8bd430f822624740a88081029e02dc2c8801f0afe0e2c00883910d9e1d2c33c86fd0cbe0da407291c685fb053c04083d1061e0bf21cac95f07a225020a8c0810226053c05b838d071e0e440a88923104a25842ac852320b2259c1f58f9b186e2454341843d08721594407839509fa207c300918a872b02040a88391071e044c4918825016e0fac7cd89610a460e541c68c37081e164400f838b22c230742a5443d87160e341c78391230a250c21e83d1072a45721f5c15112ce41640408391071e044c491882512c2148c0a7865f07d610e42b288130fee12ac1cac39512690fae1c8838f071615c48af916907d645d22b8c14f0102197c05b85910afe19e41c7839123460f9c8db440f82a2259c0a88391071e044c491882512c2226404085230cb2053a140c2810a76103c44e452d986e13ca1dcc0b70b2215fc33c415182a20e4433f80b7071a3baa0abc14f068e3a420a8c11302a2055c22a814f05fa02020abc5910afe16342c3892102ae0a3c43241578d9e164400f8367052e0a548ed8879216622da0a8c14f0e7a020405b85910afe0e3c1c8867302a220944b2854b077225ac22a8565102620fc0ab86250c9e1a8a0abc38b0722055a1dcc65b159905462c8857f016e19cc0a7873d0102044c1c5838f1242249c29a865b0bee46bc8c091d10a1e152c35e83b88103044c05b891f0a5a254c040894f0ae20d9c0a845718d9e164400f8297051e0a54142887311aa22c485988fa82a30a3c46a4081816e044c48f852d12a61b3c2c8857f01020d9c22f4081829e1d0405b8391071e044c48f8825129623540a88891022214ac1ae8081237625320a8c0b711aa14b44a98113123e05440a7801d0b1a04641b48bc71ff215c4111829b0a32183c4a692ef10261e9c144828d116221cc3ce81b3037a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24ac63a40b182ea058c2b18c290162479a059c17502c6158c05991e717ed1c362e685cf141d1c2627883208e0b0614340858e8dfb14c428d8b148dcf1b9c61e46e98ac6274c2338c868dcf041c63b46e5858631da371ccf3058a35d2370cd6305b23222138c27118d230f41618c4684e309c467b82c1192d1a3e023804900890e7e2b1855f073e0f7434746c9955a197455546c78b3a168464b46a99a5e24ac670439f873e1a3e3478c3507ee354a347c40d07ea309a1cfc57b0abe158c1ef839f0d1e34e42068c1e8d1f101c2048c348d0f0e741cd8009247519fe0f881ef1c49064e3af82d9032517de189865d0bee0b92339c53520dd199e141829314cd196e22e83aa8caf066c0cb831925b1193e1da85d88c8b0b647904635860e2292130c261071618d413e885e8c6b06540cb8202826305ec2a0813080a7014c3c946338a6a20ba310c5770289181603a85f10445180e0c392c70285179e7f282c51f69175604c8020887f1154829422f83063552106d265051a023c4c340a78092029c691843e817308bc05c820c890302ec24045a5973e171c3b145978e4a1c5c35d459586d6052a2c9c6490b5e3194155800d037a06ba2c8c5bf210d163e18987da80230044690458d80223c8a2c3c0112769160600885d48aff004433341b9802206e22bbc01126f515c600886868ab30044861455780224d0a296c01120f1149e008938089f7004427d450f802231ea280c01127f513f60088c6c89eb00449a640dd8022037226fc0112531136e00892da895700448f844878022215a239c0110d910536008814c81e70044079445f8022483a010c01100411126008859685d31ef43dc87a70f5a0ba2223c637189e3e5c322444396fa3a0a21ec26704a6205220ec23b047a3b2a20cc3f90816410a208c72f1b85103e33085310dc505a60b490d6871f0d9c9b04325868e0c92175c43905d50dfe3668b2c8697025c4ce432d910608b2193c4c7193d0bee008825907164bda172c73b0f75097e5d38d96845b17ac3b6422b83361dba0ffc53d1ba505662e08a1880370dfc115838f0716006c319841c803706540cc8251071e05642c7801b07c23fec0ff838b032e066446888db07a241b412d9038845708b45e6822b11c908b60ff832c84570a141c541ff8692066c0cc838f25be2f341ab88ca82b32f340ac81ff045a08ac20c41ff8716056412f819b03320e3c96f8195032e232c46f8557178a0d2c3a3840f064e07fc18c831f118e1c44475426185060e2a0acc15907162f345e2415986fe06540cc815904a2237a0acc195033209441bf84110aae066c0cc838f25be0e2c0ca819711020d2c0c28747021e409c830826105ca05643df8381060a07fa172c19b032e039c17288c706320bea20ecbcd087910461bf819b03320e3c96f8bcd11950e3e1bf838e87730d241838500871f066c0cc8bcd11de0ee41c78361067a046444043b98772110c18f85930b0219d420e84108887142c1dc443d8506218a20cc38b032a065c0cc841888230e2c0cb819908211076207838b032a065c0cc82c308333eac12d8f98882340fc12d9072881f0e2c0cd81970332418412d902887730e2c13e83b887d7046c2a29326879b1fa49b543b9979a227a1d3c7390ad90e8e78a82b71f890e56087877087233ef47e782b71e190e3e1a788ca86970d2c440834d11950d2e1a5835d11110e366e88e191af10e2e0cc838b281206544d0881487172684461837f832a0664718432d832a06641968e71045e3eaa196c22b11890ba619682e886fb1ba438286e686531864099432389c212fa187c6ad0d661cc2170c2310ec90b7601a80bb0fe20e5a147c4f10a95093e0af81670289044e8e28eef07f2467a05bc5270a7e14cc5e14081998e29a200fc5170a221b342a9401d9a020a5c14a898a802f005c70183c32245005e1de83bb1c190046008828f016d004608982e1061e093c0088591003e0e441c78825055e13d428c80b7003a0204497891b1266005c83288130f4e177c9648908802324cc12780b7003a004400b88cc80230c3c08980b7125e24c449684730022005e8ef84188023007404080170afe161c008839121fe0c7c18e81af115607446e6424f85ba093a187c4ef01010b76089808109e20e441c78fdf1e520e348ab8825016e164400f857f0022039433d82dd061e112449d888f0bce251a187c5910afe19ec008801f01ca25344b585e7112d0b762c8857f0cf600741b889b5075645044a6866112d5093e187838d02260e3c514838f205624ca089c113016e18748ed8fc308c9044e05b861d022611b47e191e0829f0f0c8704113887202dc30e801d07560a141ad83590692044c0a784651f86221420888f4829f241c44e8927011e3102089c0b70c3a05548c540b7816e0204127874d029e0c7c103930323ed02de16e824f003a02041c7839109de13c418f8967129e02dc6a38f9b12de20940898ffb0ca50b76127814f0102005c2c382dd03a60c7c10342dd926a44a4040424f829e0b74191824f10f63e7c7fe424f8652093c437846705c10ca604080170b0e07441c68bd725da09f447b88f311f224040c28747088615b440987ff09de4cdc47e432385260b72170c38b071a176216ec017029e161c0e888b9114e0b7443088ab010213bc45988b71f8e093c45642dda5da) (ReplayFast.packedGroup 6 0xde02283830b36010c0308003049a02940f28067180600dc5e88be10c76393a033c1e105090176618805d0b3a1d640018bdb09a6019c5ff8d59004e0f0c0fc80a680cf1d6439587190c5a02c401280b280bb02940db40378ac2157c5f2869d17f1000e0b88107014a01841a3839f00ca1b840b58037192e30f4251805d0d3630c43638067190e000c63e806b8982028a001c0430ac6067c1dd87c70eaa000c2e94067808602ec251863d077e01ac63e819f0f8a1f2c3e387eb106a1d54240847f0cc6174c26c806680d70e7c0328563098230445c084151909019e39b86c1073e155430f86232511017605286e1006e30f464b84a302d60e94033839f00ca1c9c77584c10e1e31f45ec85a700920ef41cb87cf0ece017404f86e8806f17240b583a500ce02941cf80650e4e31a40198037098230c43638eeb0d3604ac0f98854806f029463480330dc202ec0c6816b074a0e2403380b5259a16ac09582b300920e5c3e2874f03d600dc0358077187105ae03380a50ac2158c0c8816b076e0f5c61884d30256076c02186c705b200cc3e880b5259a0a120c8c0a50dc20e241cf80650ac2158c64b863d1902172c61e84a318622f6436381910f8a20dc63e8831098215e42b941918086063c40e85e3192505ae0528c5505b2352a095c0a518060b645ea40b5814a34f416c8c50814b09c4030c061073e019426180611a0605c2030c061014a325c68f82d3016a31a2052c0a500c231e416c8476816b041c0b840a580c20b5416b85dc80cf0e7c0328471097612f4370406183ca0e7c03283a900c212ec4958cf680c30ea40f2839f00ca019c67b8ceb17ca30c403080a51ace3382052c1e700862f6c0f28c47004e0b72033c72102d602941a183a902560b6c171802d18622f6c05a8d6319ae300c69e92cd071202ec0c880670d1e4c0441b412b8e4205ac0528343075204aa16dc255229d04ae61c80b582e20e7c03286490b5e133a052c0a507522f6c0b1816b028630c41718043016a018416d81d502562f4461580271a6a307c16ec59f09420a161e485f3106d04ae0ba8163015631cc0958bf5073e01941f98d6717dd04ae03081b302ea1cac13982e302561cac38c80a112ee0a14317897c85b706cc39581750e32058c31780ab04e6020205ac20b070a30e4601812b005a01a46b180bb071205c45ed868f016a07f465e818f047e350a05acd63250a34f4966859f07920b72052cbdb1a3631341c480bb0a9e306c6398d1900d22f6c62683a91a3e2fac01381e5016a067416d87a10f4a1cac0ba87190ac2058c618806100861a3c0f3818f014a1d6c12c878f278e4dd431780ab1669153e1d48d1f0b5e19240b8839f00ca1c840b58343099f3194155800d035e0c6c5a843a985c60b5c60d855f0ac22f6c1d4869d05c60b5c68d80bb0c760e24618859d008600b42678cc50322019c2a7877b0eb61a3c5f5454f8bca3472267c55f0ac205c45ed83a90d3a0b8c01682d71a3602ec31d8389186216740218c731a3201a42678d1518460f5c68e8beb031e011c66044cf85c60b5c63983f31a310ea60f28cdd05ae311a0b8c0b502e234441d48cf905aa0b5c37143dd80ce06440238796875302d41d48c771832343405a839f00ca102c57e8cfc87530f7405a81711a22157c1cf806505b20ea462543dd816a0f7467e86e51a190f7605a8d0d0dae0f740b88d1118621674021855f0ac2079466d869d1a1218ec1c484cf05b231dc8a78229049a330c31286df0bca507a267c39f00ca4c4c62543dd82e202d4688855f0ac2079466d869d1a120e7c03283dd18ee16cc16c80051896030c0a084ce87bb34342bd85b119fa157c2b183dd0a9d1b962058c188a9f0fc46824171816a079466d86490e4e05c403081b306020aac138872102d60d0c6398d051a1a0fe460c41e583ca0af415d854e8dc70b8c63b454f85c617720f2c0b50a9e0b140f28cf91a3e0e7c03284c31a0507962a781e5016a0b146888271873e019437b8cfe83cb153c069829b073e0194138854f073e019460a8c31058a0a6c60186e503aa07f465e8c390142079469e914f049a335c371825b0c4a02e20f2c0a103ca0fcc1c246e5858a0a6c9428c390dc6102c69e454f88ee153c2694271982a09c22a7c39f00ca153c05a8bdb020e1b9468845dd816a1b9a23bcc4d016a041c67c42b3980634f41de8d4a81b300240e740b5816a30c417182d101b2018402281b7987235d40128c0281b302d461882e305a203641648d1f036e0c1438c817103662f6c395817504e64b843178c48836f093461c8cd7036e35d206cc0b505c60adc16481b3060a0e7c032855f098603646a78cdc81b316bc393817106021924156800d040e06ba05ac39f00ca157c05a871101b2325c1658c79028211da06cc0b50e220b3c1638d1f073e01940a085dc816b0184159830501b20e7c03287110dee130c26982cd056e302c63a86490cf616b405a8c928e231c4464b82d118791c4616682cf18d10ace182872702e206cc180871905661aec1cf8065098a4b72267c4cf01c90ace182839f00ca480c2a7876918ea0acc63c470f8e1e00d40158bd48e1f31440138bee81b303643878c4b058e3132387c2cd05a633e206ccc7701b230f2370c55f0ac209c434e86e118c118f631d863d0e1e32222f1c5e30bca32146398c708e1f)) (q (ReplayFast.packedGroup 6 0x23e114808f091e192c6558259071608342168207038206fc2ad864d24521c7c054859709be184c3248b6e8c9b4cec0498259071613d22adc229229e156a272c64d04861392118c1570462187a325c229011e453c2478379041a0db41b986cf085a4e8c10381c10c264c849148167068a156c3a4816301864cea2adc2291a260c4c2ad87b68c2709641c5828b0c26179e0088596885b08a4047914f091e07f4216826d0126179a015c64b0056090c35491d280573b3477d802b1b21139634e84e51b5600ac7b046a9a0be46040158e488c9b1a747318d770056395a2d3cf8d1ec20f246d5455b8bba090c73544e59cc6090c7c6448f811e0834114914f267e123c272836925520212272d33f0452023c8a7820d06de086c2f3848f267e08a4047914f038209940f287b71ee2156a247d33f0452023c8a7820d06da086c2f3808f267e1b1c114820d06da0874197837304b20e2c1bc81c104ce123c01c81a509ca112468983130d521932247c265037e023c99f86c7041a08a41b68337066a086c1978373229e09641c592170b4e117c010857d0b5e08a408280d1010a19341898d1309de13c43a4848f0df11b1e106822906da086c8a781fd0bcf4ec42f3464d9fc61934162909704863a62354c6f303191a7672682431e351a5665583728193032495b46918dea01da347cac31eed198e72b8e6507e2396a326ce5304863d12325d05f04863a3a2f1c2850765174e2e98f5f1b520ef47b545d38ba60f241dd8da08ba7367c1e18f588b631a5434884488b4f09641c5837904360cd422f80668b3b17b403b408fa456317404782290f6e0f2c2378e9289b30b0484b4445a58a171c2cc441d98ba48ac1e4841d1ce63f32047c08f041208a418f828a86bb1abc35a8076811f08349908209011e0de41148cab047e0db2148c2590716099410d84d8848311f40dd83c90c7d08fe19a80bc84731ac435c8076841b083414882290472499493d864a841b08e4114829124f608fc1ae8445245e09041064445845208e4148823f24f6174c2f18e1286bb08fc11c8229052249ec1ae84450ba6178c2a78d570c6e16721aec23f047208a4148927b1c263b5c00b8c590b4d08fe2d893030e9608fc148854f19560d722d8c2911c2608fe11c8229052249ec11f4291845216c422286050472453c148859c8c9708fc120c5e30ba508fe120823f1d96363c1e48ef88c874ec423345b18c9616c432193030e9a4e94222820704ca4cd414689ca8c97190c318823903fa4ec497684668c870a441148239229e174c2f1933f0f6d18f66de830e8aab3aec2aa8eb285230a441bd85b0852308fc12082290472453c0fe8ecb1df20a441e48d8e8c5b501c624409d80da0272311c71b0e5a18ba30fcadd0be736dc70f83bb1c51055e6eb85f302ae37622f9c3bb077a376a2f3c4690bcb34947d045e38bc6090c75d83c91d65178e8a583c92249158607f810500cd005e00b8561223117767458eac8baf36f46a245d39c1e090c6c045cb8c6e3e82148c241047e09ee6c78ef91d1a3b2c015c29104f600aa2e4c597280d16ce3a5862f01520a2c26d86650b2d16c62d88241047e3aba255c4ab1d7516c6751824321b916ae00f854c8b4f08e4114927b0b3b322c12186da8b231d2437d454f8512153a2b9c71d0e261aea1afd05106be36e41e58fec86bf0f141e38dc286bb0d7c1ae8a328ae311dc786456389da12fa148c02b05221e32106c2890419158689583c91c09157e0c387ee8ab3437c16c8f348aab0f246c0454f851a261a1eec3dd228113962b880a689b3117c0f244d3831a112213cc4e5076100ae02385bb03f200ac2cf8278899f0c6465b42798f12175c13c8d22897b0bbc65b423999a608e45f444bb85a23f92255c6a11d7d12862bb80668903030c010447f82320512186c9c5061a277a23bc2cd05a24042239c27d13791136129833504ad112e52a8a471496293452882a51489105614189d687bf0a0c53243dd85b23d3a0b1c16305590f5e5868aef15f62b1c58d82a515b10f560b58372876f0edc16682b51e550ede79e82c121250ea62319232873f0ddc0778066872f2a4c19f438586364e8a187c18b011e019a171cbfb0bce3c12090c21b02424d5c91442dd83d607b4723405180a2013403342db80e2019a159c3e107be17b4289405384ce2852001c00300a50a16001859084e3000c187425d80062e2a0f2c0031d3d02fe00180be817b000c05e41db800611320dbc0031b61067e00185588323000c325418d8006190a0bbc0031fcd05d6001884082e3000c3b0416b80060f520b1c0030c9904ee001813a8257000c9ea40c98006032205ac0030d9502ce00184aa8163000c95f40a7800611ca052c00324a101de001873080cf000c0bb406594fe297c5438a7708962a12030c00300a60eca02ec4c9181901163c0875504b9010e0888d50806f161433c4003806e000c24c8c0d00062f6c05281e50ac2157c0218cf70d3a4b32021c00317b6134c0f284a309521aa201bc05d006e30c402281750e5606cc13987190c5e05d40b180ab189100de395817500c2000c126922900ba0e7c032871902c602ac317803709822dd201bcc31008a010c0018bdb014a1c3c01b8d7517fe34e42ce8066806f000c5ed870f008a018412684d303ca00dc5f786a9183e33241c480bb07b9) (ReplayFast.packedGroup 6 0x14bc503441d954214ac50544178a82282a1f3c5390bb50f561ba806687a7006c00886fa872f13bc50942f58a3628fa14fcf93053e0f2c1e390ea853f37c41e28dfc8517131c33b427b8b36412206cc1ab035215e406c4279879636ea13bc3bf0782370a13ac3e11f4109161228eae848f091c1248ea2847b08f436d42438b5a48620d6c00304f2019a003cc33000e06b211ec3f923fd08c68928e0f0792452a116c579196908a686e8ea30816436a112c1e3151a19cc543422397062ccc5bb87e31721088699a808d0116065410393390b8e00e406e84f5242a3baa10fc57108ee0b3c7c0420d8b624cca0f2c07111c5076e9e1922e8323026c882817388de4eba0b8c4ed0d3206340c840c580e20892047c3e71db9018e36a8fac8047018c0118631011e1d2c054d13b0c5d023e031802304c2023c1148171018a1d342c6862f015218348a792170012105c1d9869c818b05c403186230c62008c047820d04520a2c3178713225e105c0b9820706e60dbc8a78119018a0e5c11887fd18b2171c2138067027e0332062c229229e023c106832f018a1a720b9c22902e2453c031808f0046105c31886230d3a0834114837306de04642338427017905c603186310046023c0ed874d0c5e18240b9827503ca16640b88fa283cb008c047827500c618c411487b1047a004c7d1417380c61d3431786090e3e008c130858d0c62023c114820302e6185c0098417044616620edc0630c46008c047820d045244bc101820903b60dcc1b78119063219320edc08f004608a4031828b225e080c10484170c5e1c4c1068599097a2dba0b9c20304121a4c0e941718452004c1118e30818b32dc91b84be8057042408381448047018c04782290442062461f8caf053e453c01181ab0af2013c0b940238452083414f8063004636f41108189187e453c65780c513fe4aea011c229041a0a7c1828dbd0442018c0c48c3f229e32bc011869d018a484428c802a8047008c114829f1b7a018c311822113fe05c43188189187e08342e381e51f460ecc908862f0af216142e186910e26485c1b7800d068a0f4c156402b80c618c421c808f041a0d1c13b906f1665008e0ea8229053e453c6de80630c4608844ff8171195e062461f809f0c3a023c1068605043e4a8c11681db065e160c2bd862f280e013c90b93690e2a34a434e80231d2a139401582c504f6090c2fd854f1d390a7e1108caf00c6062461f808f045238c49518583009e0a7c11e9264853f08a4101820906321112144cb77091e2d92110c063011e083411482210c620a7c054860903562054111800b002648647d18173851249920b0c16102e602aa110c063041a08a414f828b06e60db41108195063e16ca110c0630452083414f8609011e38c46508220853f18bc3a583728443018c047820d0452080c104822105ea0c6c1b9823b851605aa110c1d3073217141ea421f843e0884005857b242d07969b48135053d05be00183b4812301440e540638122315c031808f15923ea2048c06306ee023c7b280af1f5e3ea410680910d3a1b1c0b78207097e185c62c86970d2203320b7cf651b7a27fc0578fa9041a08a40fe831b051605bc354836c82df0ddc0b7868905e61a44066841f08c905be365832f27ea03ec1da4091811e10747d7406380c6315c0478f651b7a3ebc7d48229040632dc2cc81e52669018e0478f651b7a02bc7d78fa9041a08a411d86c70d3a32dc103816f0d520db41ba868900c6024405e406380c6485c004800d19b20eca031c5790afa018c1d9416f845208347b2860503b60db41ba86cf0d96033437a816f0bc51b2e00480132722485a363c08f1f5e3d94057820d04521a741b986a9995e109c232469d8c3e090c10d423b811e080c65b876b0476086a34ac0b102ed03160ca808b0072050428080c505670acc066422b807208aa349c1b300820bd418d828b00ed076e4ff8caf03120da40b981da8d231bbc348464d817a0796647815f03c9153e74d90491af909ee13d90ad07e64302222cc8f1b7a32bc0c481e5a546160c0bb408f83ca023c349931d0a9e079492b81e5258a023c11485c7088a49ec11846438b6201da2fecfd91f660b14781429f8af20182144c29f0437086c6c283c91971079634993030e961c541068229051203bc1b9836f065e19340f2428d8aa61544258882485131a4c981874b0e9a183c047825907160834114869d04521a4c981874b011e1a54321927b0512482c2a785fd0c3d0a26144828c8c87023c34986950c621aa490586428d5308f42a7469d84e6057c0b6809706e60c840cf92ba847b317411e922a8d2b1a4c981874b041a08a434a4693811e08a440046558272033226ccfd709b23d1211ec29f07863b5411e8e74853f08a411d82430c3e49ec62e829f2455193613283028c9702c40e8428d851a265a309c17f02f6264210dcec11d920f0c6c1408f811e086c2adc631263a4b14233441b8916152a186c41b0d26112211fc30d0756276a10dc08f26a208fc047825907160834114912926061c54389837306de061c197821d04360cd462d84f50ab6081c6f781c1052206940a28449250212c432a455b841a08a41b9808f195618c40fe86428907060c117870b0905123e1848b96847f023c9a88229041a080c132820906f208fc1b7419183221352216d3d91abd))) (q (q (ReplayFast.packedGroup 6 0x1c1d4801b0a36188c809862f26060d9c1b583210e1229bc35b84ef0316041c08086f9087615340eb8123250a04cc6de822d18d6007a068ca71155a2aac1848a788123001c0c58107266a30fc9c28dbd011602442eb825704aa315c31b80cd07ae0a349b14091a66a02340458dbd000e062c61f801b0c3a027c04881d5063e03441b8827b03fa093462b9013068a493417283b10c7a086c0ab861f081602e412d82631b9518f65cc8b65172e28b4341817d0b1d0b966b882b284f702440688371000e36f40b0818b270a30fc00d861d013e094c197810723ae0c7c0ea83050406171c0bb85790b0a19d489e81bb0c7e190413d82e481a3024418f8007134202bc99a808d1b7a062c9c28c3f00360d940158289095e18f40fe824d18ae404c06884f30762151410d81570c3e17e4245c25b083103460d085010202041c07a848b01a118f60039335011636f40b0818b270a094c113858302ee080a048d335011636f40b0818b270a30fc00d80910642041c3a686b709de13c4809862f087604cc0eb8c57019a08b42a9854b249a13da303c25b017103d615480f5055510ee21d8a8685cb2e645cb865d05c91576129928b226912be5ad8b2316b20c24594428985122e62172cb9905ca28b200dc01b095e1d2c0c5831f270a03e43174399942a004c1cc44af895e006c003825704aa06840d18dbd1aae404c90c86370aba176e1eb80cc8abb12bc08385d6891713b412681a1068a14041b8848b0a9600aa00dc01b095e146e3a5862f20260c84304860b07a512be1a380af08720c141d5422d89ba08b40ef84af0832198c1628e84895f3c6c162902c845b08b4047c08f1b0e0fc46c7422d9b3e0b146f1408f88160fcc717401b8642023c00d8347032a065c18281d7117e08b4318408f8c6210e42578c570e9a18bc30484f1266a32340478553019913961b88a1504a9023e6de84f1020e0c14047802b068e146483744af8c6210e43a6818b060a16343179303039a075c08384f1095e11140038257068e41ba257c0071aba0e921ebd1210aa10e9600389ff0f56094a069c5350a6e289413e8a10816307ac80d408f98be052a044c51b252a023a003c0230112139400380d301620c4c58c850b0bb5034e0c58007187e1394044802301621574069850b062606143a383d70d2e16940aa816a81a702c405784390112062c003905501a6157461f84e50046176c1898b2115f22b140c2874726a614d469b83d710260e9461b84ed0fee11c45818661095d17ce1898aec8bb7001c044868d259213c4140830d8c920c32058c4e500463a5c04480070e9a081c10494070b924c0c59e81b125c1001e003802314aa001c01184e50e8e176c7538023000e06140c5874d1782292c0588463149a13bc52885e1267e2912058d2450161176e003802309ca0c1c52344e58316139461f808904121b6c36287150441139604480070046227c31885b309c915760de92ec8a17142c3a5862327fe16342e480b50021121626d807687af2bb45628b1915f21784585430da26a08220dac64901ed02260118305036a06cc318843908c6022418f8319061a1d2c9818023060a06d40d986310872118c044831f06320c343a5818b0082404c6de8694861b0c341eb8cab0d120eaa186cb1915a62c6c3a0868306b62322152c30d00ed022601180070c62118c2429351054a0222242c631060a13921ecc74d0b1902c60d98041261e319c05841b5836a08ee3a586c481130c145228321149a292c52a80890c0e08ea185cae509da2b9a11dca59209a234c1a48a5114921a5c11d42a5863a0c7c52a8a47148a292c52682a509de29420dac305061602bc272831900464bb421c846309ca0f5c58d8b1915a62b0457a86070aba197439a868315d2080c8a781b51622163c5838843107a05f43f4881f14364dac62286bd079e2c3c242867709b90f5e97d8ad916420f5c34183d909da2c12272c0070046296c52a835b04590d0e32e8bd30a3d0c2e182800700461d3418f8a5b06b6008c0038a5514b608b49198ae30ce508b621c867283531e2c0c58051061e073a06cc74b0dfd001e0c581d5000e0364256822d1966415206cc007036601040ea81a9045a03bc31e80d8845b075499f81cd045a072a0d4d33f000e1b8417781d500463e7491381a9020e0c9c3b585d303da07ac77f41a9820e1b1a003c6db031630fc01192ed03ae18c40d493ff10b20c2c91381d524f638b441485dd000e13942f941a98046055437081d503ae0c14318843924f64bb436d818b187e008c07781a903564e4c9ca800b001a15ec2be8dbd07c218bc80993ff09ba03343a588210a320d0c1a385db0c9a357c86a46e183aa1b6c19046df8c1e29ba36dc74d0d8b008c36246cb86660aaa363c27d21c62ae2282c5050a951aa61b083aa8d3b1b3c96746938e3e1bfa1dfc3bf1c551a261ad83591441195689f8eb708164472326caf9209a2c622fdc4a90946447a272c40b09c90c2e18b830b15ad178e02080b08bb70eac5744599850a05ba2b8c57f193d153e93386548a571494587451ba2d64a5476344e5a062079c6f844bd878636fa247ca8d150e14e450244178a3a14dc504433f8a6a105a08ec343023a058c19f44779bf644340f98fd287f70ab45b743e988060fa41fd8ec2887729c45338a9d152210ec0da44458a6e) (ReplayFast.packedGroup 6 0x3abc2038eaa8baf052c0d887008aeb4f4c2ba90328b8713142a945a58cd219c4224459da1da43a42068ea48b1b380416c8d9a8b0f0a0c53545818c1e0a622aec00907691566188831315150c062e383008773291c1dc8a488aa3001c23343db87b61542180c763075e1f4c2e183008a4f261c22b8a86867301dc1428698848f43bc79b82c5211d09161238527048a3f5a158c2250561049e19c8126848f149c12387848aaf16b464c454d8ab23f2229fc225055d149e7518fc904924372231c4fb085d0bd605b853105e910061ff912487bb0d6c1ac8a3285d70b545d1416587ba3f7204fc84d05d610048bc84051d8d0226044809f02ca118a0ffc1ff146d0c968b882c321510b8e19282e287df0d2c7f043ed9aca0fb20b2c40907dd05760b2815c8a3704fc09c80668a2f113c76c45158af24c1a112c0c70449142e64e922f225d14067a18fd50582425227ec6630d1e0fe42058f5a89ef37ac12944e59e16401c1628fba89ab27c42c58c2e891f28ac32483d58196031c1ea82aa890f121c1f143ed9fd60fb473c448b8e921aea243c5e90b3911d635b927e88c73b141fb915c889b08441b840a78cd6029a21dc5ef0bd60d721d4c3a90c0910b61bb864288333ba49d7440f8a8e052a1f4c07504a90ea69d78636874b1c3452185d1141909ce26f827286c74efc28743618b6208821a5c34b05a60aec797434ba13e0b047a9415d82ba050a187c53f25ad0c0e39c840e833f061c0cf408988720222170c357142d0a8e1ab8688853350242c342638af61602116c15709f9088e0ab84868353008c14c408d807202320d3c6510d9504860bf92688127024c090415981da0d2a0abc6ab04c1055628184b90af60f8c00c857d092903ce0d985e281a70d8c2ff40cf83ce1e22061c19b0a4d02ce01181548123024452740ad85a60b547a340918526268a00dccdf0035013e10f91068037262c1418a62800f006c02792c9000d022e17f90b901e5001e6de801b06ee27fc18780af08c6013c0ac800727fe404c99983030352171c2bc85830b0a02cc33a9335011636f446b8347191a0c140578439020e02440158365044e094c62b80af08721374056821b0c3e102c1fc8e1522c600948a840ad8a322e240568545044502461a382e107ae1454182913d085a02445c183d1172102d62268370813f02248cd8ee707e645aa044c3e90111013e027874d033616340ac801b06ee36f40d48bc081232e6439d80c280cb094c1868226809f006c0cd86310c3a001c0ac846327fe404c05a806505420a8c9718c570872062c6de93350a02069c01c8a8f012206e46ae816b060a0bbc399885101a608b42ed85f9191a18dc2ba8583068e013c04f821b0c3e055c53386c90816033a069d33501220c140c58d5d18ae36f421c85db0bf218dc2ba8347079e32342c1804f013e030c10d861f081609f45ad8b590cba17448bf40cf84b6412a061cb83166628b49b586d905bd027e069906e811b11d46ad406598ae10e40c580ef013e36f499a9385011a022c92780c325c20c1417780cf035e00341578c650b0a162c02783e1044e3bac28b825509aa0d1c28c806518ae098c10d861f081610641fc81e122c5033e62b85790af616bc02783e1044e3bac28b825509aa0d1c28c80cf00cb019410d861f02ae122c05c40cf98ae033c131d06f0445033e30f821b081610641fc81e12435030e01c8848816b001c186901327fe18c4231801b01de05641bb800704a6098c31b85830af6162c10a80b51b7a4cd40d4804f1042075c00680c3019e34a490c851700ca1dac2e982d909b9098e0c58253266a4e14131430d84a60cbc12b42e58e6a4672110d0b90aad05660ac801b0632062c077810b0cae02ac046808b01ba0884964830d0b91088600d8657031602ac045831901de042c04680dd000e13cc91b80c3167e14020acc18b187e006c18c80070a160c640c580ef0216195c055808d0116037427992370b4a030c1b38b7f0a01007e18388f080374ffc00f8d5702b2006c110820885c30934641422b8d06163a0acc74d2606006c00f9407040e36f40c58158803f08ac53a822b003e1d2c00d93030c5e18243058a6f0bce06540ec8634851b0d9c113422b803e1d2c3178609003627fc99a92e1191a489471642258196019a091c48f20de2a1a048c9ff24e64b8200fc007003e006c6de90130122095c1158340814b192489a4091815e10e46de8007003e4b8c00d861d013e0d1c0488c57049a303c0528a751fb608942ee812310520f248339031031243b2115c9ff266a08ac97040a593424ffc3a6858d0d7602942bf855c8123007c003836527fe02bc231801b04a618dc1468a7501210a363a686bb051a0c9c066427b940a0d84546422d940a414c543401f803e006c0038a75015e118c13d9285045a095431b8e2c845b09ec05784390036007c53a834706e232ac6078fdb045909ee0578439003e006c0038257095a0d1c11642638116089a116ca7507560342056cd5f0756146421c80ac8313011c2dd82e0824737c42058dfe812327fc6ab801b000e094c31b8e2d244a4b8200fc01b0e9a18bc305860927fe1aec98190130752001c4d0857f003e16bc0d79311226a002c3238dbd09ca0f8427b854b2421007e003825706e206241d2401b8122006c3a5862f063e30b200dc0910e96)) (q (ReplayFast.packedGroup 6 0x13a637886eb02d111de0c990d9204a0b047c843b7876e0ab20f7c1ef08ed00de2bc8036854b0a9427440cb8c92032a36ec2a70d8d186e10384bf002d145e72281df20b50ede30d816287230edc1c843ef829e1dac16781e286970d2c66683ee84f709ec1fc9162847b08f4645440988123b2477c84071de5102628b917d0812473228bc40d081645da0c5c6dd0c3d01c61bb839f044a01c2093d10d1bf60f0c87a40b18dc602c2038c071024d02ae05580ae825f145c7884065861a279403240ab8316001c09780aa8ecf1c8c37d4765a03a3e2416090d08ec7449c84d82c51e9110066748400871b0ff46c741dd9b920e3420681dc8803100475e46cb8d9642223b0ce1f1c2a0fe46c1475f8046388a3aec1bd27611d6e56d8b188eb339e4776871185b239720b1c71102c51d560118cac87af059c1eb40b1816239023a7c97b0a6a25fa39fce3b01423bb22f5c4c718190cfe19f85eb142117d613e89b88bd714dc55645759c16028475c41f183da07e46c9409d84ca02720f7c1ef1c8207c46e0418983be062212fcba704bd09ce31b857482af055c139450b86ae31fa240c4d10be90f662c483d884c7055c13142c78bd60b1a1e9c19b090105c638a8170831318940c4434386260d0a17ac74907a508d611a82f50a151cde6858b1e8947398477b84a31ddd12ae2558ea28a9b0a5c4ba44bb934e0a5c58b40cb855a0aac06592ac858f09a4951424586324152110c22108aa115c4d44221934e116458b41c9a77e07243928220838f0de412240ad815a071c16384bb1e090b1e16582c91e2d02b62a680ad1fb20b5c78142a58e2a0a92027c46b23ce013a0e3c2cd058e0b3c7ab4057838e015a0bac03902e91cd611282a88e630f0c8c4472f8fba10c430a83b48e5718fc31c83cb037500ce395802d006639e2395cf0d005e3972370c77d0dc11ca640489fb156119be7199009230e19bc8d946e7837e1b9a393c1bf0a1d16c62d883208e43003438cccf50b0a341a389c7ab086d0cce179833300ed0c961928fea8e230dd415446e984261ba231ec2d90ba50eee1dd8de48bff17fc31e83c5078e391a387c7a3166d040e96281028e1b08449e242a7a20a025c04d83b08447088c15386e88e0f02846d146ab9eba3df41e48da282071aac2e3857902051a2634480208d3f075c177869e85bb0b7481181f91b8d1b6636c89f48dd30bec13646e784ce143a372c1e103f23752371c1f903da3702370d1e508b211544ed46d993ee271c18489ce8d9707e40f68db88d932f2c14b89fc8a4b1494149829513b91b1e96280590e051af65c3829713a9097e12f84551ed914964c38297151107fe51a852503fd133e26782028bdf0d2450145b18b6217ba355d2c50b8e088c81e826c8d4715242ca469782ce19f60af81428c8f0bec914463d9c420f2c8bf45d5812a1752311c349144d17fe8e09171079238ea20ec417083917be6ee83208bbb13e432345db820e4e2a09ec13d026e019a2d9d3bb0cfa19449e9459d802a341a0ffca3503fd16063d3870688f3061c23c45258a4614f451e451182361442285ca410a4a28f224fc6cf04b911e60a592ab1ab50f566e3902303ce3e9a152c71d0e4a1ca415242eb87aa0ab20b2c16505d6404416b8f0c87e7038495d427b87e6102c8d5424b81de067c95d42478a36154a106c5790b0616146ad820c83df07bc0fd901a80c3198c030422985a2078a102cdcf22e63e0c24f8f5e83c73e2c734915b078645fa054c5cb04a5018610386bd00c101b680992ce80c302a40f186a30b3a02a4030820703c60814939857d0af603fc06f80db030e04dc13d90130c4609542c082ad11ae01b4033420580c202a402d81d900c2081c05481e301c216a433b8b7b222e43bc203911083c73f6c03080a90c060dac1a386bb0a32061c82a8d5d040e357c068406180c2001c13085b280c3081c35e80a9048e1a8c0f185dd048e03fc735814f0152037c06d8187000e098423c820504524da4125857918fe0dd408c806088f332cc0ec863d0451091e054818720aa17bc05492bb01d6061c0f1940f258e4cec3f7814f02de161482a82ad0a2a39ac2ee840b048d078e0f180a9000e11e407086770a162e242f9869700fe3bf477b84071d99142e0f1859c88f302a40c386ab03c7081c36381e2848b036c06f813705f615820f1c0a903c6050428541e38c0649fc65981d9048a11e2054c5db03c6081c2ff874b015117fe3a5829f0bb248cc1808a748153001c05445ef840e29d22edc20704f629d40f18207000e3f6c14f85dd029e119c2f7841f0bfd078e13d820703c6081c003861d1fb628144c3807d1d5a3a946bf8e870506176a363d3ff16d109ee9ff8858824709ec09146bda7fe216453a46bb830e1aae96381448d4705042ce40438e8e010a34cc73f0d451a5e18989de8d1f01b42b0450b800e4cec28540618006019c030809500411a2622f80568ceb16c442c460588be4aea16dc06d05b507a603186051049054e30f821b081a102c70d414f829e054c0f446638e9a195e003864da5ca18ba323c42300cd190e37682708c83001c13086090c16179a31ec3571a8118d68c9854a8bff02846f883f31be917e61d589908bdf26446998996829f43ac0a78df08bd301bc1f145e388a6113c4c845db8b3e033a2cec59d0bb61024205910e8bb7) (q (ReplayFast.packedGroup 6 0x315c73f415582aa12e490f800b001a1352037c06f0baa0f821f8c4a7064e126a13dc27b07e20fe4764848508b2128c253d2251cc5128e2ab849b85b23bea242c27b07f20fd4779445984f60fc41fa845922ee315c80d445984f60fe41f88ec904f60fe41f8921319c509ee76f840d234a09ec6588edf081a469413d8f7518ae400c2608c9f05b246b21ccc0ab0101099e1338398813b013404e417189e205c208ec375023908362c4820c888311642208b84882b02ac57b849b25261214251841513c1128e23f89b2890b26cc141848508fe2ce224dc6631365124618389c4882b4a4c57b8185090a0c4c93b87050f7e105440b90c909da2752242c28306260d6c3828483082a13b4597447f8e96195a233c25705451146809800704c21d2c37c8669037110ce2a88630882314341f143bf800e274a13cc3bf08a109de208843304ee09e2219c4bd1fe910c62518431004a127477844318936129c72f442f9b5e10bc78b849d203110be24d84a71e1d10ae1ad835914210ff63a28bdd17290fee0c386208123008c04843c59b520f146cf43b78e821d1c5cb434585b245fa146c257051a094a012c3451f023e4401283fd1ec50d161a2854c8753107c2a840259b5a399c7c78f91004a3dbc20283f907523e021a2cdad1f22399c7c78631004a0d147b743a998863de21a2c34508163d8a1a2cc4307f23de2196c7e720350bf638f87f90f910b1e38a871d0e4a0532139c04104e6096c6688cbf199e1894141882a84e70ddc1bc89c9008209a414e8be319e233bc2cd8625019d09a61ba837923da2caa0f4cc95044d06de37e852b163505d61ba815b02ce04640ba41ad838a19d20cbc0391ac213442d785b500064f2a0bbc0c5028505be1348252819314742948aac811304642d9833c800704641ba80ab04c213bc278800301b6037c2b082fb0baa02240a0863504e6124c412854b0e922f1c2428021009a2f041db40898156098400180db02320dd42b080df0baa119c17d84f1206a041c0c380c923ea0da40b78bc100a213d4037808882df31243a680610d3a05da064c18706ca4aaa001c003015611bc17e8550800713c4277818701561e2c064800301d605bc7fc854b03d20a9c9d7416f8f1603240b793af0156065a0b7c0eb09e213bc08c8375030e05bc2a587490d9e16620b7c0c909de04640c3837502de161425f8bc1015613c43c580030daa10ac17540eb830e11fa001c11906ea124c7fc80030aba124495b86d500c64cb42c2816f0751000e24983750a0a152c2818345086603ac0b780030b064a8c39740eb885e0b1c21840c989e213bc0c380eb092611fc31a878b01d603240b684ef09e2124c7fc811906ea061c2828345065a1e3a064c4ef09e2124c1ba8187036e0324031857d0736172a075c0ab0f1613c408c81870caa04ac1cf80eb02860dd408c81ad06d211fc2a586d5104a18dc1fd857d073617642dc46558232061c0a2865506d205b427883750a961b54412806f02661e3e11c92ba8f17061c6ae45b9816616e43db469d94e64be2242c74d06ea1a7437586650cd61ab42424655830e4bf2200c4010ca907ce9c48826808b16840f98c0707860112014c5a103e60f0c02480288f1343640008ea08dcb140c02c42f183c60bc42ff8c5909b90bc637282f08f0b1d2c64e414d80ee09c49cb814c8d47018423743a187420dac351878487430e843c447678e0204f48fc87668f130dac8178785981a095a2cac1070b291576130800d002a1882269c39b073a15e42ae4037806e16bc26941e583ca051239ec0ab08d11a4e2b986f88d1f1adc9e5462d8a8214dc58d459d8afa15e42ce8cf4823f49349fe811e8a9b02ac23740fd81fa05720cbc0b30c59029e0d98041032e029a28fca1b0d1e02ac4ba81830d2628841d3881b0f82153450e8a210db6147c50f46938a9a08ec50e454d81561532347ca1b08aa115c50e800712e917862f087431f291786554873d155515de6a68c0918490f4638b869282d7001c0b58663132905ae003816b13160f44276898c82d70c4c00389910c6210e49ff85f926a6351c83f834706920d644078997130226144b987e10e9605ac5f9925f0c1a260c4c78c4513110f460038577132a18c421c89910bc2265c3a5862f260618344c193531312203c3f0936b079e0f444c78ffb1ada25ca2f0c0070aee265438289908aef001c3a6862f2606260c2bb899713221ce44c380070c1a26240c285e08aef1d34317860907b218c421c9013000e190417a8305068e17e2179c0072275066603b82f304b900a60148c3a8043037c06d8199004215dc34745518aa2119220ac4151661145e3e185168f03362c77983c31da11dbe7089127079245322c8c7151a59113e227876e893f1d241ea849f0b211dee7be91c105b240323b7caeb08aa2ba22dfc5bf1da50efe3b783cb077d1dbe8ca83c11c8d114671d91c10786463a227c44f08a22c5a3b6d01123860924776463d8c7a078a3b4d01b07863fda3b2cec122a20fe48ac47618c4a06a231fc63f0c4a11da31acff90c690f5638b871f0df50cbe197873483cf0b5c27e41bb837618fc0f981e71d120f52142c285076916c602985b08c470d64311408f811e1d82371c20503f236921d8c6cf0b210ebe1d883af001241c2353c7650c4a2b42225c5cd0d4d07665e081d90895) (ReplayFast.packedGroup 6 0x95c0a585490d2e103c287816508d62c046248d130862197c062802d0d8d059612b802304420592297c52f0e9601b4317836b016514be055846f18ae03b40fe8107015615742ff83c50a5e0dac2cec2d71dad14be62b80b30a5e31222aecc57015610543db83750bc914fe23786388a5f09bc9d8852388d6172a287c31f01d90dde06f837689973274965912e8933099428d86f881db03b40558495993a1e1436243d5934e0a4c52a40ed86d601b405584950102037c06d82fb06d60f543b380ed0a1d12561b5806d074202ac38083d50d2e09542b7846f0fba172a163c4cb032a16bc16380c3262206c40b68039020e0bfc24a923101ca006412a820702ce09940e981e9257229ca24ac0ab032a041c98881b10072036c2ea8255013a081a18dc0ab134d09ce21380bc82eb358432485b504e60da40018676818735843249203033616bc98881b1007244d40ba93cb0636030c9fb44598492301a171c12b0a7d08ce22c9036836f32a47f840c58932303405581b7018a16741cd8c9f0afa08cc37a82e30872274c91986e085c712641cd857b073a002c0db8c0d018a16740518c9f0afa0f8c006849504661bd405582e30d8a11ba171d1b523320fe47724233830e1a5c97e81870a7e0b8a089c2a91a7e0aaa062c55d093230340c3859d073a0e6c0518c9f1dea002c2bd857d02320f8c06284950466044c2978523161d16ce13d91be8abb061c05580db0ab9008600980208b57480429c45a3a0de2c6a0dbc4990a9630340c380ab0b3a0e741cd80a3193e3bd42ae800b0af615f408c849507c6031411981b70225006e055801a8b3f390c80f802923211666055826105f6084c2cc459d81c240d22ccc45f00cd16261118c62803b02ac00e405f80be16245a3405f80be2d143a380ab136e2cbc22e84ef27de2d0c40794070fc218043068b3b010e4c5202fc05f01562dd202fcb45165e2d2402f80ab1ad226da02fc47f00bd16260558297136d017e1ad8b4a8093202c024805e8aef281c54a86a9153510c6059922918910ac62fe82b1004a10be160878885630b0c3224233885e10c41198249056112760be851e85633c7c842849d2105010602082b0858f01041634037808200da0a6c0410299127e020849e833301040cc428580820a12010c04100410cbe020832e8ae7010439a433380820cca123c041048d04f6020813c8ac301042ee433980820ce229fc0410a7d121e0208486844b0104112451b8082146a21dc0410875157e020869082e301040b8453980821582295c0410d2914a6020864a86bb01041ae42718082157a028c04100a109760208270846b010412e40bf808202fa05ec04101790636020818c8277010409d4077808201da033c04100cd02de11a8bb9016e2ecc29c8bae87730ad41668f2e86a30b3c01242db86a201120ecc04105b6089a0d5c0ab0356122c18f8c9c83571adc0208749094214a40d580770c861b3ca0d81d7040e0ee20d5c0ab04c214b4236866b0cca137c29484ef0356080490b852b001604ca0d5c0ab23ce11b40d58e9303b114ae8a78fa08a531994335866d0156098429485c10a5a137c930846d193e3e82294c0ab014e145c0e08c9c8a2f02ac62443b980460ee2250c6db094114361b9800306dd12860558c9d19f6312224dc293052a26b40038b1e8317078c0c5801688f311843c482d71e4a36641e48f2e88c30af415f8024877f0efc12f43838016006414c437580160dd2128c3650422088c12843798eba1542111c1fd034606841114239808208e21bbc041030e12821bac0190dd10a6639382988543117420a408b801a0a84045433da1fa36a20f0c9eb177611845db41df99aa1c4a0ebc33d03ae102c28b41d783ae07540f081f903be4a1482341e183ae07541ba81e1250a372a1bac1d703aa4a1470e433da51e0cf40f08d7a867b4a3c6c6421983fa16740d740b9820e06c487280b9049a065e1bd911c81734c440ea90770c563b148b78e1724da028430380b9208a09648b684b722a632dc10c8197013d086602085af032a132c16393328187030c0e1821884e711e42da415782ae0202022cf531eaa01147a784051ca901167aa86251eaa01147a683f91ca901166ce833d1e0a09cc7a48f5518863d2c02282491ca90cf6139849a85e74ec423642739eaa102c72a426980c20202025c4eb0095096e05586e08447084411142198432085c1b041f384220cf40b381f2846f183c695416185e611ba025c4e1075214142b9848b0a0d0106055872d0e360de411b804b008206cc101404b98ae012c1bc83750a1a058211bc62f01010586648804b06f205845ef83c908290586396871b192218bc020825b0b76012c2cf838306ea0ddc1bc816104d2272414e8273179e2ff45f18c01046d09ce396871b192218bc02580410f1a0f2405085a304e5143666a85768a0b130c2a884250a0a13cc359862f0a99141626183a909c2154421284e30a0a16ac2138327015611bc2af87231976141c37b85db00c11416274847a8a071bac37880f289ab008c80891c31c7647048c786250089134635b828a897b50440068c648973130c347403582d6264a016c86919461372013c02d004e00d46c144a78bf64512251ca81052627521e2c6ab1e3a1aac1e583c48937315c7a444858a6e147a1f8c01703c60b5c2e943e187e2))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c2bc839d00120ed427084e31ee2109c21282478672157c1234351a36e3bc462183f923450cf673d900918860fe47ff42d585b20b547a8433986720fd42068edb18863b9219cceef23620fe4621919e86670c9c62b84c909820cbc19e833307f20ce41a88c430acd0d467b982d923510cf61fa840d067a0d4416c8e77188639e21a8ceed18863b8a19ece5d1886396a19cd00b18864002199ce611dee0b6473e432f81562aec37043298bc6149a18bc32723860c5c26482d91efd0c5e1cd839d014615e40048ca5236900be0ce876d23863bb401791c121f635bc31287830f3e1cfc05784d50ec200d412c82f9899e0822159c4f109de4ada157c2af22223ac42069116855f380488b911518ae3f642608fb919c63ac4051800d0afa116488592b70efe135c2708751282e43e2121cf451ca60abc1218f3707f23cec0aa806b1e7d090e1218f44855f394c7a0840d1e890ab6379818c850b0dd469241ad815609842bc85830359090e2058e52812302ac24a8c9d0db60244011824314b2296c011898103020f5435f90c88487008c1ea8243062e0a146a380918122008c1578a590046296c27682ad14a10abe048802304860a1414982af09da2692157c023055b1c141ea42858046126a121c2931a6107360e681d6847708ec0a8858c847736d43f98d9283e307c419e40778dd61bc403b4237a6e608963d7845083cb199c239899081f310f407c41c7884215420d8c1811841066e29a8aa083331c74345828482ef098c1b0417586e20c341b941718a1202f20b4ce811cca0b6477e4165a00a0b647bb41578e9e14dc2a089f682a30b341a8414d850627d209bc297169d03ce149858681db0d1c0768067052a194a076cc9d02a20202033c3590bdd014e055864901e60d9c157800d00321bdc793806701da3ad437986ed026e014c2d781af040e0be40a4c4870199014e07680f30dda1bcc3248eb506ce04dc157814d044a014c033814880a719241b382af003220342c982f904a6014c061414d81da03cc1b386490dda1bcc75a81371ac24cea0a4c6f71bcd04de32482af0032066405e8319097a094c0b78a1481fb14e401f40f3805a0db4079806701da1bcc0b0846f01860ccc17c806081e7019c37b809e81db02ac3248eb50dee0ab400c924d00ce0acc32482ad00321bdc08f920300ce1bcc376819b01da19c433684fb018603cc07e846307c6160c0b840fd89c60ce2079c19b0c9203b433884fb0186480c0338eb50dee1bcc37680fd017a05c407986a281fb108c06640ed8c920ab400c86f7023e019c0cd809f0dee1bcc37680cd07c61ed42bd814c80cf192403382af001a090a033c64901da00341b385ad005a019c5f6935481db0d9c32482ad0942192406ac5ad00cf131c33c405b81e6073a02bc00704c2136a027c2590716137a016c02d00b619c42a48057009e02ac2288c9c80b703f40c3804f005a016c09b806701aa03b4027802d029602cc274413782ce1a5c37b814481fb015c02780ab01b6037c07f80fd027a0bec89740fd809e015c06f8187005a02ac0ba8ff901aa03f41e891f50292045c26593d713c6160c053939681fb013c01680ed8166030a06ac04f00ae02ac38a87250c5e3272061c6f30dda01da02dc15d0dee123202bc05b030e013c01680ab00ae06c42d785d70d7605141b486f3063e07f40b381172692030c2288c48818709849cb80b3006d015e061805b010a1aec0c3814502ce00b40a586ed0de60c7c18c848d009e02ac130866909da131c01f83fb016605a419c805702e1030e042802d0186327c01f40c3810a016c027814b030e00b435d831f272e07940a281150156030c323937318910216083820880b7013c01685490dee1bc402d80850411030e02780b2810b021409b80df005a036c37b804f0a921bc402d86eb030e0c6407e806705f614ac1014085805a1bdc0278549030e02ac9c5869725fa180c35b939702ee02cc21893ff09d1016e0d8860301aa02cc0c6404f80b603b41b5802d009e4c44301404f81da2cfc1d0836b005a02ac130804f0e921bc40b2845f07e60214301404f81da2cfc0c383a106d600b492f81570c06038406d80c304aa016437380cd0dd604dc295804f25924e5a0abc20701db00b42ca854900b6035402d815703fa165401686f1074202ac332818d01f20dd419480ec82af016c01685af0b2a1bac378854906d602ac13092732822002c12a869702ae071c33c93cb272e06347fc85b082af1bc413085850a0606e40ab41c788760bd20b2c3e9019903b611b8fa0812f15249cb4085a72e013e06f80db01c20dac01680ab04c2095c12a931101863fe402784f508be089c04b813d07a20a62027c02104a900b6016836b00da0e84055870104aa15bc042402d815600b423f8c48805b00b402787010d7604d406d80df05f614e2062c7490d25013e0e3802d0c0602ac02782370abe1bbc37a85470aa24b149d886c70dba139c24c404f8dea0da41b585490a8e49149d68447009e30347d0404f81560504027802d8156041c297802d06d60da4062823b02ca4eb407686f50dde479c05981990c7103b611d802d06d20dac0b293ad018a14bc08380ed015612d40c3814502ce239c91481bd065e479c29f423b81560314016836b18910596055846f018b00b41b5823a805b01b405581070a5e) (ReplayFast.packedGroup 6 0x349a0a0d1ef16560a0c4e8402f805e404209ec625004603ca09ad3a3042605da095c21900121c8207fcd83071a4962079cb1701e60c4c1838b1d09422b52079c0f3090a00b429a8b1e81e7357c6728d5f005a0d5a06fc2530121032615880f3059e083205dc0df005a032405d40e181560ca2064c0df07d6032206fc33f01be038420e80ab0d9a14f454a8519067648fc338845081c3282c06fc0ab01be1d2c32640df8a6e281429b8a0d0a32105c22280ab12e6115c27886cd074a11bc06f91bf080e0c9c31540dfa47e0a5c50640db860a01be010860280ab137427e82d11c59014609585728043008402a825302b1008602a815901b6037c0c380210b3204d412b402180de014407080df01fe487c2bd8021044d03fe0288d7280df01542d4815880ab01440ac805501b6037c0c381af0af601bc07f813c80df015406f81af0af602ac94280db04c2033403785aa827b050409e825505f60762028c10700a205641b2811901b6037c0c382fb1936211c1cf86d105d501460ac836504aa05641b2811900aa061c0558261042e13d4028808100c20dde942825682b3024402ac10700a902fe2cf91ce80ab015405f80ff02b210520cfc28300bd015610384bf01e2015205fc0e101be061c1048207181a03fc02a814f0bb2067c05f837b002d067e05580db01be09842ea855080ab036c06f80ab04c201542e385d506ed0566055826102b2067a1e0c0ab03a10d5e1ac83570a3d099613280bc839300240e4436d88a6110218bc66d062d022e00c808a835b0c640d641958d3e12b201bc195006d0d560118b6084970a4c2fa420d85720b44780417f85b24452079c0250f120adc1584007955602440038aaf08aa092c50780f31566083453e8007155e1b0c1aa817f0601001e1258a0f041a29f408780f315660d5439c80070ee22652106c20d015637a2106c2110ab60832079c2ff0496283c00389950e8e0db407980910e8e001c4ca824b141e1b3c1b380d90a860d64552836f82221dc2079c24b141e2a642998091000e26540bf92ef10221dcc8ea8a7d01e6183c1c7436d94fa0d341ca424b84960bfa180c535157d0bfe05589f884970c040168ab31176001c17f899501e6183c1b6867314ea4efc125436d86b62aca180c30108ae2652180c00708aa2aba17fc007132a060c0168ab30e72115c29a856b10361f041829276841b02ac83e41cf8b9211ba071cee5201219bc12491b481a3315c104408381063d9a057c36f005a0db2053c5ad0d1d01e616882cf1e2901c6053848a80b713bc3274039930a0a5c53d400f820e00e400786308073016c00780af07aa0f0401c803b0a4a02042ec829f06be040c16782111ac217fa02dc00f015e0f54068803b246e016c2928081054e176202dc0d12592034491b803b00c212fc00780af07aa00e425685d9130e1564609400f87aa034401d8009015603bc1f4800f246e4b6417f84bf0e2a1c7402d93030a4a27e4189814e801f0fa407180df01560f5406883c1007200ec0078009039e1494040801d13f212b432f830d1ac2356c927806707de162c2be86510ede0c047d18427083e040c082842d06e201c437a8078839f0f0401c830d0076018406f83d501a20f0401c8009041a073c307937309ed0fa6068868d25920fa41f98d6105010fce1e0803906190fa606880ab07aa0f0429280810e1a4b2401c803b1ac213bc15383ee87c717c47d040d181a200e404241d188de027a068c10701a20f0401c825304ae02ac06f808107c61132068c0390782095c1a382530076002408380610dbe07440e59373095a18c41ec821101a210e453a83aa87c7002401c83e300760f542928523276218640e883e90b8a030a1f4d20b07dd0f8e104808087ab00e410443c1820e00e41048090876b0d1c23343a18156344a185c02315da2bbc003899f15d2413c2f984830e0a0c2a1c5c3ab15a50886055809104420c7c689422181560e2c110837e871702ac1c4830507160d6c5ee81850f7e205c86484ed1601088605580230e820e24182802d0a3e1274110856d1336206a1c5c38900461c144d2829716110e2601184ba83331d2425f8199014e41d21bfc0230e6d08ce04781f904650da632e844a86c3377c31443519f3a29bc21a433d8c6e17c42b04339a296451c2068eba80ff03bc6ca407d80fa01fc28f433393be0a5c5cd432f837a098c33a81a320b90c5e3a4837e85ab095c04842af85b20544157424793be27844ed909d12f1066e99d8436831f00b42a541699c6a1cc48dc40c98192066c55341659ef6440416891bc817734ec556853b1529020e1e183c11ef901a61938c57048e0b5402384c1014648947c291cb05b2405a023d22505aa091c19380472396315c80b82d91f09011e197824718ae0c9c05184c9066612fc8eb816902ca3c546e290251f4a18ec0c7804700d240146218403201d01a605d838900d21d5c04141658146132462b8247064e0cbc0b480a30992091c62b832708060fdc18b8c4302c90cce27680a282cb05948d7432f85aa091c62b8327203a47448e280a309920b647c442d589c212cc2694247865e0c9c199839b073a15e400483b509c2091c62b903501460cf416a8350848f0cbc19980a30d0e0e6c2bc839d00120ed427084e31ee20ce477283f923321e1c214824686730cbc19980a30d0e)) (q (ReplayFast.packedGroup 6 0xd2414e8309159e2e743de87b9005a007c3d387ad061e50142ef8ab7002a1f5c10581032121044606982970f6e105404980f581ba0d6c5ce40d38666105429287b7018e034c06e89e113ba03d4128811081eb0ccc20a87b70626034c9d080f513b904462fb830e81eb11b47f440dd875a0d9c367815b02ce07cc9ad848f0df5034e19980c7138a0c4c4748525082a27341348349053a00b400f830f05be043c17480dd01d2275c23691e701ea424a063c5250f6e10541308121065d005614d82971c4e2d9c4748333082a0984926835905be024c3de802f05560aa43d3810f0bbe16142c5857d002a031c06e8b8f07660a92008c261037a0c6496c837504c604d40e4800f0021032e14d834d021e4fe43d987750261024e3db8525052e060420a821101260c3c065838516ce034c5c9812500c60eb414d8b9d060e1cec1c087bd0f4e4dd409440d381260c3c06587b7052e060420a8111039607cc1b38b9d0e761b0406984f10d79072e049830f02220a5c29287b7082a0844065838516ce4e845c2808703020a6c18381918f5204a62778b8e81270a5c20a87b727422e141b28c9b105a024c36983e5172611a41b6913081970ccc20a87b70422149414b818102524e8c5b3822b173a0e3c36783670e2e072c06586fa825304a43db8525082a162411184f682430c6429240dda7624b140d9820b0f220b9a00fc31f003d00be14b8b78802305b43db8415003e0c7c631826120ba08040e085e70e9200440c8401f82da1edc20a801f005e07f462b837504c64ec4090402f82da1edc19980dd0d7a074423786e10cbe00ba0e8c2570dee327c0e840dd82da1edc20a8253042a098423780dd0b4a070410140dd882a05b43db801f04a6084c01685890c46098418c86e1005e080c0df80dd041a08fa00fc16d0f6e1054130801f0412315c15a41358342068c0de8134803f0cbc00f42b588de3aa2144cc0d041105b620a860f02da4dcc20a9129061505b620a863106f2105489483b720264ffc3079373003e0ad44ed8b6505122e641ad8181070208440b687bd04de16045c642b5882a183c9b99129202618c421c801f056a326c1ee83aa856b007c142caf3075505b6997821102ce05b4081884e84d327144ef89cd061227820fbc4a7008907d61b383b0838b0a8c08c850a83871a8400341a98b9a173c003419784f640da0c4d22500b505de27b8372819f016c62b9080817302e40fa81f71c6d02e66fb81f92205003e00783d281533e74134405b8c6218ac02d916d067602e40548fa1019e07f414240cf8172075476282591fd639643c1879f0352028470b40a980b602a48b681030172082419d824d032e439205cc10d03f2385a02dc05b0676095c02d8feb01520cec04f8fa104a616fc66a830d066e42a416082b5064a3d74872835d0901016e19d839922de45b405480ab017244741268ec520ee033c8728207196e070c0e28313164e016c20a40cf83fa385c0c4904481730cec1cc81a3017243940678f5d05ae0af48b890a90972027a067c0b9020e439205cc2cb059245c405c8f5c815305dc12c80a906a245bc19f81fd22da17643158e17208a166c067433f9c2e45b4318833e86a302ac87283511d8a385c0fa80a10bb2261a1a8cec50bb243940558e17040e02840de849081534ebc054833a867f18ac0fc810c867745bc8b686310279062605081888653008435d430f945e0a5c4bc42fb87463f5a175c2cd056a3cc2167ce251c8a103472084c102aa028c71e40638422018a158c76308c21e2416b8f2484eb1bc493f423b830205f44be423587c6094a117c4f90bd202f2023c04721c5067e29680c2832308d40644173803a064411d817309de2eb20b9c17300be02ac14189e882e72ed426b8191047602ac4f48cfb16da2e1c1538fc702e62e820c8c19114720d6405589e9170e196c5da4191815627a4117802d177a060439d8275176a14642b5881b0f8249dc0c884ef0475064605589e9030200b45de873b176a08bc13a85190ad6206c3e08191162604320c8cbb5170e2eb405589e905622db47e38ba10322067a158c0ab09e633ec5ba4275815627a45da802108ae09d45d8851d056241bc18286ba856300b41ad8bbc84eb0084529423b86262eea117c0ab13d2114c5c3422780424aea10cd1cf1c860f0c8c8420d95c21d6416c8706836f0c1411d8151036e0b4478483bd1e0d07663a490c683970d9c413417b8982154a0bbc5d9082900a67868f671efa00a46d1415982ce4d92026c1cb009a0d420a1c143077637b20a1c3bd079242da090c46904e904360bb8a971552048455180ab1326050c55886c1021a001c1ad822e821b0434506800314f6048455180ab13262aa40c18177152e1e6425284ef153d050e08681d8824304345068021030e046c0a18177152e04345068aa9015600b455885311326060c1a38091010220b453d86c3107504360ac8177152e083454f8aa90252043455884ff02422a8c2389196821b05640bb8a97155214cc055899302f64bbc01183591022295c3b9808124f204341d6415982ee2a5c554853314f6035c0ac420d82ee2a5c554853309de1964003412182421fd4187417789e2001c0bb8ab115521c142768a9e82ef05dc0558aa90f3200b48298a0c83b300b45064177862613c40034159a5d2498c9774137826e) (ReplayFast.packedGroup 6 0x17c300860d087214c45308087264500c612b810d250a0934565806b0c4a449475e8031019e08c4050823d194618dc8968413009107e606781f900d50a368c88ff705b23da207fc15701fe101470f415781fe0ffc92c41218872055c837410b8302048207acba91e31038e96284650215036607a80e2815702ac06c419f81ea067a11dc0ab047502a605580a8850b03d4344426f81560e22136c0ab0db100e6055803884d302ac1bf40ed815603b20f2c0ab03c90536055814c83c302ac0f0426381ea1812130c0ab05e500d6055803484a302ac394424b81560d52124c0ab0ebd091e055875482af02ac0ab409d8156027211fc0ab049508de055870e845703d42ea421f81561b2210bc0ab0bf1082e0558612840302ac40441ff81ea15fa0f9c0ab13e507be05589ec83a302ac59341cf81ea13ea0e5c0ab0ef906ee07a845e837302ac4d841ab815626320d3c0ab130506460558972831b02ac4d64189815626aa0b7c0ab130905b607a844882cb02ac4dd4163815625da0b0c0ab1331056e05589ae828702ac4e14141815626f209bc0ab13d504d605589ee826302ac4c8412b81562702094c0ab132d048e055897c824302ac4bd4113815626fa088c0ab13ed042e081804081f7174c16080c881eb02ac13040f19f960b6487740ef89b20bac17d40e38e9a06e206ec13d00d5036609b8b750282035c16d40cf9c1e01ac06c8e031b02033c06e8257027a02cc9ff940707f2381c621840d1c1605542608eea81bb036462b8e0281b336042058e0e819f383c0678e0881a70b04022404b8d16012a067c4051b01032e1888313000d03260a190ab214a0f0c6f140c781de089a05bc335017902c68098237193e48fa04bc0d9012e4b3a053d117027a4452049c21f00a60e42035d14b1d76024c8a5827b0672055403591428147316400b40938816448a044c2d72229020e775841b09e500de2618275272e00da040c0231d2d01de0fe812a80cb0194762807718ae39e203bceed03121c42032c3271d89018e9d29302809b16dc0c480831b4501062ec8010807713c46064033820a00be0198107015611bc019831f01560204019831f250a00bc96480ab0832479c35b8638806700bc019803b007a0c9c064403389e20e72017c02f09e240d2017c0190a9a13c4606802f00660c7435c8101023e010402680b7049e0142026c6f9034e1c02020c31f003202ac2b380b10f3100ce2788019258e3bd400c84ef09e2124c99d92c720aa00cc0178c0d0a9a02ac020804d02ca07bc3cc404d89e20a22020c4f103fd00ce28993fd0ca20102017c4f1014e192403f810a803f0abc1214019803e0c74019800d000613c4089400d801a00cc00f831f250a13c42a986b10d6e0c7424f81ab0abe0cc41b380bd05520aac0b780190b160a32006c02f001a3ee2017c74d0066007c18e802f02c500ce0558261003e00cc03194070099018e35786b5099a16b403b818d157a29cc224404d803e0c7c942831d015613bc083854d00c618e425f91e7275e0132019c01f063e4a1418e80ab0e2e1c7c0178033020e3ee4004852902c2018e31c81bb0f3100ce35b801e805f1834219402980ca094c10b8be6803f02ac00f8557039d007e00f80ab04c2489499d802900d210d2014c6110c2a15c42cb401f95fa13c4277869b075e15441df801f005e16ca00fc55115fa0e4c1df81890066033c27784f1075e1a6c00f900f1fea166c42a8dbe803f16842a884ef09e20ebc57e83930d36033c0c48033003e43c442a8df6803f154457e8393031200cc06785a109de13c41d7869b003e3b3c42a8d88803f154457e8393031200cc06785a109de13c41d7869b003e00a2017c1550146038a014d18d10aa38e200fc249059a00a2008c0ab00221054307816d012200bc9b986310872404c1828063003e326c142401f802205b420a802f0c6210e48948305003e048a037d28500c1018e008816d13b60a4c543402f802210548948415002205b49a8802f01e213b42518559044e0f7400f8987000e2a342418a86805f00440b68091082a4d44541801f004201bc99d92cb049a12b200fc293048d0056108836502323104044867c80231edc292841500220054017801f04220e144e2849101ba27841ad92770f7a1efc3d38775000613c4277830f0d7a275c9e4937513b20a6c031401f802a00bc4ee80110a4a10544e68349003e0e144e284910e8a1ef43d385df09de275a00fc015139a082c06389c50922007c017c18513b5007e14e8349002a2774049874513c21ee401687ad156e0c3a00ac0110a4a10540c08297002a00bc00f820b19f60d245b38307053a024c5ce802d061e2adc3d687b907f9024e14e830706920cac93b401f802a00bc14b81810022149420a92c5070a2e145b38087060e007c517802d173a502c094401f96ce0a740878190802b0a5c00887b70a4a10541088093070a03d2008c7b70a4a10540698015037a0044108809304da09bc1a3816726ad004620a8525002a06f40698297066600445ce801f01f62e945c7401f86660c4c0698181052e00445ce865d005e0d2436182e50a322b3c3dc87ad0f6e10542928015037a0dd43ae829b249e032c9299275145e2e4c105851105fa09ba008c4150a4a005400887b6802b034c14b818106660c4c29281d5082a09645b38111005e))) (q (q (ReplayFast.packedGroup 6 0x1c601080ea806700cc02280710126031c0a5863101664dcc18282a30046029c28f40c7812601c401980450c6202cc9b983050046008428f82a3014f029c3168574812700cc08380c7004600cc1828091063e011405993730c6210e428c80930546168c03880cf093a0324050847509da0d8475f40c7804600cc1828091063e011405993730c6210e428c80930546168c24e80c7019306243bb831a818f01c40488033008a02cc9b982a3019e0c7c05084f3002213042aa40a782420c6a049c1870a3201c40198091008a18c421c80b326e60c7c18c830500464bf428585a320de1d6a038c09100660114059937306e602bc08c818700420d1c3188439063e0c1401181450a32168c038865d20de2c62038c09100660114059937306e600840578119030e051428c8305068e18c421c831f00460c648378b1915a60c6c34181b0808b0884019c091008a029c10381c1094202cc064802d0e9201c438e8033068e0b8417a821d023900ce05380b30122081c02281c1019206fc0cc9407004603cc008844f018e15347f485d90066453c04940c9814e02cca03802301e6143406482a3018d0326053850d0166501c01180f30006142c063c54d1595029e02280910046029c318935100c610e474b80c716324bec59040c7814e008c048804500c63a5c98187330c6210e49a880b3018e00841138209040e4cec07381b3038248a40ae832914760d1c057827507160a4410e868327ce06943d2816d107a164435284b106c1031e0538091008a4d4415183730022081c035863101220824067914f0792042a053c023014e00b428f826f00460e842278520814f031c13483a10cba0244011826f01ba00840c3814724fe032405340dd84d2008c28f82a3093a03741f340c784de09a429a802301e61d0c1a3804501220044103844f036606f42b2881310221e9c41c80c715ae03dc1b084ed16161a1407493ed05720bb207bc347070e0df2063c7430aca204c41f865d0b9a031c3858698818f329c8464045808a02cc04880230a2e501c31882490872092c07b8021018e4aec963820701ce06cc0ae8145068e146484688130f4e03249f3838a8217155411880a3020b0fe488d40f78a2e008c28f80b3280e092c31884390a420922022c0b30122008c08281870a2e082428f9373229e0dcc151804501ae091c276861b0021038e0be81850215037e11b865d03a103261228e9681530adc064406f812201440378211015210ac27b8371250a1002054c4390a9a0236048805100de08449278039000e05ac21584f706e22144942808d03ee02a4182857709da0a9c00b8010815312ac05080ce80df01442ad80df250a01b6071805180720144190806d003601bc05481d71f3a0bbc00885d100d6032408382bd0ba502a60878399050605aa037c10f007209f4003406d8122006c1bb40518036024412b810f025209fc143810d00a2303c0374051821e04a413f8287021a4ffc00d8039012201449b9806d04ae182c3f6815e80a30044087812904fe0a1c08693ff003600e4028812d250a03dc054818a81ef145442880f682bf16bc0da8678825b006c16a4129821e09f40b58398821f043c0a08039021e04ac1cc801b0252050c016937307a237840b141298072043c0958011009217441a1410f852601260248051034e299c01c800700221afc9f8404994ce069c01c8007005a04b4020c01108ba148200dc04104fa01041498091003601041b281e5005a00e40a181b90256125c382805f09da08fa00dc041052601040248129003600e40958315028616f40a0401b808200e4095831507320d1c048836703721d0416f817d021e1efc40b815f00363a440a0415f807204ac0a093730ad21464112412984fa0102024c04104fa058a020c1290072001c048812d005a0d94028804903ca1c1424b804109da006a096ca0105060642094c399068e04a41058039000e04b432e847f00a104b601c800709da010434080cb184104a600d8039000e343c0f2405194da0a0c094404994ba0a0c0b7404187be06aa01cc0490732010402886b7025a01240488011007213ac07182a70422093401881e307e20afc04680c880730044020805100921adc0968091003a057c01682510cc20bc40f181030422093401883530071057e024801d0022010402886b7025a041c0af810d0302035c1e285a70ba6098431283230409057e00881d70dc60bc403b832303fd01460b480410d6e012418e810109de057c0848011054e014489e4169808201240b4810d0302041c096804909e213bc00e8011054e415a0b4c04102d204b4365804903f21c2400e8107095207c20fcc31d008105a635b82dc825b0104024802f821200ba05cc14f002101960c0810c8083012411e804909de07e400882a70e7a097c0c38041009a16dc05c801900ca04340b4812d030108f627782a70a9a4eba0afc15f013607e6277802f054e073639e8040806307e40184131852e04c20c0c297032101260c0804902d506060c0831d039907fe06482c50ba507363a6862f0c120f64894818127fe172432080f7095a07fc052418187b244a40e640878e0610ca024c04905060f643a68091002244a4809862f03ca29b4304860d0c8200b417a836714c20c14033904c80930604141873b09de13c4008874d225218bc31881e514ca) (ReplayFast.packedGroup 6 0x11e00b803d086618c420f842304a601640b880b4807b18c4219841f18ae02aa00bc091000b011c01e80170066088c0fe922f24ae183c1268167012e4d444da80cf070601d400280111a4a155411883c90209005e01e860f2252018c02780810706011c59f804d040e01d49a8801108664b149d0824d016226d400b404f840e01d43188e2d009e0042023c047041101d60688c57008d01563a98d78808f00cc01e9351003613da01ec663007a18c402a80b7018618c421c8055016e0f3c1828c2d26e600cc18c809d0342011c1d5834700ea0952023c03300fa02e402380af018a05e407180211ab903162c792770d061efc5b583cd1645030e20f80ab802202ac0a9407599aa031403a81bb01850316092805881870c6480986310682042405e833d0846047c637409d8406095c1298cd506ca0cd405e8423013902de01e80cd00aa0c1461693730c6210e406183ab016e041c0f340c3819a01f405c865d016d02e65df8110808f0d6c5df8046816f11d426e4055840e00f405880b9007a30b49b98207041202c402a80b70186031431882d10596154421180110ba6028c2e184c5027622ba062c1e30021030e01e8207016202d205bc037016b054c0084055807a082461680cd006e0334616937300aa00842e140b1985a4dcc80986310646316406685050a0e131402a403d816a00f418f80b0816b034418c8033111a00442688c5700d200a489e409d83fa47641298371013a02da058c5eb0b9101f60a68b5880d710dc1eb80cc807f074c8f59332800b030c62b8631007e0014182827b00d602c41f0807d04a6339c059d37302f501f60118631087202cc03e851f26e60634354831a8163006c002406b818602c401f827b18ae18c40088005002a10cc21183b500d602f405a8372818700fc008800504f61024055c0150c6215440e3810902024dcc1ed8560807f004401f80ab0c3e03061d48630807f004401f861f0157315c19392252042474c16c8f8c807f01a40cb4005800a3be40028011040e09ec068821b18b218c2002c03f00220014060828901550306060840918ae489481082cd1f19030626080ab832e1f341d4861e807f0044002820704f6102c3188c59015600fc90c81530182131426182291ebd030613d8631040e3164055803f243200440a985510846071ca03937309e6154c23d8270807f081c13d863118b2004406881530aa2108c06180c1007e09ac07e40c381a2081c13d863118b200440a984c5007e03060d08032815708240d18032800b444c414827b081a44340aa8fb919c60014884405785b2090a027cc59029d003601c80110016003418f80c4801b015c027802d004e1bbc2af82390d16081c25f854d001a176202bc00b063e165a027c7490cad009e01381d90017002c35b8209007100f67d88038801719b4606803d00ae1d2437f86cf007a19ac33286b7009e002c0d79217018e19b4016933b045a02aa027c00b0cda00b407280c1058e14e201ec66b001606bc06380570cca1ab4061819f009e1adc24492610199002e3568057019200f40cf800b018604cc06640c98e92015c005803d0d5a1bfc366814880af0064332866b0192015c0e7839703990326375825c818f199433580d8814f16b4263867a81370a5409840998042051a009c0130391025e010938a812b00e417f407188aa0c02026c02104c500560168014808b33b402d83c902ad005600d8027002a0a2c2a6825b00d2315c13c827705b2013200ac01500360f0200ac015004f0c7c01c401588ea01c400a85ff002a01c423a801b0042009c04a8082804f01c423a801b0042025c00a807100360fac0228fa1046a08ba00ac07108ea006c01084c115fa025c04c8afd00e2005484080268133006c12d4097812e087c33081e1041a04da04bc20f052e07ba04ac47515fa17fc2ec804501be093408140838bfe16741e240718036153200ac31f24fe040400d8319060a01c428c83470a36357c02281f3002a026c136873d0e7d01c618f927f063200840c391a725fa0aa400d804504ae2bf4049404786b60442013c01b060a04340978039000e17840168011026208041ad8369042e210c40b93ee803710cc331804700e204e40c3801b008e01c43318027063204e405e80330866025404d80990a8a151c1b28631084e4ffc041822b0342080c0f48252804f011c0c78631002210cc0238071027202f40108423084e13042e9821b0c3e009c047819708160fe405084b722a1006e190839f0136006a038c047004201c4016938b02360a3a038c097008e10cc0388021271601a427c86970fb2141400880a70642024c17793b100a1029e010818725fa469c18c82a90125025e318818700421a5c0ae858b05c601c403480470a0a0044049c479056201ac1e480ce80e310cc3068047004201c49c581590af6338a038c43300221834010938b0d2e056421b85f10bda005c12a80970389011e010814b0042061c0498145049e045408b80470c6201c412981fd03420a1462b80a6815f0eac257828304d9029e0108187028a033420f854e80e3024c023831900e20084127848d049a080c1338187028a029c17c81df0865029e08a8299042a00fc219806902b1011e01081870126051408a824f06d6006c307912906424b2c9df922f06c6093438c8011007e0a2c0234093815e)) (q (ReplayFast.packedGroup 6 0x8c62c83f9004d002e27784f10016081c25f8289029d002e104803b040e008427884ef097e028402b800b014900be01882548007019c001402d84b20142000c001065900ae0818002804f0004272402580020fb2011c0010885007e17b800280334ec4001401780021daa009c00106bd003e0008fd4801b000481040079e2600060108001033a003c2568087001a001a007c001002602ec0438039001a067400b8107001e4a043534017804200040098087001a067431f4013820e004a003c0070c4a03ba009c1eb03da004a007c017001e189400f4001833a082400c8001003f00340ce81070695006e35b84d10036009a00cc001033a095c01080170102003a00bc2bb01a5003e00690a105a63cc2000c0010042003c60a819d04060084066809f18b2005c008400180420c9c0ce800d0001005e00680fa802700347f7400f801a008c0ce8477004a11f4161840b1ca1003600b802b005a005c0ce800d01220144129830d0426007c9dd8013001d00360168017033a008400c82ef032a021c028800d27621542016c19d007a06741048203006600a6177833100520994129402b8c92009e053800b01a900660178320802f005c0ce803c802f008400b8019182a192475a8053033a00ac0ba4019802e1924029819d041212b403f822700dd005e0088017033a009c1e483c700321dea00bc017002200b404b863d0796016c008819d007e080c17785c7066209ca01fc09d00e900b66cf82d91c41005e0ce8151002e090c16c8e6d01e1009e00c80ff24b1000623b8023004a0b0c72882c30001008e16c842e801b03d416c8d16800f06741dc85008007000c0038073052e01aa001c041001a00b40018070801b01040068023008e009c01f8535144900fe0208537004f01040068023008e001c008845b030a44e440d87c10086009c0a1816523ba00fc0ad4023800e008c14b81608087003402380070082004422d82970286010c0b14047801607d2006c041001a01c2020c141004f0a5c003c06100fa012402580550e8e013402f8041000e009c18b804f068e0dbc023404180fa012402580550e8e0184020834706ce0dac02c8395009d0106024804b009a017c020804f0a920254008404180c601540208060809b01240258055009a013c687800d00c50136024802d0095012636b805d0152013436b806100f201540278071002211740218047007f1a3404280490632022c0d68bc10ef200fc36b84f10566465a054c6d70152017602e80548153004436b8079009e018402a845d060e1aa203cc00300aa01c603c80590d8602a40308185069e01c2054c05d00b202a4278805e81530d3c361818308ae0e9c40888390605016602c829703710176035805d052e012a035c12b00c20c4c035843f02c501ae02e802d028501760c2805d0256018435f863280bb01ac14b86d7054201743f2408583aa014202ec35b00950086010805d01090086083805d095a00e40658021006a0d640438069240a085a034c293052e021a02ec05d008b004400c80690089026604c8fd502fe090a00fc151003d019e1a3937900cd02660a88098813b1a6c04e40a38142053a02bc5d30152053a00bc0171fae015c88b40a18452174a021c3590d521fec1688042813b174403640999e260b44811407d804601f204bc3451ebd025600a809880db06a40434005800a01b2018c005006100be002802e811f001411d408d800a05ca043c00502190206002813c80fb0014079407b800a03b203cc005046d01d6002809480e700140f9406b800a0742034c00503950196002813480c700145ae4061800a044a02cc005165501560028b56809f0014511404d800a2c92025c00516bd011e0028b52807b095c019401d800a025400e865f004a035c01ac035000a0a541498122806b0014032401b81f20ab200cc0050a99005e0a880792049001e1b58026800b00140488007002e001400c819d250a3e8477080cd00a200e4008860f064200549b993ff202608cc046855100d6154c2b181da8033001c00d8257000a10cc306937302ee0142003c017000e38b40028051002e01a40434007802e00640cb80170032033403080070c6200140fd801107860f243b28505097e137402581c2803348940348631002e1544306819a800f4ffc00b808f000e19fc62b80551b89001e00b808f000a38941938281000e1a846c8807b1c91005e01e801918ae005c912832701590066219860d0c5e18c400b80110866108c3a5803d00c203043068005029e028c0288091265e036c4da4017886600f400c80c1006a005c3188423008e4c0c89492cb0e2a1b1c12686e50a1200440a78eeb0a72130c0db4047800a014201ac019086618c420f80b4803300f401a8329006a04fc658803d098200646f74035807a315c2568433006a18340594035800a10cc01e80bb0c62107c008861d0f02049c1938219007200d400380a10d42013201ec4330c1a501c0028321086618c4211841f008e00f40118011244a0c9c05e80630982016402783e100e602fc7c382d90ed101ce00280bb081a07748e982ef0325013e00283c3009e02ec14640598866011c318841f084602f40318011064e489401e802300b20132031c073073613cc2bd8411186d016600284c1009e02ec2cf8dc105b2369a027c1dd05de438a026c2cf07c1) (q (ReplayFast.packedGroup 3 0x7a006c01b010e01a400580cb00260044006800f0c4e005403d82168027004400d803e80030044010801b004a000494280130126020c03b801880270004126801b250a0012000c0210026009400d8015007e00d400e84c10001004e012801b002e004c120926b003300b400c40258042009400d9285005a002c051802b049a032c01f802f0112090a012c0210016006c256806d0131008e2f5800b0c2e316401b80cc8037006c62b80448037006c01280270037095c10480110406006c011402784ae08240088203002e31640668c150045006600c8550801700e4008831f0015008e0108257040600a439590e308ee) (ReplayFast.packedGroup 2 0x330022006c0019285000200540028035049a0d6401840038036000c14a800b00d201d406580130022003c0838015000e01ec01a808f01ae20cc04684ed00c9000e00d8075005a0044043800d0002005404d80e100061f92000c0010036504400492852622002c065802d00224cec14f814f0046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32119 : (runProg 6 (evenMask 217) (s32119,get4 s32119 0) p32119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h68 h70 h76 h88 h90 h96 h100 h102 h108 h112 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s32119 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3721,Z7268,(R u1 Z8 1)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5058,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u38 Z1938 38),(R Z6026 u68 68),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2806,(R Z6828 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u38 Z267 38),Z4126,(R Z7471 u116 116),(R u38 Z267 38)⟩,⟨(R u24 Z1189 24),(R Z5270 u100 100),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2108,Z6200,Z2108,Z2108⟩,⟨(R u63 Z3024 63),(R (R Z6915 u70 70) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4356 u112 112),Z7669,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1392,Z5400,Z1392,Z1392⟩,⟨Z2319,Z6460,Z2319,Z2319⟩,⟨(R Z3228 u118 118),Z7040,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4768,(R Z7768 u118 118),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5761 u100 100),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2529 113),(R (R Z6720 u68 68) u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,Z7157,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R (R Z7290 u116 116) u118 118),(R u65 Z34 65)⟩,⟨Z1071,Z5087,Z1071,Z1071⟩,⟨Z2006,(R Z6066 u70 70),Z2006,Z2006⟩,⟨(R u24 Z2866 24),(R Z6847 u68 68),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u24 Z365 24),Z4192,(R Z7586 u118 118),(R u24 Z365 24)⟩,⟨Z1273,(R Z5303 u112 112),Z1273,Z1273⟩,⟨Z2145,Z6248,Z2145,Z2145⟩,⟨Z3086,(R Z6970 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z658 79),(R Z4500 u112 112),Z7693,(R u79 Z658 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5417,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2352,Z6534,Z2352,Z2352⟩,⟨(R u127 Z3255 127),Z7095,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z902,Z4791,(R Z7806 u118 118),Z902⟩,⟨(R Z1762 u100 100),Z5820,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2545 49),(R Z6739 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3563,Z7184,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7353,Z88⟩,⟨(R u24 Z1091 24),(R Z5189 u112 112),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u38 Z2034 38),Z6108,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u49 Z2932 49),(R (R Z6878 u68 68) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4252,(R Z7610 u118 118),(R u65 Z437 65)⟩,⟨(R u26 Z1296 26),(R Z5323 u112 112),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u108 Z2173 108),Z6302,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3127 63),(R Z6992 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z716,(R Z4636 u112 112),Z7717,Z716⟩,⟨Z1496,Z5486,Z1496,Z1496⟩,⟨(R u38 Z2368 38),Z6580,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7114,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z950,Z4811,(R Z7831 u116 116),Z950⟩,⟨Z1825,(R Z5858 u112 112),Z1825,Z1825⟩,⟨(R u113 Z2633 113),(R Z6760 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3619,Z7223,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3984,Z7412,(R Z165 u12 12)⟩,⟨(R u24 Z1135 24),Z5214,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2050,Z6148,Z2050,Z2050⟩,⟨(R u26 Z2984 26),(R Z6897 u70 70),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4300 u112 112),Z7643,(R u76 Z498 76)⟩,⟨Z1341,Z5362,Z1341,Z1341⟩,⟨(R u108 Z2217 108),Z6412,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3198,(R (R Z7014 u70 70) u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z745 79),Z4700,Z7744,(R u79 Z745 79)⟩,⟨(R u32 Z1516 32),Z5508,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6670,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3351,(R Z7135 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u24 Z977 24),(R Z4867 u100 100),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1920 u102 102),(R Z5972 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2705 49),(R Z6807 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3680,(R Z7245 u116 116),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3738,Z7272,(R u65 Z19 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),Z5068,(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R u38 Z1942 38),(R Z6034 u70 70),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2834 127),(R Z6832 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4142,(R Z7487 u116 116),(R u15 Z320 15)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5274 u100 100),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2121,Z6212,Z2121,Z2121⟩,⟨(R u127 Z3049 127),(R Z6921 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z4432 u100 100),(R Z7675 u116 116),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u26 Z1398 26),Z5405,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2330,Z6472,Z2330,Z2330⟩,⟨(R u63 Z3234 63),Z7044,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4776,Z7778,(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5772 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),(R (R Z6724 u68 68) u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,(R Z7168 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3795,Z7321,(R u1 Z38 1)⟩,⟨Z1076,Z5135,Z1076,Z1076⟩,⟨Z2015,(R Z6076 u70 70),Z2015,Z2015⟩,⟨(R u24 Z2877 24),(R (R Z6854 u68 68) u118 118),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z375,Z4208,Z7590,Z375⟩,⟨(R Z1282 u90 90),(R Z5307 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2156,Z6260,Z2156,Z2156⟩,⟨(R Z3096 u44 44),(R Z6975 u70 70),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z671,(R Z4560 u100 100),Z7699,Z671⟩,⟨(R Z1468 u31 31),(R Z5450 u112 112),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u38 Z2356 38),Z6542,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3259 127),Z7099,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z911 u90 90),Z4796,Z7814,(R Z911 u90 90)⟩,⟨Z1783,(R Z5833 u112 112),Z1783,Z1783⟩,⟨(R u49 Z2550 49),(R (R Z6745 u68 68) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3578,Z7190,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R Z7360 u118 118),(R u1 Z92 1)⟩,⟨Z1095,Z5196,Z1095,Z1095⟩,⟨Z2038,Z6122,Z2038,Z2038⟩,⟨(R u113 Z2947 113),(R (R Z6883 u68 68) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4264,(R Z7616 u118 118),(R u65 Z447 65)⟩,⟨(R u26 Z1300 26),Z5340,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u108 Z2177 108),Z6312,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3151 127),(R (R Z6998 u70 70) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z721 u70 70),Z4652,(R Z7728 u118 118),(R Z721 u70 70)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5492,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨Z2393,(R Z6596 u118 118),Z2393,Z2393⟩,⟨(R u127 Z3291 127),Z7118,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z960,Z4835,(R Z7841 u116 116),Z960⟩,⟨Z1834,(R Z5870 u112 112),Z1834,Z1834⟩,⟨Z2654,(R Z6767 u68 68),Z2654,Z2654⟩,⟨Z3635,Z7227,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3997,(R Z7432 u118 118),(R u1 Z201 1)⟩,⟨Z1171,Z5219,Z1171,Z1171⟩,⟨(R (R Z2079 u100 100) u102 102),Z6168,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2997,(R Z6901 u70 70),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z531 15),Z4304,Z7648,(R u15 Z531 15)⟩,⟨(R Z1364 u31 31),(R (R Z5378 u100 100) u112 112),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2241,Z6426,Z2241,Z2241⟩,⟨Z3203,(R (R Z7019 u70 70) u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z749 79),(R Z4716 u112 112),Z7748,(R u79 Z749 79)⟩,⟨Z1536,(R Z5615 u100 100),Z1536,Z1536⟩,⟨(R Z2477 u44 44),(R Z6696 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3372,Z7141,Z3372,Z3372⟩⟩,⟨⟨(R u24 Z981 24),Z4886,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z1926 38),(R Z5984 u68 68),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2738 113),(R Z6812 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3686,Z7249,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,Z7277,(R u65 Z23 65)⟩,⟨Z1051,Z5072,Z1051,Z1051⟩,⟨(R u38 Z1946 38),(R Z6042 u70 70),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u127 Z2846 127),(R Z6838 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4164,Z7569,(R u79 Z335 79)⟩,⟨(R u24 Z1198 24),(R Z5288 u112 112),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2131,(R Z6226 u118 118),Z2131,Z2131⟩,⟨(R u127 Z3057 127),(R Z6934 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4452,Z7684,(R u15 Z622 15)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5409,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2343,Z6492,Z2343,Z2343⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7049,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4780 u112 112),Z7793,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5779 u100 100) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),(R (R Z6730 u68 68) u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3506,(R Z7172 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3811,Z7333,(R u1 Z42 1)⟩,⟨(R u24 Z1080 24),(R Z5155 u100 100),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2025,(R (R Z6092 u70 70) u116 116),Z2025,Z2025⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z6862 u68 68),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4228,Z7597,(R (R Z403 u70 70) u88 88)⟩,⟨Z1287,Z5311,Z1287,Z1287⟩,⟨(R u108 Z2163 108),Z6278,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3107 108),(R Z6981 u70 70),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z695,(R Z4572 u100 100),Z7705,Z695⟩,⟨Z1479,(R Z5467 u100 100),Z1479,Z1479⟩,⟨Z2360,Z6556,Z2360,Z2360⟩,⟨(R u127 Z3263 127),(R Z7105 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z915 u90 90),Z4801,Z7819,(R Z915 u90 90)⟩,⟨(R Z1813 u100 100),Z5844,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2577 113),(R Z6749 u68 68),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3593,(R Z7200 u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R Z7375 u118 118),(R u65 Z128 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5202,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u38 Z2042 38),Z6132,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u113 Z2956 113),(R Z6888 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z455,Z4282,(R Z7628 u118 118),Z455⟩,⟨(R u26 Z1304 26),Z5347,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2181,(R Z6342 u118 118),Z2181,Z2181⟩,⟨(R u127 Z3163 127),(R Z7005 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4668,Z7733,(R u15 Z728 15)⟩,⟨(R u26 Z1506 26),(R Z5499 u112 112),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6622 u118 118),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3318,Z7122,Z3318,Z3318⟩⟩,⟨⟨Z967,Z4846,(R Z7851 u118 118),Z967⟩,⟨(R u38 Z1873 38),(R (R Z5956 u68 68) u70 70),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2667,(R (R Z6776 u68 68) u116 116),Z2667,Z2667⟩,⟨Z3642,Z7232,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4020,(R Z7442 u118 118),(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),(R Z5243 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2083,Z6176,Z2083,Z2083⟩,⟨Z3008,(R Z6906 u70 70),Z3008,Z3008⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4312,Z7653,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1370,Z5390,Z1370,Z1370⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6442 u118 118),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3215,(R Z7026 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z753 79),Z4732,Z7753,(R u79 Z753 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5639 u112 112),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2514 49),(R Z6706 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3420,Z7145,Z3420,Z3420⟩⟩,⟨⟨Z985,Z4895,Z985,Z985⟩,⟨(R u38 Z1930 38),(R Z5994 u68 68),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2745 113),(R Z6819 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3704,Z7256,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,Z7282,(R u65 Z28 65)⟩,⟨Z1058,Z5081,Z1058,Z1058⟩,⟨Z1999,(R Z6056 u70 70),Z1999,Z1999⟩,⟨(R u127 Z2852 127),(R Z6842 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4180,Z7577,(R u79 Z344 79)⟩,⟨(R u24 Z1205 24),Z5296,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2136,Z6234,Z2136,Z2136⟩,⟨Z3068,(R Z6959 u70 70),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z647 79),Z4468,Z7688,(R u79 Z647 79)⟩,⟨(R u76 Z1428 76),(R Z5413 u112 112),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2348,Z6504,Z2348,Z2348⟩,⟨(R u127 Z3251 127),(R Z7065 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4784,Z7797,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1758,(R (R Z5785 u100 100) u112 112),Z1758,Z1758⟩,⟨Z2541,(R Z6735 u68 68),Z2541,Z2541⟩,⟨Z3525,Z7177,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3847,Z7345,(R u65 Z69 65)⟩,⟨(R u24 Z1087 24),Z5175,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2030,(R Z6100 u70 70),Z2030,Z2030⟩,⟨Z2912,(R (R Z6867 u68 68) u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),Z4244,Z7604,(R u1 Z414 1)⟩,⟨(R u26 Z1292 26),(R Z5317 u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2167,(R Z6288 u118 118),Z2167,Z2167⟩,⟨(R u108 Z3116 108),(R Z6988 u70 70),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z707,(R Z4588 u100 100),(R Z7710 u118 118),Z707⟩,⟨Z1490,(R Z5472 u100 100),Z1490,Z1490⟩,⟨Z2364,(R Z6564 u118 118),Z2364,Z2364⟩,⟨(R u63 Z3267 63),Z7109,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z940,Z4807,(R Z7827 u116 116),Z940⟩,⟨Z1819,(R Z5849 u112 112),Z1819,Z1819⟩,⟨(R u49 Z2597 49),(R Z6754 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3614,Z7218,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z148,Z3885,(R Z7392 u116 116),Z148⟩,⟨Z1129,Z5206,Z1129,Z1129⟩,⟨(R u38 Z2046 38),Z6139,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u26 Z2972 26),(R Z6892 u70 70),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R Z481 u12 12),Z4292,(R Z7632 u118 118),(R Z481 u12 12)⟩,⟨(R u26 Z1308 26),Z5351,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2203,Z6402,Z2203,Z2203⟩,⟨Z3184,(R Z7009 u70 70),Z3184,Z3184⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4684,(R Z7739 u118 118),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z5504 u112 112),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6648 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,Z7128,Z3324,Z3324⟩⟩,⟨⟨Z972,(R Z4863 u100 100),Z972,Z972⟩,⟨Z1897,(R Z5964 u68 68),Z1897,Z1897⟩,⟨Z2671,(R Z6784 u68 68),Z2671,Z2671⟩,⟨Z3651,Z7237,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u38 Z251 38),(R Z4036 u112 112),(R Z7450 u116 116),(R u38 Z251 38)⟩,⟨(R u24 Z1185 24),(R Z5254 u112 112),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2096,Z6192,Z2096,Z2096⟩,⟨(R Z3015 u90 90),(R Z6910 u70 70),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z556 79),Z4340,Z7659,(R u79 Z556 79)⟩,⟨Z1382,Z5395,Z1382,Z1382⟩,⟨Z2301,Z6452,Z2301,Z2301⟩,⟨(R Z3224 u118 118),(R (R (R Z7034 u70 70) u116 116) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z758,(R Z4758 u100 100),(R Z7764 u118 118),Z758⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5669 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2525 113),(R (R Z6714 u68 68) u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3460,Z7151,Z3460,Z3460⟩⟩,⟨⟨(R u24 Z989 24),Z4901,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u38 Z1934 38),(R Z6008 u68 68),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2769 38),(R Z6823 u68 68),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3713,(R Z7262 u116 116),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3722,(R Z7269 u116 116),(R u1 Z9 1)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z5061,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R u38 Z1939 38),(R Z6028 u68 68),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z2814 63),(R Z6829 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z268,Z4128,(R Z7477 u118 118),Z268⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z5271 u100 100),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2109,Z6202,Z2109,Z2109⟩,⟨(R u63 Z3025 63),(R Z6916 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z603 76),Z4360,(R Z7670 u116 116),(R u76 Z603 76)⟩,⟨Z1393,Z5401,Z1393,Z1393⟩,⟨Z2326,Z6462,Z2326,Z2326⟩,⟨(R Z3229 u118 118),Z7041,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z767 15),Z4769,Z7769,(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5764 u100 100) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),(R (R Z6721 u68 68) u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3491,(R Z7160 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3774,(R Z7291 u116 116),Z35⟩,⟨Z1072,Z5099,Z1072,Z1072⟩,⟨Z2007,(R Z6068 u70 70),Z2007,Z2007⟩,⟨Z2871,(R Z6848 u68 68),Z2871,Z2871⟩⟩,⟨⟨Z366,Z4196,Z7587,Z366⟩,⟨Z1274,Z5304,Z1274,Z1274⟩,⟨Z2146,Z6250,Z2146,Z2146⟩,⟨(R Z3092 u44 44),(R Z6971 u70 70),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),Z4504,(R Z7694 u116 116),(R u79 Z659 79)⟩,⟨Z1447,(R Z5439 u112 112),Z1447,Z1447⟩,⟨(R u38 Z2353 38),Z6536,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3256 127),Z7096,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z903,Z4792,Z7807,Z903⟩,⟨(R Z1763 u102 102),(R Z5824 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2546 49),(R Z6741 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3566,(R Z7185 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3863,Z7354,(R u1 Z89 1)⟩,⟨(R u24 Z1092 24),Z5190,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2035,Z6110,Z2035,Z2035⟩,⟨(R u113 Z2940 113),(R Z6880 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4254,Z7611,(R u65 Z440 65)⟩,⟨(R u26 Z1297 26),Z5324,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u108 Z2174 108),Z6304,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3128 63),(R Z6993 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z718 u70 70),Z4640,(R Z7720 u116 116),(R Z718 u70 70)⟩,⟨Z1497,Z5488,Z1497,Z1497⟩,⟨Z2380,Z6586,Z2380,Z2380⟩,⟨(R u63 Z3272 63),(R Z7115 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z951,Z4812,(R Z7832 u118 118),Z951⟩,⟨Z1828,(R Z5865 u112 112),Z1828,Z1828⟩,⟨(R u113 Z2634 113),(R (R Z6761 u68 68) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3620,(R Z7224 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3986,Z7413,(R Z167 u12 12)⟩,⟨(R Z1155 u31 31),Z5215,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2066,Z6156,Z2066,Z2066⟩,⟨Z2986,(R (R Z6898 u70 70) u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z500 76),Z4301,Z7644,(R u76 Z500 76)⟩,⟨Z1343,(R Z5374 u100 100),Z1343,Z1343⟩,⟨(R u108 Z2223 108),Z6414,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3200,(R Z7015 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z746 79),Z4704,(R Z7745 u116 116),(R u79 Z746 79)⟩,⟨(R u26 Z1519 26),(R Z5594 u112 112),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6672,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3352,Z7136,Z3352,Z3352⟩⟩,⟨⟨Z978,Z4876,Z978,Z978⟩,⟨(R Z1922 u102 102),(R Z5978 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2706 49),(R Z6808 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3682,(R Z7246 u118 118),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,Z7274,(R u65 Z20 65)⟩,⟨Z1023,(R Z5069 u112 112),Z1023,Z1023⟩,⟨(R u38 Z1943 38),(R Z6036 u70 70),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2837 127),(R Z6835 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4144,(R Z7488 u118 118),(R u79 Z328 79)⟩,⟨(R u24 Z1194 24),(R Z5275 u100 100),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2122,Z6218,Z2122,Z2122⟩,⟨(R u127 Z3050 127),(R (R Z6929 u70 70) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4440,Z7677,(R u76 (R Z612 u68 68) 76)⟩,⟨(R u32 Z1399 32),Z5406,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2331,(R Z6486 u118 118),Z2331,Z2331⟩,⟨(R u63 Z3237 63),Z7045,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4777,(R Z7779 u116 116),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5773 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z6727 u68 68) u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3500,Z7169,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,Z7322,(R u1 Z39 1)⟩,⟨(R u24 Z1077 24),Z5137,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2016,(R Z6080 u70 70),Z2016,Z2016⟩,⟨(R u24 Z2878 24),(R Z6855 u68 68),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),(R Z4216 u100 100),(R Z7594 u116 116),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,⟨(R Z1283 u90 90),(R Z5308 u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2157 u44 44),Z6264,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3097 u44 44),(R Z6978 u70 70),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z688,(R Z4561 u100 100),(R Z7702 u116 116),Z688⟩,⟨(R Z1469 u31 31),Z5451,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u38 Z2357 38),Z6544,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3260 127),Z7100,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z912 u90 90),Z4797,(R (R Z7815 u116 116) u118 118),(R Z912 u90 90)⟩,⟨Z1788,Z5835,Z1788,Z1788⟩,⟨(R u49 Z2551 49),(R (R Z6746 u68 68) u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3579,Z7191,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,Z7361,(R u1 Z104 1)⟩,⟨Z1096,(R Z5198 u100 100),Z1096,Z1096⟩,⟨Z2039,Z6124,Z2039,Z2039⟩,⟨(R u113 Z2952 113),(R Z6884 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4266,Z7617,(R u65 Z449 65)⟩,⟨(R u26 Z1301 26),(R Z5342 u100 100),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u108 Z2178 108),Z6314,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3152 127),(R (R Z6999 u70 70) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z722 u70 70),Z4656,(R (R Z7730 u116 116) u118 118),(R Z722 u70 70)⟩,⟨(R u32 Z1502 32),Z5493,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6600,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3292 127),Z7119,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z964,Z4836,(R Z7842 u118 118),Z964⟩,⟨Z1837,Z5872,Z1837,Z1837⟩,⟨Z2656,(R Z6769 u68 68),Z2656,Z2656⟩,⟨Z3637,Z7228,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4000,Z7434,(R u1 Z213 1)⟩,⟨Z1174,Z5220,Z1174,Z1174⟩,⟨(R (R Z2080 u102 102) u112 112),Z6170,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3002,(R Z6902 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4306,(R Z7649 u116 116),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1366 u31 31),(R Z5379 u100 100),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u108 Z2271 108),Z6428,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3209,(R (R Z7020 u70 70) u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z750 79),(R Z4720 u112 112),Z7750,(R u79 Z750 79)⟩,⟨Z1546,(R Z5628 u112 112),Z1546,Z1546⟩,⟨Z2478,Z6700,Z2478,Z2478⟩,⟨Z3378,(R Z7142 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u24 Z982 24),Z4887,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u38 Z1927 38),(R Z5988 u68 68),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2739 113),(R Z6814 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3697,Z7250,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,Z7279,(R u65 Z24 65)⟩,⟨Z1052,Z5073,Z1052,Z1052⟩,⟨Z1977,(R Z6044 u70 70),Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R Z6839 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4168,Z7571,(R u79 Z340 79)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5292,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2133,(R Z6228 u118 118),Z2133,Z2133⟩,⟨(R u127 Z3061 127),(R Z6935 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4456 u112 112),(R (R Z7685 u116 116) u118 118),(R u15 Z634 15)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5410,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2344,Z6494,Z2344,Z2344⟩,⟨(R u127 Z3248 127),(R Z7050 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4781,(R (R Z7794 u116 116) u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1712,(R Z5780 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2538 113),(R Z6731 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3517,Z7173,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R Z7340 u116 116),(R u1 Z43 1)⟩,⟨Z1082,(R Z5156 u100 100),Z1082,Z1082⟩,⟨Z2027,(R (R Z6094 u70 70) u118 118),Z2027,Z2027⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6863 u68 68),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z4232,Z7599,(R (R Z404 u68 68) u88 88)⟩,⟨(R u26 Z1289 26),Z5312,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 Z2164 108),Z6280,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u108 Z3109 108),(R Z6982 u70 70),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z697,(R (R Z4576 u100 100) u112 112),Z7706,Z697⟩,⟨Z1480,(R (R Z5469 u100 100) u112 112),Z1480,Z1480⟩,⟨Z2361,(R Z6558 u116 116),Z2361,Z2361⟩,⟨Z3264,Z7106,Z3264,Z3264⟩⟩,⟨⟨Z917,(R Z4803 u100 100),(R Z7820 u116 116),Z917⟩,⟨(R Z1814 u100 100),Z5846,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2593 u116 116) u118 118),(R Z6751 u68 68),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3595,Z7215,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,Z7376,(R u65 Z129 65)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),Z5203,(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨(R u38 Z2043 38),Z6134,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u113 Z2958 113),(R Z6889 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z459,Z4284,Z7629,Z459⟩,⟨(R u26 Z1305 26),(R Z5348 u112 112),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2182,(R Z6344 u118 118),Z2182,Z2182⟩,⟨(R u127 Z3165 127),(R (R Z7006 u70 70) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4672,Z7734,(R u15 Z731 15)⟩,⟨(R u26 Z1507 26),Z5500,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6624 u118 118),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3319,(R Z7125 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z969,(R Z4860 u100 100),(R (R Z7852 u116 116) u118 118),Z969⟩,⟨(R u38 Z1874 38),(R Z5958 u68 68),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2668,(R (R Z6777 u68 68) u118 118),Z2668,Z2668⟩,⟨Z3644,Z7234,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4024,Z7443,(R u65 Z238 65)⟩,⟨(R Z1180 u88 88),Z5244,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2084,Z6182,Z2084,Z2084⟩,⟨Z3012,(R Z6907 u70 70),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z550 79),Z4320,Z7654,(R u79 Z550 79)⟩,⟨Z1371,Z5391,Z1371,Z1371⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z6444 u118 118),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨Z3216,(R (R Z7031 u70 70) u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z754 79),Z4751,(R Z7756 u116 116),(R u79 Z754 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5643 u112 112),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2515 49),(R Z6710 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,Z7148,Z3452,Z3452⟩⟩,⟨⟨Z986,(R Z4898 u112 112),Z986,Z986⟩,⟨(R u38 Z1931 38),(R Z5996 u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2756 38),(R Z6820 u68 68),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3706,Z7257,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,(R Z7287 u116 116),(R u65 Z29 65)⟩,⟨Z1063,(R Z5084 u112 112),Z1063,Z1063⟩,⟨Z2001,(R Z6060 u70 70),Z2001,Z2001⟩,⟨Z2855,(R Z6844 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z346 79),Z4184,Z7578,(R u79 Z346 79)⟩,⟨Z1235,Z5297,Z1235,Z1235⟩,⟨Z2142,Z6242,Z2142,Z2142⟩,⟨Z3071,(R Z6962 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z648 79),(R Z4476 u100 100),Z7689,(R u79 Z648 79)⟩,⟨Z1429,(R Z5414 u112 112),Z1429,Z1429⟩,⟨Z2349,Z6512,Z2349,Z2349⟩,⟨(R u127 Z3252 127),(R Z7066 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4786,Z7799,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5786 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2542 49),(R Z6736 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3536,Z7178,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,Z7346,(R u65 Z70 65)⟩,⟨(R u24 Z1088 24),Z5177,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u38 Z2031 38),Z6102,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u49 Z2920 49),(R Z6868 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4246,Z7606,(R u1 Z415 1)⟩,⟨(R u26 Z1293 26),Z5319,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2168,Z6290,Z2168,Z2168⟩,⟨(R Z3119 u116 116),(R (R Z6989 u70 70) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z709,Z4624,Z7711,Z709⟩,⟨Z1493,Z5481,Z1493,Z1493⟩,⟨(R u38 Z2365 38),Z6566,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7110,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z941,Z4808,(R Z7828 u118 118),Z941⟩,⟨Z1821,Z5850,Z1821,Z1821⟩,⟨(R u49 Z2598 49),(R Z6755 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3615,Z7219,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3886,(R (R Z7395 u116 116) u118 118),(R Z162 u12 12)⟩,⟨(R u24 Z1130 24),Z5207,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2047,Z6140,Z2047,Z2047⟩,⟨Z2977,(R Z6893 u70 70),Z2977,Z2977⟩⟩,⟨⟨(R u76 Z486 76),Z4294,Z7633,(R u76 Z486 76)⟩,⟨(R u26 Z1310 26),(R Z5359 u112 112),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2210 u44 44),Z6404,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3194,(R Z7010 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z742 79),Z4688,Z7740,(R u79 Z742 79)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z5505 u112 112),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6650,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,Z7129,Z3325,Z3325⟩⟩,⟨⟨Z973,(R (R Z4864 u100 100) u112 112),Z973,Z973⟩,⟨Z1911,(R Z5966 u68 68),Z1911,Z1911⟩,⟨Z2673,(R (R Z6790 u68 68) u116 116),Z2673,Z2673⟩,⟨Z3656,Z7238,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u38 Z256 38),Z4040,(R Z7458 u116 116),(R u38 Z256 38)⟩,⟨(R u24 Z1186 24),Z5255,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2104,Z6194,Z2104,Z2104⟩,⟨(R Z3016 u90 90),(R Z6911 u70 70),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z557 79),Z4344,(R Z7665 u118 118),(R u79 Z557 79)⟩,⟨Z1388,Z5396,Z1388,Z1388⟩,⟨Z2302,Z6454,Z2302,Z2302⟩,⟨(R Z3225 u118 118),(R (R Z7035 u70 70) u116 116),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4764 u112 112),Z7765,(R u15 Z760 15)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5671 u100 100),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u113 Z2526 113),(R (R Z6715 u68 68) u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3463,Z7154,Z3463,Z3463⟩⟩,⟨⟨Z990,Z4902,Z990,Z990⟩,⟨(R u38 Z1935 38),(R Z6016 u68 68),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u38 Z2772 38),(R Z6825 u68 68),(R u38 Z2772 38),(R u38 Z2772 38)⟩,⟨Z3716,(R Z7263 u118 118),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R Z7270 u118 118),(R u1 Z12 1)⟩,⟨(R (R Z1020 u68 68) u116 116),(R Z5063 u100 100),(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨(R u38 Z1940 38),(R Z6030 u70 70),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z2815 63),(R Z6830 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z4132,(R Z7484 u118 118),Z300⟩,⟨(R u32 (R u24 Z1191 24) 32),(R Z5272 u100 100),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2110,Z6204,Z2110,Z2110⟩,⟨(R u63 Z3037 63),(R Z6919 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4364,(R Z7671 u118 118),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1394,Z5402,Z1394,Z1394⟩,⟨Z2327,Z6464,Z2327,Z2327⟩,⟨(R u63 Z3232 63),Z7042,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4772,(R Z7773 u116 116),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5765 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),(R (R Z6722 u68 68) u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,(R Z7161 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R Z7292 u118 118),(R u1 Z36 1)⟩,⟨Z1074,Z5101,Z1074,Z1074⟩,⟨Z2009,(R Z6070 u70 70),Z2009,Z2009⟩,⟨(R u24 Z2872 24),(R Z6849 u68 68),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u24 Z369 24),Z4202,Z7588,(R u24 Z369 24)⟩,⟨Z1277,Z5305,Z1277,Z1277⟩,⟨Z2154,Z6254,Z2154,Z2154⟩,⟨(R Z3094 u44 44),(R Z6972 u70 70),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),Z4508,(R Z7695 u118 118),(R u79 Z660 79)⟩,⟨Z1452,Z5440,Z1452,Z1452⟩,⟨Z2354,Z6538,Z2354,Z2354⟩,⟨(R u127 Z3257 127),Z7097,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z906,Z4793,(R Z7812 u116 116),Z906⟩,⟨Z1765,(R Z5828 u112 112),Z1765,Z1765⟩,⟨(R u49 Z2547 49),(R Z6742 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3572,(R Z7186 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3864,Z7355,(R u1 Z90 1)⟩,⟨Z1093,Z5193,Z1093,Z1093⟩,⟨Z2036,Z6118,Z2036,Z2036⟩,⟨(R u113 Z2943 113),(R (R (R Z6881 u68 68) u116 116) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4256,Z7612,(R u65 Z441 65)⟩,⟨(R u26 Z1298 26),Z5325,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u108 Z2175 108),Z6308,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3138 63),(R Z6994 u70 70),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4644,Z7722,(R Z719 u70 70)⟩,⟨Z1499,(R Z5490 u112 112),Z1499,Z1499⟩,⟨Z2381,Z6588,Z2381,Z2381⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7116 u118 118),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z952,(R Z4828 u100 100),(R Z7838 u118 118),Z952⟩,⟨Z1830,Z5867,Z1830,Z1830⟩,⟨(R u113 Z2635 113),(R (R Z6762 u68 68) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3632,(R Z7225 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z194,Z3988,Z7423,Z194⟩,⟨Z1167,Z5216,Z1167,Z1167⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z6158 u116 116),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z2992,(R (R Z6899 u70 70) u118 118),Z2992,Z2992⟩⟩,⟨⟨(R Z510 u90 90),Z4302,Z7645,(R Z510 u90 90)⟩,⟨Z1355,(R Z5375 u100 100),Z1355,Z1355⟩,⟨(R u108 Z2224 108),Z6416,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3201,(R Z7016 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z747 79),Z4708,(R Z7746 u118 118),(R u79 Z747 79)⟩,⟨Z1534,(R (R Z5613 u100 100) u112 112),Z1534,Z1534⟩,⟨(R Z2475 u44 44),(R Z6690 u116 116),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3357,Z7137,Z3357,Z3357⟩⟩,⟨⟨Z979,(R Z4879 u112 112),Z979,Z979⟩,⟨Z1923,(R Z5980 u68 68),Z1923,Z1923⟩,⟨(R u49 Z2707 49),(R Z6809 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3683,Z7247,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R Z7275 u116 116),(R u65 Z21 65)⟩,⟨Z1046,Z5070,Z1046,Z1046⟩,⟨(R u38 Z1944 38),(R Z6038 u70 70),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2840 127),(R (R Z6836 u68 68) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4152 u100 100),Z7567,(R u79 Z331 79)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5276 u100 100),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2125,Z6220,Z2125,Z2125⟩,⟨(R u127 Z3051 127),(R (R Z6930 u70 70) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z618,Z4444,(R Z7682 u116 116),Z618⟩,⟨(R u32 Z1401 32),Z5407,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2339,(R Z6488 u118 118),Z2339,Z2339⟩,⟨(R u63 Z3238 63),Z7046,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4778,(R Z7780 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5775 u100 100) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),(R (R (R Z6728 u68 68) u70 70) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3501,(R (R Z7170 u116 116) u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R Z7330 u118 118),(R u1 Z40 1)⟩,⟨(R u24 Z1078 24),(R (R Z5153 u100 100) u112 112),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2019,(R Z6088 u70 70),Z2019,Z2019⟩,⟨(R (R Z2906 u116 116) u118 118),(R (R Z6860 u68 68) u116 116),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R (R Z401 u68 68) u70 70),Z4224,(R Z7595 u118 118),(R (R Z401 u68 68) u70 70)⟩,⟨(R Z1285 u90 90),(R Z5309 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2158 u44 44),Z6268,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u108 Z3100 108),(R (R Z6979 u70 70) u116 116),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z689,(R Z4564 u100 100),(R Z7703 u118 118),Z689⟩,⟨(R Z1470 u31 31),(R Z5465 u100 100),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2358,Z6546,Z2358,Z2358⟩,⟨(R u127 Z3261 127),Z7103,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z913,Z4798,(R Z7816 u116 116),Z913⟩,⟨Z1789,Z5840,Z1789,Z1789⟩,⟨(R u113 Z2575 113),(R Z6747 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3589,Z7193,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R Z7367 u116 116),(R u65 Z126 65)⟩,⟨Z1107,Z5200,Z1107,Z1107⟩,⟨Z2040,Z6128,Z2040,Z2040⟩,⟨(R u113 Z2953 113),(R Z6885 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4274 u100 100),(R Z7620 u116 116),(R u65 Z450 65)⟩,⟨(R u26 Z1302 26),Z5344,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2179,Z6336,Z2179,Z2179⟩,⟨(R u127 Z3153 127),(R Z7000 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z723 u70 70),(R Z4660 u112 112),(R Z7731 u116 116),(R Z723 u70 70)⟩,⟨(R u32 Z1503 32),(R Z5495 u112 112),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6616,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3295 127),Z7120,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z965,(R Z4839 u100 100),(R (R Z7849 u116 116) u118 118),Z965⟩,⟨(R Z1843 u44 44),Z5891,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2664,(R Z6772 u68 68),Z2664,Z2664⟩,⟨Z3639,Z7230,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4004,Z7436,(R u65 Z232 65)⟩,⟨(R Z1176 u88 88),Z5221,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6172,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3003,(R Z6904 u70 70),Z3003,Z3003⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4308,(R Z7650 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1367 u31 31),(R Z5380 u100 100),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6436,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3210,(R Z7021 u70 70),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z751 79),Z4724,(R Z7751 u116 116),(R u79 Z751 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5635,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R Z2479 u44 44),(R (R Z6702 u116 116) u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3397,(R Z7143 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u24 Z983 24),Z4888,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u38 Z1928 38),(R Z5990 u68 68),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2743 113),(R (R Z6815 u68 68) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3699,(R Z7254 u116 116),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R Z7280 u116 116),(R u65 Z25 65)⟩,⟨Z1053,Z5075,Z1053,Z1053⟩,⟨Z1978,(R Z6050 u70 70),Z1978,Z1978⟩,⟨(R u127 Z2849 127),(R Z6840 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4172,(R Z7575 u116 116),(R u79 Z341 79)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5294 u112 112),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2134,Z6230,Z2134,Z2134⟩,⟨(R u127 Z3062 127),(R (R Z6944 u70 70) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4460,(R Z7686 u116 116),(R u79 Z645 79)⟩,⟨(R u26 Z1409 26),Z5411,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2345,Z6496,Z2345,Z2345⟩,⟨(R u127 Z3249 127),(R Z7051 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4782,(R Z7795 u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1723 38),(R (R Z5783 u100 100) u112 112),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2539 113),(R Z6732 u68 68),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3519,Z7175,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R Z7341 u118 118),(R u1 Z44 1)⟩,⟨Z1083,Z5173,Z1083,Z1083⟩,⟨Z2028,(R (R Z6096 u70 70) u118 118),Z2028,Z2028⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6865 u68 68),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u70 70) u88 88),Z4236,Z7601,(R (R (R Z405 u68 68) u70 70) u88 88)⟩,⟨(R u26 Z1290 26),Z5314,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 Z2165 108),(R Z6282 u116 116),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3110,(R Z6984 u70 70),Z3110,Z3110⟩⟩,⟨⟨Z703,(R Z4580 u100 100),Z7708,Z703⟩,⟨Z1481,(R Z5470 u100 100),Z1481,Z1481⟩,⟨(R u38 Z2362 38),(R Z6560 u116 116),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3265 63),Z7107,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z922,Z4805,(R Z7821 u118 118),Z922⟩,⟨(R Z1815 u100 100),(R Z5847 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2594,(R Z6752 u68 68),Z2594,Z2594⟩,⟨Z3596,Z7216,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R Z7380 u116 116),(R u65 Z130 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R Z5204 u112 112),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨(R u38 Z2044 38),Z6136,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2961,(R Z6890 u70 70),Z2961,Z2961⟩⟩,⟨⟨(R u26 Z469 26),Z4288,(R (R Z7630 u116 116) u118 118),(R u26 Z469 26)⟩,⟨(R u26 Z1306 26),Z5349,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2187,Z6346,Z2187,Z2187⟩,⟨(R u127 Z3166 127),(R (R Z7007 u70 70) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4676,Z7737,(R u15 Z732 15)⟩,⟨Z1510,Z5501,Z1510,Z1510⟩,⟨Z2401,Z6628,Z2401,Z2401⟩,⟨Z3320,(R Z7126 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z970,(R Z4861 u100 100),Z970,Z970⟩,⟨(R u38 Z1879 38),(R Z5960 u68 68),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2669,(R Z6778 u68 68),Z2669,Z2669⟩,⟨Z3647,(R Z7235 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4028,Z7444,(R u65 Z239 65)⟩,⟨(R u24 Z1183 24),Z5245,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2086,Z6184,Z2086,Z2086⟩,⟨(R Z3013 u90 90),(R Z6908 u70 70),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z551 79),Z4324,Z7656,(R u79 Z551 79)⟩,⟨Z1376,(R Z5393 u112 112),Z1376,Z1376⟩,⟨Z2295,Z6446,Z2295,Z2295⟩,⟨Z3219,(R (R Z7032 u70 70) u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z755 79),Z4752,(R Z7757 u118 118),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5648 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6712 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3456,(R Z7149 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u24 Z987 24),(R Z4899 u112 112),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u38 Z1932 38),(R Z6000 u68 68),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 Z2761 38),(R Z6821 u68 68),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3708,Z7258,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3765,(R Z7288 u118 118),(R u65 Z30 65)⟩,⟨Z1064,Z5085,Z1064,Z1064⟩,⟨Z2002,(R Z6062 u70 70),Z2002,Z2002⟩,⟨Z2859,(R (R Z6845 u68 68) u116 116),Z2859,Z2859⟩⟩,⟨⟨Z349,Z4188,Z7581,Z349⟩,⟨(R u26 Z1236 26),(R Z5299 u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2143,Z6244,Z2143,Z2143⟩,⟨Z3073,(R (R Z6968 u70 70) u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z656 79),Z4484,Z7690,(R u79 Z656 79)⟩,⟨(R u76 Z1430 76),Z5415,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u38 Z2350 38),(R Z6528 u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3253 127),(R Z7079 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z864,Z4787,(R Z7801 u118 118),Z864⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5787 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2543 49),(R Z6737 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3546,Z7180,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R Z7351 u118 118),(R u65 Z71 65)⟩,⟨(R u24 Z1089 24),(R Z5183 u112 112),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u38 Z2032 38),Z6104,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2921 49),(R (R Z6871 u68 68) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4248,Z7608,(R u1 Z426 1)⟩,⟨(R u26 Z1294 26),Z5320,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2169,Z6292,Z2169,Z2169⟩,⟨Z3124,(R (R Z6990 u70 70) u118 118),Z3124,Z3124⟩⟩,⟨⟨Z710,Z4628,(R Z7715 u116 116),Z710⟩,⟨Z1494,(R Z5484 u112 112),Z1494,Z1494⟩,⟨(R u38 Z2366 38),Z6568,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3269 63),Z7111,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z948,(R Z4809 u112 112),Z7829,Z948⟩,⟨Z1822,Z5851,Z1822,Z1822⟩,⟨(R u49 Z2610 49),(R Z6756 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3616,Z7220,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3980,(R Z7396 u116 116),(R Z163 u12 12)⟩,⟨(R u24 Z1132 24),Z5210,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2048,Z6142,Z2048,Z2048⟩,⟨(R u26 Z2978 26),(R Z6894 u70 70),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u76 Z489 76),Z4296,(R Z7641 u118 118),(R u76 Z489 76)⟩,⟨(R u26 Z1313 26),Z5360,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2212 u44 44),Z6408,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3195,(R Z7012 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z743 79),Z4692,Z7741,(R u79 Z743 79)⟩,⟨(R u32 Z1514 32),Z5506,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6660,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3327,Z7130,Z3327,Z3327⟩⟩,⟨⟨Z974,(R Z4865 u100 100),Z974,Z974⟩,⟨(R Z1918 u102 102),(R Z5968 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2700,(R (R Z6791 u68 68) u118 118),Z2700,Z2700⟩,⟨Z3661,Z7241,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u38 Z262 38),Z4044,(R Z7459 u118 118),(R u38 Z262 38)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z5256,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2105,Z6196,Z2105,Z2105⟩,⟨(R Z3017 u90 90),(R Z6913 u70 70),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u76 Z594 76),Z4348,Z7666,(R u76 Z594 76)⟩,⟨Z1389,Z5398,Z1389,Z1389⟩,⟨Z2312,Z6456,Z2312,Z2312⟩,⟨Z3226,(R (R Z7036 u70 70) u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4765,(R (R Z7766 u116 116) u118 118),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u32 (R u24 Z1623 24) 32),(R Z5683 u112 112),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R u113 Z2527 113),(R (R Z6718 u68 68) u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,(R Z7155 u116 116),Z3465,Z3465⟩⟩,⟨⟨Z998,Z4903,Z998,Z998⟩,⟨(R u38 Z1936 38),(R (R Z6022 u68 68) u118 118),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u38 Z2773 38),(R (R Z6826 u68 68) u116 116),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3718,Z7264,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3735,Z7271,(R u1 Z18 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z5066,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R u38 Z1941 38),(R Z6032 u70 70),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z2826 63),(R Z6831 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4140,(R (R Z7486 u116 116) u118 118),(R u15 Z309 15)⟩,⟨(R u24 Z1192 24),(R (R Z5273 u100 100) u112 112),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2119,Z6208,Z2119,Z2119⟩,⟨(R u127 Z3045 127),(R Z6920 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4368,Z7672,(R u108 (R u76 Z607 76) 108)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R Z5404 u112 112),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2329,Z6470,Z2329,Z2329⟩,⟨(R u63 Z3233 63),Z7043,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4774 u100 100),Z7776,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5771 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),(R (R Z6723 u68 68) u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,(R Z7167 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,Z7296,(R u1 Z37 1)⟩,⟨Z1075,(R Z5128 u100 100),Z1075,Z1075⟩,⟨Z2010,(R Z6072 u70 70),Z2010,Z2010⟩,⟨(R u24 Z2875 24),(R (R Z6853 u68 68) u116 116),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u24 Z372 24),Z4204,Z7589,(R u24 Z372 24)⟩,⟨Z1280,Z5306,Z1280,Z1280⟩,⟨Z2155,Z6256,Z2155,Z2155⟩,⟨(R Z3095 u44 44),(R Z6974 u70 70),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z669,Z4512,Z7696,Z669⟩,⟨Z1465,Z5441,Z1465,Z1465⟩,⟨Z2355,Z6540,Z2355,Z2355⟩,⟨(R u127 Z3258 127),Z7098,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z909,(R Z4795 u112 112),(R Z7813 u118 118),Z909⟩,⟨Z1770,(R Z5832 u112 112),Z1770,Z1770⟩,⟨(R u49 Z2549 49),(R Z6744 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3575,Z7187,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R Z7359 u116 116),(R u1 Z91 1)⟩,⟨Z1094,Z5195,Z1094,Z1094⟩,⟨Z2037,Z6120,Z2037,Z2037⟩,⟨(R u113 Z2946 113),(R (R Z6882 u68 68) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4262,Z7614,(R u65 Z446 65)⟩,⟨(R u26 Z1299 26),Z5326,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u108 Z2176 108),Z6310,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3140 63),(R Z6997 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z720,Z4648,(R Z7727 u116 116),Z720⟩,⟨Z1500,Z5491,Z1500,Z1500⟩,⟨Z2384,(R Z6594 u118 118),Z2384,Z2384⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7117,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z953,(R Z4834 u112 112),Z7839,Z953⟩,⟨Z1831,(R Z5869 u112 112),Z1831,Z1831⟩,⟨(R u113 Z2636 113),(R Z6763 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3633,Z7226,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3992,Z7424,(R u1 Z200 1)⟩,⟨Z1168,(R Z5218 u112 112),Z1168,Z1168⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z6164 u118 118),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z2994,(R Z6900 u70 70),Z2994,Z2994⟩⟩,⟨⟨Z512,Z4303,Z7646,Z512⟩,⟨(R Z1363 u31 31),(R Z5376 u100 100),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2235,Z6418,Z2235,Z2235⟩,⟨Z3202,(R Z7018 u70 70),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z748 79),(R Z4712 u112 112),Z7747,(R u79 Z748 79)⟩,⟨Z1535,(R Z5614 u100 100),Z1535,Z1535⟩,⟨(R Z2476 u44 44),(R Z6692 u116 116),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3359,Z7138,Z3359,Z3359⟩⟩,⟨⟨Z980,Z4880,Z980,Z980⟩,⟨(R u38 Z1925 38),(R Z5982 u68 68),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2719 49),(R Z6810 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3684,Z7248,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R Z7276 u118 118),(R u65 Z22 65)⟩,⟨Z1048,Z5071,Z1048,Z1048⟩,⟨(R u38 Z1945 38),(R Z6040 u70 70),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u127 Z2841 127),(R (R Z6837 u68 68) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4160,Z7568,(R u79 Z334 79)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5285,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2130,(R Z6222 u116 116),Z2130,Z2130⟩,⟨(R u127 Z3056 127),(R Z6931 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4448,(R Z7683 u118 118),(R u15 Z621 15)⟩,⟨Z1403,(R Z5408 u112 112),Z1403,Z1403⟩,⟨Z2342,Z6490,Z2342,Z2342⟩,⟨(R u63 Z3241 63),Z7047,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4779,Z7781,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5776 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),(R (R (R Z6729 u68 68) u70 70) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3505,(R Z7171 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3810,Z7332,(R u1 Z41 1)⟩,⟨(R u24 Z1079 24),(R Z5154 u100 100),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2024,(R (R Z6090 u70 70) u116 116),Z2024,Z2024⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z6861 u68 68) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u70 70) u88 88),Z4225,Z7596,(R (R (R Z402 u68 68) u70 70) u88 88)⟩,⟨(R Z1286 u90 90),Z5310,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2159 u44 44),Z6272,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3101,(R (R Z6980 u70 70) u118 118),Z3101,Z3101⟩⟩,⟨⟨Z694,(R Z4568 u100 100),Z7704,Z694⟩,⟨Z1478,(R Z5466 u100 100),Z1478,Z1478⟩,⟨(R u38 Z2359 38),Z6548,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3262 127),(R Z7104 u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z914 u90 90),Z4800,(R Z7817 u118 118),(R Z914 u90 90)⟩,⟨(R Z1812 u100 100),(R Z5843 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2576 113),(R Z6748 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3591,(R Z7199 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,Z7369,(R u65 Z127 65)⟩,⟨(R (R Z1123 u70 70) u88 88),Z5201,(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨(R u38 Z2041 38),Z6130,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u113 Z2955 113),(R Z6886 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4276 u100 100),(R Z7627 u116 116),(R u65 Z452 65)⟩,⟨(R u26 Z1303 26),Z5346,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2180,(R Z6338 u116 116),Z2180,Z2180⟩,⟨(R u127 Z3154 127),(R Z7002 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4664,(R Z7732 u118 118),(R u15 Z727 15)⟩,⟨(R u32 Z1504 32),Z5496,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2397 u112 112),(R Z6620 u116 116),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3317,Z7121,Z3317,Z3317⟩⟩,⟨⟨Z966,(R Z4845 u112 112),(R Z7850 u116 116),Z966⟩,⟨Z1871,(R (R Z5954 u68 68) u70 70),Z1871,Z1871⟩,⟨Z2666,(R Z6775 u68 68),Z2666,Z2666⟩,⟨Z3641,Z7231,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4012 u100 100),Z7437,(R u65 Z233 65)⟩,⟨(R Z1177 u88 88),(R Z5237 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6174,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨Z3005,(R Z6905 u70 70),Z3005,Z3005⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4310,Z7651,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1369,(R Z5381 u100 100),Z1369,Z1369⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6438 u116 116),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3213,(R Z7023 u70 70),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z752 79),Z4728,(R Z7752 u118 118),(R u79 Z752 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5636,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2509 49),(R (R Z6704 u116 116) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3412,Z7144,Z3412,Z3412⟩⟩,⟨⟨Z984,Z4891,Z984,Z984⟩,⟨(R u38 Z1929 38),(R Z5992 u68 68),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2744 113),(R Z6817 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3703,(R Z7255 u118 118),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R Z7281 u118 118),(R u65 Z27 65)⟩,⟨Z1057,Z5076,Z1057,Z1057⟩,⟨Z1998,(R Z6052 u70 70),Z1998,Z1998⟩,⟨(R u127 Z2850 127),(R Z6841 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4176 u112 112),(R Z7576 u118 118),(R u79 Z343 79)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5295,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2135,Z6232,Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R Z6945 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4464,(R Z7687 u118 118),(R u79 Z646 79)⟩,⟨(R u32 Z1412 32),(R Z5412 u112 112),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2347,Z6500,Z2347,Z2347⟩,⟨(R u127 Z3250 127),Z7052,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4783,(R Z7796 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1736,(R (R Z5784 u100 100) u112 112),Z1736,Z1736⟩,⟨(R u113 Z2540 113),(R Z6733 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3524,Z7176,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,Z7343,(R u1 Z45 1)⟩,⟨Z1086,(R Z5174 u112 112),Z1086,Z1086⟩,⟨Z2029,(R Z6098 u70 70),Z2029,Z2029⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R Z6866 u68 68) u116 116),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z406,(R Z4240 u112 112),(R Z7602 u116 116),Z406⟩,⟨(R u26 Z1291 26),Z5315,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 Z2166 108),(R Z6286 u118 118),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3113 108),(R Z6985 u70 70),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z704,(R Z4584 u100 100),(R Z7709 u116 116),Z704⟩,⟨Z1482,(R Z5471 u100 100),Z1482,Z1482⟩,⟨(R u38 Z2363 38),(R Z6562 u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3266 63),Z7108,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z939,Z4806,Z7822,Z939⟩,⟨Z1817,(R Z5848 u112 112),Z1817,Z1817⟩,⟨(R u49 Z2596 49),(R Z6753 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3613,Z7217,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3883,(R Z7381 u118 118),(R Z139 u68 68)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),Z5205,(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨(R u38 Z2045 38),Z6138,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2965,(R Z6891 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u26 Z478 26),Z4290,(R Z7631 u116 116),(R u26 Z478 26)⟩,⟨(R u26 Z1307 26),Z5350,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2189,Z6348,Z2189,Z2189⟩,⟨Z3177,(R Z7008 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z735 15),(R Z4680 u112 112),(R Z7738 u116 116),(R u15 Z735 15)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z5503 u112 112),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6640,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3323,Z7127,Z3323,Z3323⟩⟩,⟨⟨(R u24 Z971 24),(R Z4862 u100 100),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1887,(R Z5962 u68 68),Z1887,Z1887⟩,⟨Z2670,(R Z6783 u68 68),Z2670,Z2670⟩,⟨Z3649,(R Z7236 u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z250,Z4032,Z7446,Z250⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z5248 u100 100),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2095,Z6188,Z2095,Z2095⟩,⟨(R Z3014 u90 90),(R Z6909 u70 70),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4332 u100 100),(R Z7657 u116 116),(R u79 Z555 79)⟩,⟨Z1381,Z5394,Z1381,Z1381⟩,⟨Z2300,Z6448,Z2300,Z2300⟩,⟨Z3222,(R Z7033 u70 70),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z757 79),Z4753,(R Z7763 u116 116),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5668 u100 100) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),(R (R Z6713 u68 68) u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,(R Z7150 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u24 Z988 24),(R Z4900 u112 112),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u38 Z1933 38),(R Z6004 u68 68),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2767 38),(R Z6822 u68 68),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3710,Z7261,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3767,Z7289,(R u65 Z32 65)⟩,⟨Z1070,Z5086,Z1070,Z1070⟩,⟨Z2004,(R Z6064 u70 70),Z2004,Z2004⟩,⟨Z2865,(R (R Z6846 u68 68) u118 118),Z2865,Z2865⟩⟩,⟨⟨Z353,Z4190,(R Z7585 u116 116),Z353⟩,⟨Z1254,Z5300,Z1254,Z1254⟩,⟨Z2144,Z6246,Z2144,Z2144⟩,⟨Z3082,(R (R Z6969 u70 70) u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z657 79),Z4488,Z7691,(R u79 Z657 79)⟩,⟨(R u76 Z1440 76),Z5416,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2351,Z6532,Z2351,Z2351⟩,⟨(R u127 Z3254 127),(R Z7080 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z887,(R Z4789 u100 100),Z7804,Z887⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5788 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2544 49),(R Z6738 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3547,Z7181,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3860,Z7352,(R (R Z87 u68 68) u70 70)⟩,⟨(R u24 Z1090 24),Z5186,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u38 Z2033 38),Z6106,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2929 49),(R Z6873 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4250,(R Z7609 u116 116),(R u65 Z434 65)⟩,⟨(R u26 Z1295 26),Z5321,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2172,Z6298,Z2172,Z2172⟩,⟨(R u63 Z3125 63),(R Z6991 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z713,Z4632,(R Z7716 u118 118),Z713⟩,⟨Z1495,Z5485,Z1495,Z1495⟩,⟨Z2367,Z6570,Z2367,Z2367⟩,⟨(R u63 Z3270 63),Z7112,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z949,Z4810,(R (R Z7830 u116 116) u118 118),Z949⟩,⟨Z1824,(R Z5853 u112 112),Z1824,Z1824⟩,⟨(R u113 Z2632 113),(R Z6757 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3618,Z7221,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z164,Z3982,(R Z7397 u118 118),Z164⟩,⟨(R u24 Z1133 24),(R Z5212 u100 100),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2049,Z6144,Z2049,Z2049⟩,⟨(R u26 Z2981 26),(R Z6895 u70 70),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4298 u112 112),Z7642,(R u76 Z496 76)⟩,⟨(R u26 Z1314 26),Z5361,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2214 u44 44),Z6410,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3197,(R (R Z7013 u70 70) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z744 79),(R Z4696 u112 112),Z7742,(R u79 Z744 79)⟩,⟨(R u32 Z1515 32),Z5507,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6668 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3328,(R Z7134 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u24 Z976 24),(R Z4866 u100 100),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1919 u102 102),(R Z5970 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2701 49),(R Z6792 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3672,Z7244,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u38 Z263 38),Z4124,Z7460,(R u38 Z263 38)⟩,⟨(R u24 Z1188 24),(R Z5269 u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2107,Z6198,Z2107,Z2107⟩,⟨Z3018,(R (R Z6914 u70 70) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4352,Z7667,(R u108 (R u76 Z595 76) 108)⟩,⟨Z1390,(R Z5399 u112 112),Z1390,Z1390⟩,⟨Z2318,Z6458,Z2318,Z2318⟩,⟨(R Z3227 u118 118),Z7037,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z762 15),Z4767,(R Z7767 u116 116),(R u15 Z762 15)⟩,⟨(R u32 (R u24 Z1624 24) 32),(R Z5694 u112 112),(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨(R u113 Z2528 113),(R (R Z6719 u68 68) u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,(R Z7156 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R (R Z1017 u68 68) u88 88),Z5057,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u38 Z1937 38),(R (R Z6024 u68 68) u118 118),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2775,(R (R Z6827 u68 68) u118 118),Z2775,Z2775⟩,⟨Z3719,Z7266,Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32119 ok32119)
