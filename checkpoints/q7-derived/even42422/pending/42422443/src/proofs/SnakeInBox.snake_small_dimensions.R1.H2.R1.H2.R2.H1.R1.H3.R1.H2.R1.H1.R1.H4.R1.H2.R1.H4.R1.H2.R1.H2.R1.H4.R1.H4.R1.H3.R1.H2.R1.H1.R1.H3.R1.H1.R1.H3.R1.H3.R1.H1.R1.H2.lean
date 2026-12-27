import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s21697 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102265856147496) (lf 155653) (lf 155653)) (node (lf 57728185999397) (lf 860285396771553322) (lf 57728185999397) (lf 57728185999397)) (node (lf 1712209) (lf 103361341259788) (lf 1712209) (lf 1712209)) (node (lf 2105535) (lf 7305793456577180106802) (lf 2105535) (lf 2105535))) (node (node (lf 5033517067) (lf 11677728814) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664227982) (lf 1004423676470984774) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029675162) (lf 6936804515414115024916) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359035) (lf 7674755369545411149892) (lf 3359035) (lf 3359035))) (node (node (lf 1286293) (lf 983136) (lf 1286293) (lf 1286293)) (node (lf 1515577) (lf 1098953083654012936) (lf 1515577) (lf 1515577)) (node (lf 16040911047) (lf 936846584397053988) (lf 16040911047) (lf 16040911047)) (lf 3391869)) (node (node (lf 221199) (lf 1004393986301149204) (lf 221199) (lf 221199)) (node (lf 56630687899719) (lf 990866692060708872) (lf 56630687899719) (lf 56630687899719)) (node (lf 16443662515) (lf 7305793452179133595690) (lf 16443662515) (lf 16443662515)) (lf 8855211853688846254096))) (node (node (node (lf 1089541) (lf 8855364989270316662824) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 111063492804656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583965201) (lf 111057922768908) (lf 7583965201) (lf 7583965201)) (node (lf 8657969249) (lf 9003001997752602951730) (lf 8657969249) (lf 8657969249))) (node (node (lf 5301739535) (lf 16107044916) (lf 5301739535) (lf 5301739535)) (node (lf 32439284441139) (lf 1099000918718709842) (lf 32439284441139) (lf 32439284441139)) (node (lf 139103053766813) (lf 9002893894868871446548) (lf 139103053766813) (lf 139103053766813)) (node (lf 3457353) (lf 936857581392625734) (lf 3457353) (lf 3457353))) (node (node (lf 12416360585) (lf 860268901815189512) (lf 12416360585) (lf 12416360585)) (node (lf 138001394393259) (lf 936823494652854280) (lf 138001394393259) (lf 138001394393259)) (node (lf 7449976939) (lf 103361341259812) (lf 7449976939) (lf 7449976939)) (lf 11274616867)) (node (node (lf 8191210140627507527822) (lf 1004423673115541524) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259970569) (lf 1098959680723648524) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147447) (lf 909828284765110320) (lf 8121147447) (lf 8121147447)) (lf 927820693310603280))) (node (node (node (lf 1006706695) (lf 837764095133827116) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416811) (lf 1004423675128807474) (lf 59926672416811) (lf 59926672416811)) (node (lf 12470512453668770955282) (lf 81367081975828) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 3490065) (lf 7674737348549831868472) (lf 3490065) (lf 3490065))) (node (node (lf 82209907429028706310520840) (lf 113261912113206) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 64325524299827) (lf 882780298318807048) (lf 64325524299827) (lf 64325524299827)) (node (lf 942183) (lf 1098959680724336660) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 111057923014730) (lf 3318163) (lf 3318163))) (node (node (lf 12550643867) (lf 105012488142856) (lf 12550643867) (lf 12550643867)) (node (lf 68723570810909) (lf 8117396129536604045320) (lf 68723570810909) (lf 68723570810909)) (node (lf 1957999) (lf 990906273405468708) (lf 1957999) (lf 1957999)) (lf 13087752250)) (node (node (lf 88255274414894044227608610) (lf 108864469516324) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7315529803) (lf 91266713174028) (lf 7315529803) (lf 7315529803)) (node (lf 16980599019) (lf 107759387836464) (lf 16980599019) (lf 16980599019)) (lf 783712105122873372))) (node (node (node (lf 40133315338247) (lf 94566053756972) (lf 40133315338247) (lf 40133315338247)) (node (lf 90673421238059478307602444) (lf 1004413780731969604) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832672917) (lf 882786895388868628) (lf 14832672917) (lf 14832672917)) (node (lf 3162407) (lf 882808888037507132) (lf 3162407) (lf 3162407))) (node (node (lf 12013723795) (lf 983112) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 666607518621007880) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852597349) (lf 97859890708516) (lf 7852597349) (lf 7852597349)) (node (lf 3441009) (lf 1098999263142969436) (lf 3441009) (lf 3441009))) (node (node (lf 85837127663781805736230924) (lf 122608700391436) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564847) (lf 9002893888271801679880) (lf 1564847) (lf 1564847)) (node (lf 62129722499121) (lf 7231925408891845099558) (lf 62129722499121) (lf 62129722499121)) (lf 1080977171206242382)) (node (node (lf 8486322021408760414342) (lf 860285396503117862) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315431437) (lf 882803388063301644) (lf 7315431437) (lf 7315431437)) (node (lf 141304224522429) (lf 990907372917112880) (lf 141304224522429) (lf 141304224522429)) (lf 774711498374479912)))) (node (node (node (node (lf 77978150488493595035746308) (lf 113260972589096) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 909832139498405930) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465169) (lf 936856480001851404) (lf 5436465169) (lf 5436465169)) (node (lf 2023663) (lf 882803390479368242) (lf 2023663) (lf 2023663))) (node (node (lf 13624369291) (lf 927837185985019950) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688749) (lf 1098987173548294214) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510321755) (lf 828743702276407316) (lf 6510321755) (lf 6510321755)) (node (lf 3350935) (lf 9002920942854914785348) (lf 3350935) (lf 3350935))) (node (node (lf 1237139) (lf 16912449656) (lf 1237139) (lf 1237139)) (node (lf 66524279119913) (lf 747672311913824264) (lf 66524279119913) (lf 66524279119913)) (node (lf 15503777959) (lf 1098976173398310948) (lf 15503777959) (lf 15503777959)) (lf 3506557)) (node (node (lf 1319063) (lf 860285395295158292) (lf 1319063) (lf 1319063)) (node (lf 113263053914246) (lf 1098953083654602760) (lf 113263053914246) (lf 113263053914246)) (node (lf 16846315699) (lf 7674737340853250474026) (lf 16846315699) (lf 16846315699)) (lf 9664102416))) (node (node (node (lf 4630585349) (lf 1080956277062631464) (lf 4630585349) (lf 4630585349)) (node (lf 129204361732267) (lf 12818645040) (lf 129204361732267) (lf 129204361732267)) (node (lf 62128917192721) (lf 114356189265932) (lf 62128917192721) (lf 62128917192721)) (node (lf 3195139) (lf 7305757431078695960632) (lf 3195139) (lf 3195139))) (node (node (lf 11745239183) (lf 119852807815220) (lf 11745239183) (lf 11745239183)) (node (lf 133602945163411) (lf 1099000919389798492) (lf 133602945163411) (lf 133602945163411)) (node (lf 794719) (lf 9002902902068126203924) (lf 794719) (lf 794719)) (node (lf 3440975) (lf 990900776652734534) (lf 3440975) (lf 3440975))) (node (node (lf 1319049) (lf 1004393985495842824) (lf 1319049) (lf 1319049)) (node (lf 9224227824150620029082) (lf 74774038839304) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040943819) (lf 936856480001851428) (lf 16040943819) (lf 16040943819)) (lf 11543085091)) (node (node (lf 1319069) (lf 105014500835364) (lf 1319069) (lf 1319069)) (node (lf 1663051) (lf 97859890610188) (lf 1663051) (lf 1663051)) (node (lf 16577781943) (lf 1098979471933243440) (lf 16577781943) (lf 16577781943)) (lf 981863890047156240))) (node (node (node (lf 4765048839) (lf 119858310889516) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723179) (lf 1098983324385181746) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728709) (lf 882786895388770324) (lf 1728709) (lf 1728709)) (node (lf 3326229) (lf 936849884542795832) (lf 3326229) (lf 3326229))) (node (node (lf 114908697059465) (lf 12214796342) (lf 114908697059465) (lf 114908697059465)) (node (lf 33538930286629) (lf 990866690986311688) (lf 33538930286629) (lf 33538930286629)) (node (lf 1990885) (lf 936839987327189028) (lf 1990885) (lf 1990885)) (node (lf 3473761) (lf 990906274210873424) (lf 3473761) (lf 3473761))) (node (node (lf 12550627467) (lf 105013292728332) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021021) (lf 7231970428395444469768) (lf 139100906021021) (lf 139100906021021)) (node (lf 16175194347) (lf 115455969345572) (lf 16175194347) (lf 16175194347)) (lf 13826023502)) (node (node (lf 1368103) (lf 122609505796132) (lf 1368103) (lf 1368103)) (node (lf 5033730061) (lf 882798990016725004) (lf 5033730061) (lf 5033730061)) (node (lf 9298289549712696230074) (lf 945864778902454320) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1134992876326256668))) (node (node (node (lf 79791760605864921497911300) (lf 1135001672419639340) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12617883818) (lf 107764958167108) (lf 12617883818) (lf 12617883818)) (node (lf 12618104422856248672326) (lf 81370840170516) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162411) (lf 909830486070214716) (lf 3162411) (lf 3162411))) (node (node (lf 1220629) (lf 131955220676686) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 765686706262540296) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315693637) (lf 108856349163556) (lf 7315693637) (lf 7315693637)) (lf 3178869)) (node (node (lf 121508719763613) (lf 122609103093772) (lf 121508719763613) (lf 121508719763613)) (node (lf 680003) (lf 9002902895471056437256) (lf 680003) (lf 680003)) (node (lf 111225898279995991730552880) (lf 990883184735125542) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 85771570872336)) (node (node (lf 31338833174565) (lf 1004410480183771174) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929465358) (lf 891813885987192844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153060609606779068) (lf 1098999263142838320) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 7600833269868454576168)))) (node (node (node (node (lf 1597573) (lf 131952670539816) (lf 1597573) (lf 1597573)) (node (lf 101716168335497) (lf 122606955888682) (lf 101716168335497) (lf 101716168335497)) (node (lf 62128917192783) (lf 1098986069003108364) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958079) (lf 891810589734125618) (lf 1958079) (lf 1958079))) (node (node (lf 1946263563) (lf 12214255668) (lf 1946263563) (lf 1946263563)) (node (lf 26941055115281) (lf 122609103372362) (lf 26941055115281) (lf 26941055115281)) (node (lf 6241869853) (lf 8117414150532183326740) (lf 6241869853) (lf 6241869853)) (node (lf 3260741) (lf 9002947964452679057476) (lf 3260741) (lf 3260741))) (node (node (lf 12282159239) (lf 8053850184) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 765686710423339016) (lf 33539064487979) (lf 33539064487979)) (node (lf 66528037642313) (lf 990893079265738788) (lf 66528037642313) (lf 66528037642313)) (lf 3539327)) (node (node (lf 1269911) (lf 1004410478975811604) (lf 1269911) (lf 1269911)) (node (lf 44535120453701) (lf 828743699054886924) (lf 44535120453701) (lf 44535120453701)) (node (lf 13724936103172250681444) (lf 990885383758381098) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 9664266256))) (node (node (node (lf 2483200005) (lf 11543150636) (lf 2483200005) (lf 2483200005)) (node (lf 8633913991695816810658) (lf 882810542271004722) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131955422773392) (lf 115455700910092) (lf 131955422773392) (lf 131955422773392)) (node (lf 3293443) (lf 9002857885863061717048) (lf 3293443) (lf 3293443))) (node (node (lf 11745222791) (lf 113256140750900) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376418857106) (lf 134153237332076) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1827035) (lf 936830093333495828) (lf 1827035) (lf 1827035)) (node (lf 3277139) (lf 1098987168515031110) (lf 3277139) (lf 3277139))) (node (node (lf 1269787) (lf 1004410478170505224) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 8117369107938839773192) (lf 33539064504365) (lf 33539064504365)) (node (lf 15772246187) (lf 936857579513495588) (lf 15772246187) (lf 15772246187)) (lf 1080958476085649452)) (node (node (lf 319523) (lf 12818186276) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 108856349065228) (lf 129207314800843) (lf 129207314800843)) (node (lf 13872528070710259515448) (lf 103361072824368) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 6346436651858344083484))) (node (node (node (lf 13355786375) (lf 138550008840236) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416805) (lf 1004411580903374904) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443482323) (lf 81370840072212) (lf 16443482323) (lf 16443482323)) (node (lf 3359007) (lf 945857084065988664) (lf 3359007) (lf 3359007))) (node (node (lf 114358941237384) (lf 131953878499386) (lf 114358941237384) (lf 114358941237384)) (node (lf 64325255864357) (lf 666607514057605128) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990887) (lf 93461709930532) (lf 1990887) (lf 1990887)) (node (lf 3195235) (lf 1098992666073170000) (lf 3195235) (lf 3195235))) (node (node (lf 1286173) (lf 122606686879756) (lf 1286173) (lf 1286173)) (node (lf 138551150198940) (lf 846751503984590856) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040943823) (lf 7248609316) (lf 16040943823) (lf 16040943823)) (lf 1597536)) (node (node (lf 96218610196615) (lf 122610311200804) (lf 96218610196615) (lf 96218610196615)) (node (lf 6241787973) (lf 107756703318028) (lf 6241787973) (lf 6241787973)) (node (lf 68727329235005) (lf 1098987168514752560) (lf 68727329235005) (lf 68727329235005)) (lf 10469769244))) (node (node (node (lf 11342520455) (lf 11677368366) (lf 11342520455) (lf 11342520455)) (node (lf 91277957943850287122169870) (lf 1098986074036666436) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51133398278219) (lf 6936777493816350752788) (lf 51133398278219) (lf 51133398278219)) (node (lf 3359023) (lf 103361341620284) (lf 3359023) (lf 3359023))) (node (node (lf 1243008891726479364) (lf 786518) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 100617327796375) (lf 846751500763168776) (lf 100617327796375) (lf 100617327796375)) (node (lf 6778560549) (lf 6979715108) (lf 6778560549) (lf 6778560549)) (lf 3252619)) (node (node (lf 8117414157133615939732) (lf 14966128652) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1728707) (lf 9002920909869565952008) (lf 1728707) (lf 1728707)) (node (lf 140753663541456) (lf 846770192460939306) (lf 140753663541456) (lf 140753663541456)) (lf 8043537100045640073232)) (node (node (lf 26940786663433) (lf 1004423674323501094) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912858300559) (lf 990893079265738764) (lf 114912858300559) (lf 114912858300559)) (node (lf 1056887) (lf 6936804531906789441586) (lf 1056887) (lf 1056887)) (lf 8855211866882985787432)))) (node (node (node (node (lf 1204363) (lf 981877083783888936) (lf 1204363) (lf 1204363)) (node (lf 101166412513416) (lf 107764957872176) (lf 101166412513416) (lf 101166412513416)) (node (lf 7583965257) (lf 936859778536783884) (lf 7583965257) (lf 7583965257)) (node (lf 8658067569) (lf 9002947954557074407474) (lf 8658067569) (lf 8658067569))) (node (node (lf 3020136461) (lf 13825065012) (lf 3020136461) (lf 3020136461)) (node (lf 11216124826914795126824) (lf 1004423677276291154) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 68725987057693) (lf 7453367392674450538516) (lf 68725987057693) (lf 68725987057693)) (node (lf 3211591) (lf 1098986069003403332) (lf 3211591) (lf 3211591))) (node (node (lf 1237129) (lf 122606687084582) (lf 1237129) (lf 1237129)) (node (lf 103916399648939) (lf 846751500763267080) (lf 103916399648939) (lf 103916399648939)) (node (lf 108807751488355205487820840) (lf 882808885621522468) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 1080953530431176720)) (node (node (lf 1237135) (lf 1004413777510744084) (lf 1237135) (lf 1237135)) (node (lf 44535120453641) (lf 936830091722391564) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980549861) (lf 97863514603568) (lf 16980549861) (lf 16980549861)) (lf 9664462864))) (node (node (node (lf 13221568645) (lf 100067101294636) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 909832140035276850) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1098999263142838284) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 8117450199120411656248) (lf 3326217) (lf 3326217))) (node (node (lf 1187857) (lf 1135026961187029044) (lf 1187857) (lf 1187857)) (node (lf 31339638579221) (lf 747672307484426248) (lf 31339638579221) (lf 31339638579221)) (node (lf 12987084341976450695200) (lf 990873288862040084) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490135) (lf 8117513259410799607882) (lf 3490135) (lf 3490135))) (node (node (lf 6107144219) (lf 1004417075240370184) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860077) (lf 7231952413996934955016) (lf 68723570860077) (lf 68723570860077)) (node (lf 68727060930605) (lf 1098987168514752548) (lf 68727060930605) (lf 68727060930605)) (lf 548916)) (node (node (lf 1400995) (lf 105015708942372) (lf 1400995) (lf 1400995)) (node (lf 1053955576127045770) (lf 6979616780) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389615707) (lf 909834881834975280) (lf 8389615707) (lf 8389615707)) (lf 783712100559470620))) (node (node (node (lf 13355901063) (lf 927836087681400876) (lf 13355901063) (lf 13355901063)) (node (lf 33538124849165) (lf 1004411581171810364) (lf 33538124849165) (lf 33538124849165)) (node (lf 2007237) (lf 8117315071340380995604) (lf 2007237) (lf 2007237)) (node (lf 3227941) (lf 1098979471933636664) (lf 3227941) (lf 3227941))) (node (node (lf 1204243) (lf 704584) (lf 1204243) (lf 1204243)) (node (lf 64325524299797) (lf 7231790284410349322248) (lf 64325524299797) (lf 64325524299797)) (node (lf 1990851) (lf 891806189405683748) (lf 1990851) (lf 1990851)) (node (lf 3211625) (lf 115455969525842) (lf 3211625) (lf 3211625))) (node (node (lf 51131384569869) (lf 105015306240012) (lf 51131384569869) (lf 51131384569869)) (node (lf 516151) (lf 7748515291257270468616) (lf 516151) (lf 516151)) (node (lf 16040714415) (lf 882796790993518630) (lf 16040714415) (lf 16040714415)) (lf 1597560)) (node (node (lf 100617059360903) (lf 134153237332004) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241787917) (lf 120952453464076) (lf 6241787917) (lf 6241787917)) (node (lf 114852675792886373586534460) (lf 990906273405468720) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 85769960620060))) (node (node (node (lf 756683911430455428) (lf 11677532206) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384971407) (lf 1004417079401119814) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733373595) (lf 8117369114535909539860) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162419) (lf 8117459212916736180292) (lf 3162419) (lf 3162419))) (node (node (lf 1243022086335799300) (lf 14630518874) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 9076653869361651925158) (lf 936823494652755976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986815079) (lf 846774590507466788) (lf 7986815079) (lf 7986815079)) (lf 3506553)) (node (node (lf 270363) (lf 134155384815628) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 9002947931467330224136) (lf 1630279) (lf 1630279)) (node (lf 7852679219) (lf 7231925411090868355114) (lf 7852679219) (lf 7852679219)) (lf 94567664025616)) (node (node (lf 31339370061861) (lf 1098983323579875366) (lf 31339370061861) (lf 31339370061861)) (node (lf 8191291231262545068174) (lf 882808885621522444) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2105595) (lf 828760195219259442) (lf 2105595) (lf 2105595)) (lf 11274715176))))) (node (node (node (node (node (lf 155655) (lf 837761894499958824) (lf 155655) (lf 155655)) (node (lf 57727112224777) (lf 860288695306485802) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465225) (lf 1098981670956531724) (lf 5436465225) (lf 5436465225)) (node (lf 2056439) (lf 7453367409167124955186) (lf 2056439) (lf 2056439))) (node (node (lf 11476787339) (lf 131953073193006) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 108864469794886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029609626) (lf 7231952420594004721684) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391803) (lf 8117477227315245695044) (lf 3391803) (lf 3391803))) (node (node (lf 1220741) (lf 16912449632) (lf 1220741) (lf 1220741)) (node (lf 31339772813353) (lf 747672308155727880) (lf 31339772813353) (lf 31339772813353)) (node (lf 16040911015) (lf 990889780730806308) (lf 16040911015) (lf 16040911015)) (lf 3416479)) (node (node (lf 188431) (lf 860280997248581652) (lf 188431) (lf 188431)) (node (lf 47834057990151) (lf 9003001974662858768392) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577880275) (lf 7674728333653995716650) (lf 16577880275) (lf 16577880275)) (lf 774698308798349328))) (node (node (node (lf 872488965) (lf 1080956277062549544) (lf 872488965) (lf 872488965)) (node (lf 90068884532266470469812234) (lf 115461539381296) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62128917192777) (lf 1098989367538040844) (lf 62128917192777) (lf 62128917192777)) (node (lf 17249050865) (lf 1098976173398753330) (lf 17249050865) (lf 17249050865))) (node (node (lf 5301985295) (lf 983092) (lf 5301985295) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 120959097700444) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16980353181) (lf 7674737328758622568468) (lf 16980353181) (lf 16980353181)) (node (lf 3490121) (lf 9002947965552190685254) (lf 3490121) (lf 3490121))) (node (node (lf 1220745) (lf 1004384089891045384) (lf 1220745) (lf 1220745)) (node (lf 102816351084699) (lf 945830694041813000) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315742795) (lf 1098981670956531748) (lf 7315742795) (lf 7315742795)) (lf 11275624488)) (node (node (lf 2214830097) (lf 105013293416468) (lf 2214830097) (lf 2214830097)) (node (lf 57729796874249) (lf 91262015537164) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986896983) (lf 936849882931986480) (lf 7986896983) (lf 7986896983)) (lf 79171280240656))) (node (node (node (lf 1543577607) (lf 11543314476) (lf 1543577607) (lf 1543577607)) (node (lf 33538124898341) (lf 105015306682418) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698569875) (lf 801722100888141844) (lf 14698569875) (lf 14698569875)) (node (lf 3227925) (lf 891813888269008952) (lf 3227925) (lf 3227925))) (node (node (lf 82209907429036952849072140) (lf 12214517814) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 29140480991253) (lf 891787497707765768) (lf 29140480991253) (lf 29140480991253)) (node (lf 106994141370981130044981282) (lf 1098959680724369428) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375457) (lf 1098989367538319434) (lf 3375457) (lf 3375457))) (node (node (lf 14698127515) (lf 122604674187272) (lf 14698127515) (lf 14698127515)) (node (lf 68723570745373) (lf 828737105206640648) (lf 68723570745373) (lf 68723570745373)) (node (lf 7584211023) (lf 114356189265956) (lf 7584211023) (lf 7584211023)) (lf 589859)) (node (node (lf 88255274378863047984037892) (lf 122608834625572) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436432397) (lf 93461709930508) (lf 5436432397) (lf 5436432397)) (node (lf 16980599003) (lf 1098986069003108400) (lf 16980599003) (lf 16980599003)) (lf 10469408796))) (node (node (node (lf 40133315338245) (lf 8855419034664868462636) (lf 40133315338245) (lf 40133315338245)) (node (lf 12617883818) (lf 936856487451033668) (lf 12617883818) (lf 12617883818)) (node (lf 16443482261) (lf 891794094777827348) (lf 16443482261) (lf 16443482261)) (node (lf 3211559) (lf 882808888305942588) (lf 3211559) (lf 3211559))) (node (node (lf 12013756563) (lf 16912449608) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 666607518889443336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047258181) (lf 101158828245028) (lf 7047258181) (lf 7047258181)) (node (lf 3457393) (lf 134148204101736) (lf 3457393) (lf 3457393))) (node (node (lf 103914386186389) (lf 108864469516300) (lf 103914386186389) (lf 103914386186389)) (node (lf 565315) (lf 7674737322161552801800) (lf 565315) (lf 565315)) (node (lf 62129454063665) (lf 828753597881057318) (lf 62129454063665) (lf 62129454063665)) (lf 6198808649475800924176)) (node (node (lf 8486322024707295297670) (lf 1004400584578973734) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315628045) (lf 1098976173398310924) (lf 7315628045) (lf 7315628045)) (node (lf 139104664395965) (lf 115455700910128) (lf 139104664395965) (lf 139104664395965)) (lf 6862963506918730334248)))) (node (node (node (node (lf 1106053) (lf 11274993704) (lf 1106053) (lf 1106053)) (node (lf 57728185999369) (lf 990896932791222314) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750412361) (lf 990899676335603724) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023647) (lf 882803390747803698) (lf 2023647) (lf 2023647))) (node (node (lf 13624500363) (lf 95663954657326) (lf 13624500363) (lf 13624500363)) (node (lf 26941189333009) (lf 1099000917913403462) (lf 26941189333009) (lf 26941189333009)) (node (lf 68725987057755) (lf 828743702544842772) (lf 68725987057755) (lf 68725987057755)) (node (lf 3547567) (lf 8117504248913009967172) (lf 3547567) (lf 3547567))) (node (node (lf 1237127) (lf 113256140750920) (lf 1237127) (lf 1237127)) (node (lf 12416639145) (lf 747672312182259720) (lf 12416639145) (lf 12416639145)) (node (lf 66527500755017) (lf 846777889042399268) (lf 66527500755017) (lf 66527500755017)) (lf 3359103)) (node (node (lf 1319055) (lf 1004400583371014164) (lf 1319055) (lf 1319055)) (node (lf 1035941177349128326) (lf 81366276538380) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16309182643) (lf 891806191687614506) (lf 16309182643) (lf 16309182643)) (lf 79171280076816))) (node (node (node (lf 1409392645) (lf 1134999473396383784) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431499) (lf 12818677808) (lf 102815948431499) (lf 102815948431499)) (node (lf 132505178595473) (lf 114356457701388) (lf 132505178595473) (lf 132505178595473)) (node (lf 3219847) (lf 7674692312553558081592) (lf 3219847) (lf 3219847))) (node (node (lf 13892722831) (lf 6443040820) (lf 13892722831) (lf 13892722831)) (node (lf 837769598262853778) (lf 12818677864) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 778331) (lf 8117477200926966628372) (lf 778331) (lf 778331)) (node (lf 3457359) (lf 990900776921169990) (lf 3457359) (lf 3457359))) (node (node (lf 1515681) (lf 860280996443275272) (lf 1515681) (lf 1515681)) (node (lf 9224227824150619963546) (lf 1098953083654111240) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040943787) (lf 107759119400996) (lf 16040943787) (lf 16040943787)) (lf 11544059948)) (node (node (lf 10805813393) (lf 122606686879780) (lf 10805813393) (lf 10805813393)) (node (lf 6107553867) (lf 101158828146700) (lf 6107553867) (lf 6107553867)) (node (lf 135805928259766) (lf 882808885621522480) (lf 135805928259766) (lf 135805928259766)) (lf 9298140877041540218896))) (node (node (node (lf 9597689991) (lf 11543511084) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964941) (lf 1099000916571226162) (lf 59926403964941) (lf 59926403964941)) (node (lf 2007251) (lf 891794094777729044) (lf 2007251) (lf 2007251)) (node (lf 3375389) (lf 936849884811231288) (lf 3375389) (lf 3375389))) (node (node (lf 114909770817673) (lf 138550679928886) (lf 114909770817673) (lf 114909770817673)) (node (lf 33538930286613) (lf 74773770108936) (lf 33538930286613) (lf 33538930286613)) (node (lf 1876163) (lf 990883183660941348) (lf 1876163) (lf 1876163)) (node (lf 3490145) (lf 990906274479308880) (lf 3490145) (lf 3490145))) (node (node (lf 14698111115) (lf 122605478772748) (lf 14698111115) (lf 14698111115)) (node (lf 139100905906333) (lf 7305757404690416893960) (lf 139100905906333) (lf 139100905906333)) (node (lf 16175194343) (lf 120953259130916) (lf 16175194343) (lf 16175194343)) (lf 1597526)) (node (node (lf 88859811084653856798556166) (lf 115461539381284) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315628107) (lf 93465736462348) (lf 7315628107) (lf 7315628107)) (node (lf 2072701) (lf 990900775847247920) (lf 2072701) (lf 2072701)) (lf 10469572636))) (node (node (node (lf 9740205152082650513412) (lf 1080958476622889004) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1540269) (lf 122608700686404) (lf 1540269) (lf 1540269)) (node (lf 12618104422856248672278) (lf 81371108605972) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195179) (lf 9002947960054632546364) (lf 3195179) (lf 3195179))) (node (node (lf 29139004465171) (lf 13825409102) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107957911) (lf 74770012209160) (lf 101717107957911) (lf 101717107957911)) (node (lf 7315693605) (lf 111055640854564) (lf 7315693605) (lf 7315693605)) (lf 3277173)) (node (node (lf 121508719730837) (lf 115461539381260) (lf 121508719730837) (lf 121508719730837)) (node (lf 1614019) (lf 8117477194329896861704) (lf 1614019) (lf 1614019)) (node (lf 17181843694) (lf 91266713714726) (lf 17181843694) (lf 17181843694)) (lf 6346436645261274316816)) (node (node (lf 22542605918217) (lf 1004411579695415334) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929432590) (lf 909828284765110284) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1139548161054572732) (lf 7248609328) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 774711500656181288)))) (node (node (node (node (lf 1138823) (lf 11275272232) (lf 1138823) (lf 1138823)) (node (lf 101166412513416) (lf 1098983323848310826) (lf 101166412513416) (lf 101166412513416)) (node (lf 53331750412305) (lf 990900775847247884) (lf 53331750412305) (lf 53331750412305)) (node (lf 1827007) (lf 9002902918560800620594) (lf 1827007) (lf 1827007))) (node (node (lf 24740957921293) (lf 100062001020980) (lf 24740957921293) (lf 24740957921293)) (node (lf 62125695672361) (lf 1004418179583852624) (lf 62125695672361) (lf 62125695672361)) (node (lf 68725718605853) (lf 846758101054357524) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293509) (lf 990899677141106756) (lf 3293509) (lf 3293509))) (node (node (lf 10134659209) (lf 131949449314376) (lf 10134659209) (lf 10134659209)) (node (lf 94902964506261946789871642) (lf 765686710691774472) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 66528037642281) (lf 101162049536036) (lf 66528037642281) (lf 66528037642281)) (lf 13087408144)) (node (node (lf 1269903) (lf 891817739512496148) (lf 1269903) (lf 1269903)) (node (lf 57729259987013) (lf 846758097832804364) (lf 57729259987013) (lf 57729259987013)) (node (lf 13724918087124272316468) (lf 93465736970282) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 113259361976336))) (node (node (node (lf 4630683653) (lf 94562832252972) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 1004410480989077554) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131955422773392) (lf 115455969345548) (lf 131955422773392) (lf 131955422773392)) (node (lf 3178761) (lf 7305793459875714990136) (lf 3178761) (lf 3178761))) (node (node (lf 13892706439) (lf 1080977167783411764) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 134155384815724) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827023) (lf 936830093601931284) (lf 1827023) (lf 1827023)) (node (lf 3293523) (lf 1098987168515063878) (lf 3293523) (lf 3293523))) (node (node (lf 1946378259) (lf 891817738707189768) (lf 1946378259) (lf 1946378259)) (node (lf 33539064504349) (lf 801715507442368520) (lf 33539064504349) (lf 33539064504349)) (node (lf 1126030764498567338) (lf 990900775847247908) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 13087653934)) (node (node (lf 352291) (lf 14965669924) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 111055640756236) (lf 120410416439435) (lf 120410416439435)) (node (lf 13872528070710259417144) (lf 103361341259824) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 92369446043676))) (node (node (node (lf 11208351879) (lf 927836086473392172) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350157) (lf 105015709368376) (lf 33538393350157) (lf 33538393350157)) (node (lf 1810629) (lf 81371108507668) (lf 1810629) (lf 1810629)) (node (lf 3440927) (lf 990893080339775544) (lf 3440927) (lf 3440927))) (node (node (lf 114359947894926) (lf 12483231802) (lf 114359947894926) (lf 114359947894926)) (node (lf 64325255864341) (lf 666607514862911496) (lf 64325255864341) (lf 64325255864341)) (node (lf 1892547) (lf 828755793682972708) (lf 1892547) (lf 1892547)) (node (lf 3309923) (lf 1098992666073202768) (lf 3309923) (lf 3309923))) (node (node (lf 33537050976269) (lf 105014769303564) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135011022429847708) (lf 7305793433487435923464) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16040943791) (lf 134148204068900) (lf 16040943791) (lf 16040943791)) (lf 16107462768)) (node (node (lf 127005338443943) (lf 12818645028) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315529797) (lf 108856349163532) (lf 7315529797) (lf 7315529797)) (node (lf 114852675792889672658288700) (lf 936859778536783920) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 131951865233436))) (node (node (node (lf 9731907717) (lf 95663954493486) (lf 9731907717) (lf 9731907717)) (node (lf 91277957943849737030778894) (lf 1099000917779185732) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51133398278171) (lf 7231925398996240449556) (lf 51133398278171) (lf 51133398278171)) (node (lf 3408175) (lf 1098981670956924988) (lf 3408175) (lf 3408175))) (node (node (lf 1243022086335799314) (lf 16107044950) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 135801968418983) (lf 882780298319003656) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443547845) (lf 7248150564) (lf 16443547845) (lf 16443547845)) (lf 3375481)) (node (node (lf 990895282853224602) (lf 12818677772) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1613893) (lf 8117504215927661133832) (lf 1613893) (lf 1613893)) (node (lf 17181843664) (lf 93465468076074) (lf 17181843664) (lf 17181843664)) (lf 756683908678221840)) (node (node (lf 57727649128487) (lf 105014501376038) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405666967751) (lf 101162049536012) (lf 131405666967751) (lf 131405666967751)) (node (lf 1007735) (lf 7231952437086679138354) (lf 1007735) (lf 1007735)) (lf 774711502937882664)))) (node (node (node (node (lf 1597579) (lf 92365419773992) (lf 1597579) (lf 1597579)) (node (lf 12349415560) (lf 122608700391472) (lf 12349415560) (lf 12349415560)) (node (lf 5436416017) (lf 945866977925742604) (lf 5436416017) (lf 5436416017)) (node (lf 8658067553) (lf 8117513246216660074546) (lf 8658067553) (lf 8658067553))) (node (node (lf 80999653353768227677749252) (lf 704564) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124826914795094032) (lf 115461539561554) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8389369885) (lf 7674728321559367811092) (lf 8389369885) (lf 8389369885)) (node (lf 3293511) (lf 1098986069003436100) (lf 3293511) (lf 3293511))) (node (node (lf 1515671) (lf 122608834625599) (lf 1515671) (lf 1515671)) (node (lf 103916399648923) (lf 882780298319101960) (lf 103916399648923) (lf 103916399648923)) (node (lf 108807456308923179341512744) (lf 936852081955274788) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 10940022812)) (node (node (lf 1826967) (lf 936853735786283028) (lf 1826967) (lf 1826967)) (node (lf 57729259986953) (lf 990873288056143884) (lf 57729259986953) (lf 57729259986953)) (node (lf 138554908754148) (lf 1098976173398310960) (lf 138554908754148) (lf 138554908754148)) (lf 131951059927056))) (node (node (node (lf 13221666949) (lf 819749696624312364) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 1004417078058942514) (lf 26941055131685) (lf 26941055131685)) (node (lf 63228026216531) (lf 7248609292) (lf 63228026216531) (lf 63228026216531)) (node (lf 3244301) (lf 882806689014251576) (lf 3244301) (lf 3244301))) (node (node (lf 26939175837705) (lf 131948912312372) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864371) (lf 74770012012552) (lf 64325255864371) (lf 64325255864371)) (node (lf 106390194929471084095471648) (lf 990873289130475540) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3359067) (lf 990902975675990090) (lf 3359067) (lf 3359067))) (node (node (lf 6107389979) (lf 945860934235734024) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 7305739390291907379208) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584194605) (lf 990902974870536228) (lf 7584194605) (lf 7584194605)) (lf 1597492)) (node (node (lf 1466531) (lf 122607894986788) (lf 1466531) (lf 1466531)) (node (lf 1053962173196812426) (lf 7248052236) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389615675) (lf 936856480001851440) (lf 8389615675) (lf 8389615675)) (lf 95667980976156))) (node (node (node (lf 13356032135) (lf 8855364991469339918380) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723173) (lf 891820491177246788) (lf 59927477723173) (lf 59927477723173)) (node (lf 1613973) (lf 801722100888240148) (lf 1613973) (lf 1613973)) (node (lf 3260709) (lf 1098979471933669432) (lf 3260709) (lf 3260709))) (node (node (lf 3422724115) (lf 14630469704) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 7305577260705321746440) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929278100447367282850) (lf 936842186350477348) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309929) (lf 1098993765584830546) (lf 3309929) (lf 3309929))) (node (node (lf 85837127663781805736280084) (lf 105015708942348) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516143) (lf 8117450172732132589576) (lf 516143) (lf 516143)) (node (lf 8855513644349823500462) (lf 936839987327270950) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 16912769148)) (node (node (lf 6715398561535624495238) (lf 134155384815652) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315529741) (lf 6979715084) (lf 7315529741) (lf 7315529741)) (node (lf 139105067245757) (lf 114356189265968) (lf 139105067245757) (lf 139105067245757)) (lf 981870487116922908))) (node (node (node (lf 1138699) (lf 113261375242286) (lf 1138699) (lf 1138699)) (node (lf 855780147877691534) (lf 945864786217418822) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410684874907) (lf 801722104512135188) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359031) (lf 891820485338775620) (lf 3359031) (lf 3359031))) (node (node (lf 10537312403) (lf 14630715482) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 990866690986508296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047274567) (lf 882803388063301668) (lf 7047274567) (lf 7047274567)) (lf 3187075)) (node (node (lf 270359) (lf 105013292859412) (lf 270359) (lf 270359)) (node (lf 47834058006599) (lf 8117513223126915891208) (lf 47834058006599) (lf 47834058006599)) (node (lf 7718199347) (lf 8117369126630537445418) (lf 7718199347) (lf 7718199347)) (lf 774698305577123856)) (node (node (lf 26940786647049) (lf 1099000915765919782) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092566125297806) (lf 909830483788398604) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2105591) (lf 9002839868166017318962) (lf 2105591) (lf 2105591)) (lf 92363808997416))))) (node (node (node (node (node (lf 155659) (lf 837761896110571560) (lf 155659) (lf 155659)) (node (lf 31339370061833) (lf 882810541734133802) (lf 31339370061833) (lf 31339370061833)) (node (lf 6510223439) (lf 891820483057057804) (lf 6510223439) (lf 6510223439)) (node (lf 2056431) (lf 7674728338052042227762) (lf 2056431) (lf 2056431))) (node (node (lf 13624270987) (lf 11677925422) (lf 13624270987) (lf 13624270987)) (node (lf 26941189365801) (lf 108864469827654) (lf 26941189365801) (lf 26941189365801)) (node (lf 9224371956382669815962) (lf 7674674278363839266836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3506491) (lf 909834883848290372) (lf 3506491) (lf 3506491))) (node (node (lf 1237015) (lf 16107110512) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 6789149491433807593480) (lf 66524279136309) (lf 66524279136309)) (node (lf 16577781959) (lf 97863514603556) (lf 16577781959) (lf 16577781959)) (lf 3441021)) (node (node (lf 86441664369572614215221262) (lf 105013292957716) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217785703672605851654) (lf 74774039298056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577880243) (lf 882798992432857130) (lf 16577880243) (lf 16577880243)) (lf 95667175669776))) (node (node (node (lf 1409359877) (lf 981877084186689576) (lf 1409359877) (lf 1409359877)) (node (lf 102816082665643) (lf 120959097602096) (lf 102816082665643) (lf 102816082665643)) (node (lf 53331750363153) (lf 945870276460675084) (lf 53331750363153) (lf 53331750363153)) (node (lf 3162371) (lf 1098976173398786098) (lf 3162371) (lf 3162371))) (node (node (lf 9731956875) (lf 16912449588) (lf 9731956875) (lf 9731956875)) (node (lf 102816619585683) (lf 122610311299164) (lf 102816619585683) (lf 102816619585683)) (node (lf 138553297944732) (lf 8117459186528457113620) (lf 138553297944732) (lf 138553297944732)) (node (lf 3359055) (lf 8117513257211776352326) (lf 3359055) (lf 3359055))) (node (node (lf 1515669) (lf 105012487553032) (lf 1515669) (lf 1515669)) (node (lf 7010609527555859234970) (lf 990866690986606600) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315742763) (lf 891820483057057828) (lf 7315742763) (lf 7315742763)) (lf 13087604776)) (node (node (lf 6509830173) (lf 122605479493652) (lf 6509830173) (lf 6509830173)) (node (lf 12101532530700077023240) (lf 93461307228172) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7986667575) (lf 101162049536048) (lf 7986667575) (lf 7986667575)) (lf 1080943082922901520))) (node (node (node (lf 2617319431) (lf 113261241024556) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 105015306715186) (lf 24741897609229) (lf 24741897609229)) (node (lf 1089990970752647314) (lf 828743699055018004) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 3277077) (lf 891813888537444408) (lf 3277077) (lf 3277077))) (node (node (lf 82209907429036952849072136) (lf 12214599734) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 64324987412517) (lf 909801896485683208) (lf 64324987412517) (lf 64324987412517)) (node (lf 1892581) (lf 91262686642212) (lf 1892581) (lf 1892581)) (node (lf 3408225) (lf 8117513262709334491216) (lf 3408225) (lf 3408225))) (node (node (lf 12550627475) (lf 1098983321566609416) (lf 12550627475) (lf 12550627475)) (node (lf 103916399599773) (lf 828737105475076104) (lf 103916399599773) (lf 103916399599773)) (node (lf 7584210991) (lf 114356457701412) (lf 7584210991) (lf 7584210991)) (lf 1335368)) (node (node (lf 88255274414891845003001860) (lf 111063492804644) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6241738821) (lf 828755793682972684) (lf 6241738821) (lf 6241738821)) (node (lf 16980598971) (lf 909835981346619440) (lf 16980598971) (lf 16980598971)) (lf 927827290380206108))) (node (node (node (lf 40134926016521) (lf 1080958476085887020) (lf 40134926016521) (lf 40134926016521)) (node (lf 12617883818) (lf 1004418178778546244) (lf 12617883818) (lf 12617883818)) (node (lf 16443285653) (lf 936830091722620948) (lf 16443285653) (lf 16443285653)) (node (lf 3408169) (lf 9002893916859104002108) (lf 3408169) (lf 3408169))) (node (node (lf 14161436819) (lf 119860592590926) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 9002677715489687502856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047258149) (lf 103358119936036) (lf 7047258149) (lf 7047258149)) (lf 3482023)) (node (node (lf 121508719730843) (lf 122608834625548) (lf 121508719730843) (lf 121508719730843)) (node (lf 581699) (lf 891787499989942280) (lf 581699) (lf 581699)) (node (lf 111225898279995991999184976) (lf 936839988938145830) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 6420169578360718196752)) (node (node (lf 1384489) (lf 860288695038050342) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 846777889042399244) (lf 1695823) (lf 1695823)) (node (lf 1153060609606975708) (lf 120953259130928) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 94569274638376)))) (node (node (node (node (lf 1138821) (lf 119858042454056) (lf 1138821) (lf 1138821)) (node (lf 89464347826477860678582280) (lf 105014769811498) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 62127843434569) (lf 107759119400972) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023615) (lf 9002893911361545863218) (lf 2023615) (lf 2023615))) (node (node (lf 24740152582155) (lf 927837187193028654) (lf 24740152582155) (lf 24740152582155)) (node (lf 62125695688745) (lf 1004423676739420234) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332555816989) (lf 9002839851673342902292) (lf 53332555816989) (lf 53332555816989)) (node (lf 3178821) (lf 936856481612562500) (lf 3178821) (lf 3178821))) (node (node (lf 1499287) (lf 1080977167783411784) (lf 1499287) (lf 1499287)) (node (lf 12416630952) (lf 7231889363602151653384) (lf 12416630952) (lf 12416630952)) (node (lf 66527500754985) (lf 882806686598234148) (lf 66527500754985) (lf 66527500754985)) (lf 3383707)) (node (node (lf 1564833) (lf 1004403881905946644) (lf 1564833) (lf 1564833)) (node (lf 126457193447558) (lf 81367081844748) (lf 126457193447558) (lf 126457193447558)) (node (lf 2007157) (lf 891806191956049962) (lf 2007157) (lf 2007157)) (lf 100065222246416))) (node (node (node (lf 2483134469) (lf 95669054717996) (lf 2483134469) (lf 2483134469)) (node (lf 102816082649227) (lf 134153237332016) (lf 102816082649227) (lf 102816082649227)) (node (lf 16107839694) (lf 1098992666072973324) (lf 16107839694) (lf 16107839694)) (node (lf 3260675) (lf 8117414170323392626744) (lf 3260675) (lf 3260675))) (node (node (lf 11745222795) (lf 131948912115764) (lf 11745222795) (lf 11745222795)) (node (lf 1089973376620322978) (lf 14966161512) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 778327) (lf 909808495837659156) (lf 778327) (lf 778327)) (node (lf 3490127) (lf 9003002008747719229510) (lf 3490127) (lf 3490127))) (node (node (lf 1515657) (lf 860285394489851912) (lf 1515657) (lf 1515657)) (node (lf 9224227823600260169882) (lf 7231925392399170682888) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16846250187) (lf 107759387836452) (lf 16846250187) (lf 16846250187)) (lf 11543273516)) (node (node (lf 1319057) (lf 105014769303588) (lf 1319057) (lf 1319057)) (node (lf 7181295691) (lf 103358119837708) (lf 7181295691) (lf 7181295691)) (node (lf 66528306077753) (lf 936852081955274800) (lf 66528306077753) (lf 66528306077753)) (lf 1080943082923098128))) (node (node (node (lf 10134560903) (lf 131952938975276) (lf 10134560903) (lf 10134560903)) (node (lf 33538393350181) (lf 882810542673657912) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728661) (lf 909808493555646484) (lf 1728661) (lf 1728661)) (node (lf 3391773) (lf 9002947957855609290808) (lf 3391773) (lf 3391773))) (node (node (lf 87970662170760) (lf 12482838586) (lf 87970662170760) (lf 87970662170760)) (node (lf 64325524332597) (lf 74774038544392) (lf 64325524332597) (lf 64325524332597)) (node (lf 1876131) (lf 91266444738596) (lf 1876131) (lf 1876131)) (node (lf 3514795) (lf 9003002014245277368400) (lf 3514795) (lf 3514795))) (node (node (lf 14698373275) (lf 12818087948) (lf 14698373275) (lf 14698373275)) (node (lf 103916332482716) (lf 8117414143935113560072) (lf 103916332482716) (lf 103916332482716)) (node (lf 16175194319) (lf 120953527566372) (lf 16175194319) (lf 16175194319)) (lf 14631329882)) (node (node (lf 88859811120682653817520134) (lf 122609640030244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241738765) (lf 101158828245004) (lf 6241738765) (lf 6241738765)) (node (lf 68727329366109) (lf 108858631045168) (lf 68727329366109) (lf 68727329366109)) (lf 113260167282716))) (node (node (node (lf 9740205152083120300036) (lf 9298239971626505338924) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1433647) (lf 107764958199876) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 1098959680723877908) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326251) (lf 990895279094595644) (lf 3326251) (lf 3326251))) (node (node (lf 29139004465157) (lf 138552290541646) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669491) (lf 801715503818375176) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852564549) (lf 114354578391076) (lf 7852564549) (lf 7852564549)) (lf 3309941)) (node (node (lf 846764701413228692) (lf 122610311200780) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1630403) (lf 909801898499457032) (lf 1630403) (lf 1630403)) (node (lf 16175186128) (lf 1098969576329019430) (lf 16175186128) (lf 16175186128)) (lf 92368640737296)) (node (node (lf 57727112241189) (lf 1004417077253636134) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858300615) (lf 936849882931986444) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153060609204125884) (lf 134148204068912) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 8043555127638289121320)))) (node (node (node (node (lf 1204359) (lf 138549740404776) (lf 1204359) (lf 1204359)) (node (lf 12349415590) (lf 105015306240048) (lf 12349415590) (lf 12349415590)) (node (lf 62127843434513) (lf 108858631045132) (lf 62127843434513) (lf 62127843434513)) (node (lf 9445859000902036996286) (lf 8117477217419641045042) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1946296333) (lf 12482723892) (lf 1946296333) (lf 1946296333)) (node (lf 62125695672337) (lf 122609506025552) (lf 62125695672337) (lf 62125695672337)) (node (lf 8389402717) (lf 9002857866071852417044) (lf 8389402717) (lf 8389402717)) (node (lf 3342661) (lf 990899677409542212) (lf 3342661) (lf 3342661))) (node (node (lf 1237141) (lf 1135026961187078234) (lf 1237141) (lf 1237141)) (node (lf 94905178124558541550665754) (lf 801715503818473480) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 62129453998121) (lf 101162317971492) (lf 62129453998121) (lf 62129453998121)) (lf 927831143100301328)) (node (node (lf 1564827) (lf 1004411578487455764) (lf 1564827) (lf 1564827)) (node (lf 40136939708425) (lf 882786895388639244) (lf 40136939708425) (lf 40136939708425)) (node (lf 13724936101522781798452) (lf 828760191729549360) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 9664380944))) (node (node (node (lf 4630814725) (lf 927836086473228332) (lf 4630814725) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 891817741525762098) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131955422773392) (lf 120953259130892) (lf 131955422773392) (lf 131955422773392)) (node (lf 3211529) (lf 7453367412465659838520) (lf 3211529) (lf 3211529))) (node (node (lf 13892968591) (lf 6443155508) (lf 13892968591) (lf 13892968591)) (node (lf 33538930286643) (lf 666607512983797768) (lf 33538930286643) (lf 33538930286643)) (node (lf 12987084341976450695248) (lf 9002947938064399990804) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3359063) (lf 8117504252211544850506) (lf 3359063) (lf 3359063))) (node (node (lf 1946378251) (lf 1004411577682149384) (lf 1946378251) (lf 1946378251)) (node (lf 68723570860085) (lf 9002812823478508863496) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389501035) (lf 108858631045156) (lf 8389501035) (lf 8389501035)) (lf 426019)) (node (node (lf 417827) (lf 105015306240036) (lf 417827) (lf 417827)) (node (lf 1053962173398212802) (lf 114354578292748) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13872528070710125199416) (lf 1098981670956531760) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 756690505747988508))) (node (node (node (lf 13355835527) (lf 94564443029548) (lf 13355835527) (lf 13355835527)) (node (lf 59927477755949) (lf 122607895412792) (lf 59927477755949) (lf 59927477755949)) (node (lf 2007261) (lf 1098959680723779604) (lf 2007261) (lf 2007261)) (node (lf 3178789) (lf 9003002001051137835064) (lf 3178789) (lf 3178789))) (node (node (lf 936836693155233928) (lf 138550948364346) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 33538661720085) (lf 6567707497755597504520) (lf 33538661720085) (lf 33538661720085)) (node (lf 1990891) (lf 846770192460890148) (lf 1990891) (lf 1990891)) (node (lf 3342691) (lf 990907373722501202) (lf 3342691) (lf 3342691))) (node (node (lf 51129237020685) (lf 12818186252) (lf 51129237020685) (lf 51129237020685)) (node (lf 138551150084252) (lf 7453367386077380771848) (lf 138551150084252) (lf 138551150084252)) (node (lf 16040911055) (lf 134148204101668) (lf 16040911055) (lf 16040911055)) (lf 16107724912)) (node (node (lf 100616656707719) (lf 12818677796) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436383245) (lf 111055640854540) (lf 5436383245) (lf 5436383245)) (node (lf 114852675792889672121417788) (lf 111057922768944) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 10469965852))) (node (node (node (lf 11342520453) (lf 100067235512366) (lf 11342520453) (lf 11342520453)) (node (lf 96218744414351) (lf 909835989198389318) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357895706) (lf 7305712375291212873748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178801) (lf 7453376426261984362564) (lf 3178801) (lf 3178801))) (node (node (lf 1243022085866012676) (lf 983126) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 135801968320663) (lf 891787497707962376) (lf 135801968320663) (lf 135801968320663)) (node (lf 16376438980) (lf 134148203610148) (lf 16376438980) (lf 16376438980)) (lf 3424633)) (node (node (lf 990895282651873428) (lf 14966161420) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11953940559313576148996) (lf 936823496263729160) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990771) (lf 93465736511530) (lf 1990771) (lf 1990771)) (lf 8855193839290336739344)) (node (node (lf 57728185999399) (lf 105014501408806) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912858267791) (lf 101162317971468) (lf 114912858267791) (lf 114912858267791)) (node (lf 974959) (lf 7674674294856513683506) (lf 974959) (lf 974959)) (lf 95668786282536)))) (node (node (node (node (lf 1597587) (lf 1080956277062434856) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 108864469516336) (lf 1400875) (lf 1400875)) (node (lf 7584096337) (lf 990902974870536204) (lf 7584096337) (lf 7584096337)) (node (lf 8658034801) (lf 990889781536456754) (lf 8658034801) (lf 8658034801))) (node (node (lf 1171471) (lf 14630469684) (lf 1171471) (lf 1171471)) (node (lf 11216124826914660876304) (lf 122609640243282) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16980353243) (lf 882786897804951572) (lf 16980353243) (lf 16980353243)) (node (lf 3375433) (lf 8117504250012521594950) (lf 3375433) (lf 3375433))) (node (node (lf 10805747849) (lf 105012487356424) (lf 10805747849) (lf 10805747849)) (node (lf 138001394393267) (lf 891787497708060680) (lf 138001394393267) (lf 138001394393267)) (node (lf 108807751456828358694338600) (lf 990895278289027108) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 13087506460)) (node (node (lf 1564815) (lf 1004417076045676564) (lf 1564815) (lf 1564815)) (node (lf 57729796874309) (lf 81370839941132) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121147507) (lf 846777889042399280) (lf 8121147507) (lf 8121147507)) (lf 9664659472))) (node (node (node (lf 107762072748165) (lf 819749698234925100) (lf 107762072748165) (lf 107762072748165)) (node (lf 33538393350187) (lf 945860937054306354) (lf 33538393350187) (lf 33538393350187)) (node (lf 50033618214931) (lf 134148204068876) (lf 50033618214931) (lf 50033618214931)) (node (lf 3375377) (lf 882806689282687032) (lf 3375377) (lf 3375377))) (node (node (lf 44533509398541) (lf 138546787385396) (lf 44533509398541) (lf 44533509398541)) (node (lf 33538661834789) (lf 828737101985054728) (lf 33538661834789) (lf 33538661834789)) (node (lf 12987084341976450596896) (lf 9003001981259928535060) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3391835) (lf 990902975944425546) (lf 3391835) (lf 3391835))) (node (node (lf 10537361555) (lf 990896930509520904) (lf 10537361555) (lf 10537361555)) (node (lf 33538661785629) (lf 7453313342881852227592) (lf 33538661785629) (lf 33538661785629)) (node (lf 8389501029) (lf 111057922768932) (lf 8389501029) (lf 8389501029)) (lf 12215148598)) (node (node (lf 29140078370853) (lf 107764957872164) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058124478159274122) (lf 134148203511820) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255135803) (lf 990899676335603760) (lf 8255135803) (lf 8255135803)) (lf 783712101901647900))) (node (node (node (lf 7305658333200028598407) (lf 94564443144236) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 1004411581708681284) (lf 59926403915789) (lf 59926403915789)) (node (lf 2007189) (lf 828743699055116308) (lf 2007189) (lf 2007189)) (node (lf 3309861) (lf 7305793462074738245692) (lf 3309861) (lf 3309861))) (node (node (lf 5570207763) (lf 786504) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 7674512142180183867400) (lf 1499191) (lf 1499191)) (node (lf 1876069) (lf 93465468026916) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 120953527664732) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280076) (lf 122607894986764) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 882780300735184904) (lf 1564859) (lf 1564859)) (node (lf 1974385) (lf 91266444820518) (lf 1974385) (lf 1974385)) (lf 16913031292)) (node (node (lf 8486322024707362447522) (lf 105014500917286) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315628101) (lf 7248150540) (lf 7315628101) (lf 7315628101)) (node (lf 139105067049149) (lf 114356457701424) (lf 139105067049149) (lf 139105067049149)) (lf 9298140883638609985564))) (node (node (node (lf 2885787659) (lf 11677646894) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260774) (lf 1004418178912763974) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675210) (lf 801722104780570644) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424567) (lf 891820485607211076) (lf 3424567) (lf 3424567))) (node (node (lf 1220755) (lf 138553095848026) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651826838) (lf 74773770305544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047274535) (lf 891810587452260388) (lf 7047274535) (lf 7047274535)) (lf 3219847)) (node (node (lf 270351) (lf 122605478903828) (lf 270351) (lf 270351)) (node (lf 56630151028807) (lf 945830695786921992) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577896691) (lf 846770195682263082) (lf 16577896691) (lf 16577896691)) (lf 7600833256674315042832)) (node (node (lf 57727649128485) (lf 105014769352746) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092566125265038) (lf 990895278289027084) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2105583) (lf 7231970451485188653106) (lf 2105583) (lf 2105583)) (lf 1080956277062271016))))) (node (node (node (node (node (lf 548875) (lf 11274879016) (lf 548875) (lf 548875)) (node (lf 57728186064937) (lf 891817740988891178) (lf 57728186064937) (lf 57728186064937)) (node (lf 7583965263) (lf 909834881834975244) (lf 7583965263) (lf 7583965263)) (node (lf 2056383) (lf 8117450195821876772914) (lf 2056383) (lf 2056383))) (node (node (lf 11476885643) (lf 138550143057966) (lf 11476885643) (lf 11476885643)) (node (lf 26941189365777) (lf 122608834936902) (lf 26941189365777) (lf 26941189365777)) (node (lf 1810525) (lf 8117396136133673811988) (lf 1810525) (lf 1810525)) (node (lf 3522875) (lf 909834884116725828) (lf 3522875) (lf 3522875))) (node (node (lf 5838921751) (lf 138554572243056) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136297) (lf 8117315064743311228936) (lf 66524279136297) (lf 66524279136297)) (node (lf 16577781927) (lf 97863783039012) (lf 16577781927) (lf 16577781927)) (lf 3473789)) (node (node (lf 1319067) (lf 122605479002132) (lf 1319067) (lf 1319067)) (node (lf 126457663250626) (lf 1098953083654569992) (lf 126457663250626) (lf 126457663250626)) (node (lf 16846315731) (lf 882798992701292586) (lf 16846315731) (lf 16846315731)) (lf 783705505771405328))) (node (node (node (lf 2483101701) (lf 9298140890235679752232) (lf 2483101701) (lf 2483101701)) (node (lf 96218878664843) (lf 122610311200816) (lf 96218878664843) (lf 96218878664843)) (node (lf 62127843385361) (lf 990906273405468684) (lf 62127843385361) (lf 62127843385361)) (node (lf 3187075) (lf 7231970454783723536440) (lf 3187075) (lf 3187075))) (node (node (lf 9731956871) (lf 113254932742196) (lf 9731956871) (lf 9731956871)) (node (lf 133603213631667) (lf 122610311331932) (lf 133603213631667) (lf 133603213631667)) (node (lf 1826911) (lf 891794097059708948) (lf 1826911) (lf 1826911)) (node (lf 3408207) (lf 945864780378947654) (lf 3408207) (lf 3408207))) (node (node (lf 12416458889) (lf 122604673597448) (lf 12416458889) (lf 12416458889)) (node (lf 9224227824150620029098) (lf 74773770403848) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181262891) (lf 909834881834975268) (lf 7181262891) (lf 7181262891)) (lf 783720904101576748)) (node (node (lf 6509830161) (lf 1099000914557960212) (lf 6509830161) (lf 6509830161)) (node (lf 12101532530700077006856) (lf 3221520396) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16577880247) (lf 101162317971504) (lf 16577880247) (lf 16577880247)) (lf 927820694518611984))) (node (node (node (lf 4764803079) (lf 11543429164) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964965) (lf 122607492759602) (lf 59926403964965) (lf 59926403964965)) (node (lf 1810643) (lf 846758097832935444) (lf 1810643) (lf 1810643)) (node (lf 3293461) (lf 909828287046959160) (lf 3293461) (lf 3293461))) (node (node (lf 82209907429036952849055752) (lf 131953610063926) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 64324987412501) (lf 936823494652559368) (lf 64324987412501) (lf 64324987412501)) (node (lf 1925349) (lf 828753594659684388) (lf 1925349) (lf 1925349)) (node (lf 3440993) (lf 945870278205522000) (lf 3440993) (lf 3440993))) (node (node (lf 14698111123) (lf 1099000913752653832) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021037) (lf 9002839845076273135624) (lf 139100906021037) (lf 139100906021037)) (node (lf 7449731119) (lf 1098992666072973348) (lf 7449731119) (lf 7449731119)) (lf 1597512)) (node (node (lf 88255274414894044026257412) (lf 122609103093796) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7315480645) (lf 846770192460890124) (lf 7315480645) (lf 7315480645)) (node (lf 16846119099) (lf 936857579513495600) (lf 16846119099) (lf 16846119099)) (lf 85768349843484))) (node (node (node (lf 9740205138888510980100) (lf 94566053838892) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417386) (lf 1004423676336767044) (lf 1417386) (lf 1417386)) (node (lf 1098999269451923604) (lf 990873288056373268) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 3506473) (lf 891816087292264508) (lf 3506473) (lf 3506473))) (node (node (lf 7748434236364146507923) (lf 13825212494) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 747672307484622856) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7852630117) (lf 107756703318052) (lf 7852630117) (lf 7852630117)) (lf 3506545)) (node (node (lf 103914654638229) (lf 111063492804620) (lf 103914654638229) (lf 103914654638229)) (node (lf 614467) (lf 891787500258377736) (lf 614467) (lf 614467)) (node (lf 111225898279995991998988336) (lf 990883184466690086) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 702640710196887568)) (node (node (lf 26940786663461) (lf 1004403883113906214) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929465414) (lf 882806686598234124) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1153060609606975676) (lf 120953527566384) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 774711499716657192)))) (node (node (node (node (lf 1204357) (lf 11275075624) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678565896) (lf 105014769844266) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 44535523123217) (lf 107759387836428) (lf 44535523123217) (lf 44535523123217)) (node (lf 1958111) (lf 8117459203021131530290) (lf 1958111) (lf 1958111))) (node (node (lf 1140957195) (lf 927837188803641390) (lf 1140957195) (lf 1140957195)) (node (lf 62125695688721) (lf 111063493083210) (lf 62125695688721) (lf 62125695688721)) (node (lf 8389369947) (lf 7231970434992514236436) (lf 8389369947) (lf 8389369947)) (node (lf 3195205) (lf 936856481880997956) (lf 3195205) (lf 3195205))) (node (node (lf 12282159251) (lf 131948912312392) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 7305676339897124077576) (lf 1531963) (lf 1531963)) (node (lf 57731273269289) (lf 936849882931986468) (lf 57731273269289) (lf 57731273269289)) (lf 3408255)) (node (node (lf 1826977) (lf 882810540257738772) (lf 1826977) (lf 1826977)) (node (lf 1035941177349128326) (lf 801722100888010764) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727597867061) (lf 936842187961401386) (lf 68727597867061) (lf 68727597867061)) (lf 102264245534736))) (node (node (node (lf 4630618117) (lf 783720899605282860) (lf 4630618117) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 134155384815664) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027440272) (lf 990907372917112844) (lf 14027440272) (lf 14027440272)) (node (lf 3285391) (lf 846777891995222072) (lf 3285391) (lf 3285391))) (node (node (lf 13892706443) (lf 981897974504865844) (lf 13892706443) (lf 13892706443)) (node (lf 1089971177395601554) (lf 134153237332072) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778319) (lf 8117504222524730900500) (lf 778319) (lf 778319)) (node (lf 3162451) (lf 108858899759174) (lf 3162451) (lf 3162451))) (node (node (lf 828750302433935496) (lf 882810539452432392) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1548349) (lf 7305712368694143107080) (lf 1548349) (lf 1548349)) (node (lf 16846250155) (lf 1098986069003108388) (lf 16846250155) (lf 16846250155)) (lf 13087637548)) (node (node (lf 303139) (lf 122606955348004) (lf 303139) (lf 303139)) (node (lf 7181393995) (lf 107756703219724) (lf 7181393995) (lf 7181393995)) (node (lf 13872528070710259515496) (lf 990895278289027120) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 1134986279256850448))) (node (node (node (lf 11208302727) (lf 11543707692) (lf 11208302727) (lf 11208302727)) (node (lf 26941055082509) (lf 1004410481391730744) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832787653) (lf 936830091722522644) (lf 14832787653) (lf 14832787653)) (node (lf 3490077) (lf 8117513249515194957880) (lf 3490077) (lf 3490077))) (node (node (lf 936836693155233928) (lf 12483035194) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 31339638464533) (lf 1098953083653816328) (lf 31339638464533) (lf 31339638464533)) (node (lf 1925351) (lf 91266713174052) (lf 1925351) (lf 1925351)) (node (lf 3162467) (lf 114356457898064) (lf 3162467) (lf 3162467))) (node (node (lf 8043618171440365453450) (lf 14965571596) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138551150198956) (lf 846751503716155400) (lf 138551150198956) (lf 138551150198956)) (node (lf 16175194287) (lf 1098999263142838308) (lf 16175194287) (lf 16175194287)) (lf 1335392)) (node (node (lf 100617059377319) (lf 120959097602084) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315480589) (lf 103358119936012) (lf 7315480589) (lf 7315480589)) (node (lf 68727329366077) (lf 108858899480624) (lf 68727329366077) (lf 68727329366077)) (lf 119857237147676))) (node (node (node (lf 9731907719) (lf 1135001672419835948) (lf 9731907719) (lf 9731907719)) (node (lf 26941189349415) (lf 122608700719172) (lf 26941189349415) (lf 26941189349415)) (node (lf 1794139) (lf 6789203541226405904404) (lf 1794139) (lf 1794139)) (node (lf 3457325) (lf 9003002003250161090620) (lf 3457325) (lf 3457325))) (node (node (lf 10182836931262867980292) (lf 14630469718) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669479) (lf 828737101985251336) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852564517) (lf 120952453464100) (lf 7852564517) (lf 7852564517)) (lf 3342709)) (node (node (lf 990879889489084564) (lf 12818645004) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663171) (lf 909801898767892488) (lf 1663171) (lf 1663171)) (node (lf 140753663541456) (lf 828755793683021866) (lf 140753663541456) (lf 140753663541456)) (lf 7600815242275805528080)) (node (node (lf 31339370061863) (lf 1004418176765280294) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405666967755) (lf 945857082320945164) (lf 131405666967755) (lf 131405666967755)) (node (lf 1056891) (lf 134148204101680) (lf 1056891) (lf 1056891)) (lf 774711501327269928)))) (node (node (node (node (lf 1597575) (lf 927833887450136616) (lf 1597575) (lf 1597575)) (node (lf 11342758024) (lf 105015708942384) (lf 11342758024) (lf 11342758024)) (node (lf 6510223433) (lf 108858899480588) (lf 6510223433) (lf 6510223433)) (node (lf 8658067577) (lf 8117504239017405317170) (lf 8658067577) (lf 8658067577))) (node (node (lf 3020038157) (lf 589876) (lf 3020038157) (lf 3020038157)) (node (lf 62125695639569) (lf 1099000918584492112) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510321693) (lf 7305793440084505690132) (lf 6510321693) (lf 6510321693)) (node (lf 3162439) (lf 107759388131396) (lf 3162439) (lf 3162439))) (node (node (lf 12416376969) (lf 1135039055815180400) (lf 12416376969) (lf 12416376969)) (node (lf 94905178124558541550600218) (lf 828737101985349640) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66527500509225) (lf 1098979471933243428) (lf 66527500509225) (lf 66527500509225)) (lf 89619862126608)) (node (node (lf 1826971) (lf 909832138022010900) (lf 1826971) (lf 1826971)) (node (lf 57729796874311) (lf 909808493555515404) (lf 57729796874311) (lf 57729796874311)) (node (lf 16980549875) (lf 882803388063301680) (lf 16980549875) (lf 16980549875)) (lf 119856431841296))) (node (node (node (lf 10000343173) (lf 981879282806980652) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 1004411580500721714) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16107839632) (lf 120953527566348) (lf 16107839632) (lf 16107839632)) (node (lf 3293449) (lf 7674728341350577111096) (lf 3293449) (lf 3293449))) (node (node (lf 7600842263877932630150) (lf 119853210615860) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638579237) (lf 74769206706184) (lf 31339638579237) (lf 31339638579237)) (node (lf 12986944728738600452128) (lf 945837292856688660) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3424599) (lf 936859780415881290) (lf 3424599) (lf 3424599))) (node (node (lf 3959660571) (lf 909832137216704520) (lf 3959660571) (lf 3959660571)) (node (lf 33539064438813) (lf 6936804508817045258248) (lf 33539064438813) (lf 33539064438813)) (node (lf 8389533805) (lf 108858899480612) (lf 8389533805) (lf 8389533805)) (lf 1335348)) (node (node (lf 1368227) (lf 122607492284452) (lf 1368227) (lf 1368227)) (node (lf 981897982089117834) (lf 120952453365772) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389615731) (lf 891820483057057840) (lf 8389615731) (lf 8389615731)) (lf 94568469331996))) (node (node (node (lf 11208417415) (lf 1080958476085690412) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416781) (lf 1099000916973879352) (lf 59926672416781) (lf 59926672416781)) (node (lf 1810581) (lf 747678905225494548) (lf 1810581) (lf 1810581)) (node (lf 3195173) (lf 101162318364728) (lf 3195173) (lf 3195173))) (node (node (lf 114359947894920) (lf 13825065032) (lf 114359947894920) (lf 114359947894920)) (node (lf 64325524299813) (lf 6789068426640514777096) (lf 64325524299813) (lf 64325524299813)) (node (lf 1925315) (lf 882798990016725028) (lf 1925315) (lf 1925315)) (node (lf 3178857) (lf 990907373990936658) (lf 3178857) (lf 3178857))) (node (node (lf 51131384569877) (lf 14965669900) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 7674728314962298044424) (lf 516155) (lf 516155)) (node (lf 16040911023) (lf 828753594659766310) (lf 16040911023) (lf 16040911023)) (lf 1335416)) (node (node (lf 127004935774343) (lf 14966161444) (lf 127004935774343) (lf 127004935774343)) (node (lf 7315628113) (lf 114354578391052) (lf 7315628113) (lf 7315628113)) (node (lf 114852565098911132447113276) (lf 945870276460675120) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 138548935098396))) (node (node (node (lf 11342585993) (lf 102266258800686) (lf 11342585993) (lf 11342585993)) (node (lf 131403384971431) (lf 1004413780866187334) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439179) (lf 7674647256766074994708) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244337) (lf 7674737355146901635140) (lf 3244337) (lf 3244337))) (node (node (lf 10182836931262867980292) (lf 16912449622) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 909801896485879816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892455) (lf 828760191729549348) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 990895282853224596) (lf 134153237331980) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 125357547602052) (lf 936823496532164616) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852679251) (lf 1098971775351783466) (lf 7852679251) (lf 7852679251)) (lf 774698304234946576)) (node (node (lf 57727112241161) (lf 122606687453222) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125297862) (lf 1098979471933243404) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 115457138689183988937637950) (lf 828760194950823986) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 783718698971414568)))) (node (node (node (node (lf 7158066364012550996100) (lf 927833888658145320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 122608834625584) (lf 32438747504683) (lf 32438747504683)) (node (lf 6510223377) (lf 111057654333452) (lf 6510223377) (lf 6510223377)) (node (lf 8658034785) (lf 990889781804892210) (lf 8658034785) (lf 8658034785))) (node (node (lf 3154255887) (lf 786484) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 1098993770618060882) (lf 1466419) (lf 1466419)) (node (lf 14832853149) (lf 882786898073387028) (lf 14832853149) (lf 14832853149)) (node (lf 3424585) (lf 936857581124190278) (lf 3424585) (lf 3424585))) (node (node (lf 1319061) (lf 122604673400840) (lf 1319061) (lf 1319061)) (node (lf 103916399583387) (lf 909801896485978120) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925227) (lf 103361072824356) (lf 1925227) (lf 1925227)) (lf 774711505823563816)) (node (node (lf 1826959) (lf 1004418175557320724) (lf 1826959) (lf 1826959)) (node (lf 44535120437257) (lf 81371108376588) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147479) (lf 882806686598234160) (lf 8121147479) (lf 8121147479)) (lf 138548129792016))) (node (node (node (lf 1105927) (lf 102266124582956) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 990896933328093234) (lf 26941055131661) (lf 26941055131661)) (node (lf 12470512451469747699730) (lf 134148204101644) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 3457297) (lf 9002893914660080746552) (lf 3457297) (lf 3457297))) (node (node (lf 82209907356971112272592904) (lf 12214403126) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 33538661834773) (lf 846751500762972168) (lf 33538661834773) (lf 33538661834773)) (node (lf 843877) (lf 81371109064724) (lf 843877) (lf 843877)) (node (lf 3490139) (lf 9003002010946742485066) (lf 3490139) (lf 3490139))) (node (node (lf 10537361547) (lf 105012488110088) (lf 10537361547) (lf 10537361547)) (node (lf 68723570810925) (lf 7674674271766769500168) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389500973) (lf 1098989367538040868) (lf 8389500973) (lf 8389500973)) (lf 12483584058)) (node (node (lf 88253503491431971867082756) (lf 122608700391460) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436432453) (lf 91266444738572) (lf 5436432453) (lf 5436432453)) (node (lf 16980599027) (lf 107759119401008) (lf 16980599027) (lf 16980599027)) (lf 8855220867485170778140))) (node (node (node (lf 1122313) (lf 1080958476085805100) (lf 1122313) (lf 1122313)) (node (lf 59927477723149) (lf 909834889686761540) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443482309) (lf 846758097833033748) (lf 16443482309) (lf 16443482309)) (node (lf 3326245) (lf 7453367414664683094076) (lf 3326245) (lf 3326245))) (node (node (lf 12013707411) (lf 16107044936) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 8117233999950018412552) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315726437) (lf 93465736462372) (lf 7315726437) (lf 7315726437)) (node (lf 3408241) (lf 1098999263142936668) (lf 3408241) (lf 3408241))) (node (node (lf 85837127663780156267462668) (lf 107764957872140) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564855) (lf 882780301003620360) (lf 1564855) (lf 1564855)) (node (lf 62129722695729) (lf 1098969576328527910) (lf 62129722695729) (lf 62129722695729)) (lf 113260637192270)) (node (node (lf 8486285992611741450374) (lf 122606686961702) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241689613) (lf 134148203610124) (lf 6241689613) (lf 6241689613)) (node (lf 141304224719037) (lf 1098992666072973360) (lf 141304224719037) (lf 141304224719037)) (lf 1134992876326617116))) (node (node (node (lf 5033271307) (lf 119858445107246) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664260750) (lf 990900782491205702) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8191345281055680184474) (lf 9002812830075578630164) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3522871) (lf 9002902928456405270596) (lf 3522871) (lf 3522871))) (node (node (lf 10537312389) (lf 16107044960) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 74774038741000) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6912794663) (lf 909824986230177828) (lf 6912794663) (lf 6912794663)) (lf 3375485)) (node (node (lf 221207) (lf 860278798225293332) (lf 221207) (lf 221207)) (node (lf 43435608825863) (lf 990866691792273416) (lf 43435608825863) (lf 43435608825863)) (node (lf 16846332147) (lf 9002857878166480322602) (lf 16846332147) (lf 16846332147)) (lf 774698307187736592)) (node (node (lf 31338833158153) (lf 122606955397162) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092016033906830) (lf 103361072824332) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2105567) (lf 9002857882564526833714) (lf 2105567) (lf 2105567)) (lf 100066832859176))))))
set_option maxRecDepth 524288 in
private def p21697 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c3435d46b58e1a1ad2352c70d0d491a0638686808cf71c3433d46d38dba1baa33bc6f10ced18ee378863a8ca71bec32946258df61892357c6fb0d5d17de38885f68da31c3c2fb46cf8e1617da261c6d10985194e36784c28ca31b54261464d8da6130a0c2c653030918c63288184801318c4004462d8c5a0022314c629001118963128008895b069425484bb0d8a1c0c326813702b61c042dd85d30d861c3434082c706290c4e1ab8312862b0d5c18a431786ae0c5a234c4ad08d111ae256846a88db12b423643e7895e0f9a1f5c4af07d511061b484409f1712a425c44b5895212d225bc4a9096d0c9e1ae83269e1712c47854f5d836e3d727a9c35d1ea53cf60d38f3c9e63162c7984f1789d63c5a78cc0511e313c9e1ab8f269e1b0d847864eff89423bfa13ec36104f90a0e1b0828287ff12cc1ff422f837208ba119c1b9046508c60dc823088fb12c423e43bd86de0ef21dbc36f076d0ed61b783b487f312cc1fc43f789660fda1fec4b307f90be61af82f885fb0d7c17e42ff86be0bfa196c35d06590c961ae832483c306dc0f041dd836e07720f1c1b703c508d60dc8234855706ec15542af83760aba222c3710889076e0db81da871b0db41c642f786be0bda17dc35f05f50ace0dd82b2855b06ec15642b183760ac211bc1b9046d0e2e1b6838a870f0db41c3438986da0e221dcc36f07710eee1b783ba890b12c424244818962120223fc4b108fd120e25884829c8f0dbc723438f86da0e3a5e5c1b9179505de0dd817684ff076c0f0850304fd1ae636686b88cfb1bdc33e4f898a9e15aa7c3c1ad01a93e160a0816c9f07036c7b54f818c8e1bb21c7c05b0a120e3a7bfc0b1015a007a1bac36306e936be6338daf02a62f627bec29105261e6a7bdc36101523c327bcc14b014a06827bbc1ad025d0c9e2e28326897b12a425e4f758a96152426d4f7386be043417b4f718b5e3dbe36386f58dee1bd27b6c3c707c2308a7b5c363006603d47a183749ed3188c2f34f678c463c947ad84da86530d741944f65830e0644097466d8a4a01f426182210daa1a243364f63831e066c0974f619eae3d7e0d4819102e13d7602781e09eb7141c28186149eb308941934f57835204ba7aac28f1109097e12a825f174d3d4e2e283289e4b188c7924f518db618de36086369e9f043417e432b86ba0caa7a5c35d0b8a0caa5e5c531011608d25e3c6170b1e174a5e1c1ab01a50a061b08280847b2f0c11e8bc70482300211ecee5047a2f2a5e1cbc3179e09245ee4ef184a63bc228ec4e30a3930760d9807d04450f1660e83c518160f1c61b43c5983a3d2c1e28c0e9e9b0e8427183749e970f2c60ecc21183a0f746034f49879a0f2474a46938d821a4a7a3c0dd00620b6c7898f459e1e03d2323c6c10c8d3d0e34a86498d1219227a0c3dd07be2b32740c5091d013cfe30c85b90a6e123c2ea85670e021c0c36f4f3d8952188421484ba9e7719a432a4f3986da12cc1c74f378102088233cc22704520eea06bc6fb0cf1034606b818b01a13cd614687849e673ccc27784eb1d353cce69684e71a5d3cc6072844485c70d641714f2b8c6a1a3a154c01f021e0aa417d46718e1a19c2067c18d033a033a77ec6c51d6f1c0c32641df836e077a740c1b71df9306660c8e8f1e563a0260ccc1907920f1c6154c199d6e0f8460c4f2f8b8612842f44f2d827211d2795c3cf078e30221fdc4b3016a0fea794cb5716ee0f845634e8b9d163a3c1ef8c2a9d170f741f18c08984f309c76583e11d151b2e36686ca9e4f16f409d83149e4b152430a41778b160394157417582ea061c0bb4f2389ca0712790c0690dfb195c31ac6fd0c6915be2a7856e9e3f171430a4f1d8c46179278dc2031be13c6626584c5071517362e685949e2f06bc016825d038d0dde18f81a083871574218411d803600341bb402f805e06cc12284f10385044e08e811303413c5606e80f69e2713bc16d81c69e2303dc787c65b0c8b1b743224f0d8a9e0a02785c5c309011ac63588251049e2b32358cab704ae2bfa2b9c36f0d6115b62b685fd0ae51ac6298808b07711986358866087f715641fd4e5f86c209fa2f6c4b30ab20ffa2f5c5eb0bf217b236bc1bb1cbd1a6e25983fa8d2f1b0434d46278c4e1a5a358c6fb0dad19a637d86688c5f18bc35846d989f60e12315c62b0db11a6631586988cc71bf4331427b86c209ea784c6fb0cc13c1e1b583769e0b1b2431fc6e50c7d3c0e0d5816e821f0444087801e9e03042c084801e9dff170c0a184809dfb016c0f043039dfa232418188129dfb0c1418487fe9df73be45e1825d1ae93be6128824f04762f2a668cba719e6092c6684ef79aaa33d412b8bbc9deb09741288bde9de3095c11f8d7c9cbf037c2c082ae9c8f04fc0a183ba9c6b397c72383e11c69397e1e783c91c7937ee1f08e5e9be306bc0e142b5856a37c47788d23056e37fa15acdfb059a0ad41648d089ddb3bb416682c919e93bce30085f902820ca2778c2bb05a233e2777c7550e260a3c3994df19be237ee6fd82c105ae33da6fdcd17057a37ea776cce305ae36a26f8cd0b1be20b147184eeb9dd21e9c3d2c90f083e1e923d3c4170836100c3d34ee988321074203890a9dcf014c02b81a0956b3b9c55a8023004e2e2a55acee715a200b455a4ee7804a00ac0188ab69dcb092412a825b19a1) (q (ReplayFast.packedGroup 6 0x25244b1895912ce24744a6895306ca06d416180db008e020425d83fd80121972067c401033a184483183fd1e0e00e406784098f421e9c48584090f45419630381950892114c240506386be0d84830c50900b6078a82dc4cf0026078a4fac3ed0ae50e36028838c93cb0d741af80e50b160aca4f0c42b01a927763ce8287110926a62c082ac92ff26a44f289e113ba0b0c4bf82b720b527ce07a8f0f097527764ee89f30c2218044fa856b0abe22824fcc03120c114761c984fb0a3927964f281e506ba0d7c15682ab2012160406c897f13f20b6c01884ef20c33d140e2505f838e164c82cc6d30cb527964d4905906be2794448505d80723c1a4f2d05f06be228c18689e5060e1fe282cd05913c20d7c82e505fa0b227841af89a920bb0adc18689e4a0b704944f2505986ba0d7c15690090b0225fc4fc82db1351415e1af836120ab013c0ed4d73885635ca829c3570b761b3a7e2c897066a23322c4cfc51be109f60dc81b704f916162c4858485c31684150830505c141462dd85d4a09f321472682db1a1d3fde00f8f7f1fed413601881bea09702540d1815ca093167c2d74fdb81463f6a351c5fb0c1215aa23ac6cb0d4612bc0bc8474a00b122c2dc861b034a3f541a09004a01b069c050900d0979171e0a685c70901401e30d9006a08f0294053801ea08b04fc09e904380e601bc00f4135812204d40ae4f4b868e3d2a75ac4890756101475a4fef834e104c7f75041834e109425e503f8b4a041c17246d18d061b4281ec65f0ca140ee6e683951b7d40e66f58b8503f6354281bc1ff19e140d679685d8a06740cc81a8d1303f6369281ac2090406338a819cb17168607f457750318b420b92817d02f04ba095c678502f97b609445dc502da05a2f341288baaa05b097412b8ce2a0572fd41278d14a05335446f5824f18753cd62dc8f34a04f167c2d85025827a05b2741c3c50dee3a0c1f08ebc90df14ec29b886e8fbb125424b84890fb9408e1ae8141034140860a0832aa03f156405a83fc9ae333945e782451ae13ffe0838ffe9f5316f47d447a1880a107c20b87a09ea705047a9501d812a068c20f901b9faa19e678280c283a7156479b80b5050219e40e881d3071a0ffa80cc0b103b20a0207ec0fd0206007a80bc62d0c5e1102807d00f028e0aaa80ac045039940062ac9000a02709ec0cc82fea01f05dc80782ac8a5f14bc11a50118b721752807c589090140361f486ab8d561b222d3c2f70b4e0ac2805c2a11e4d402606f82aaa00f3e2c802cf2d0ba5223e050809f111d3cd630d8f34a0073dfc140447f86e20dbc23f5001816a0a027ffc5a505c53ff61fd8bcb1e6d3f367e686a89ff7051c0d04ff58bf617f47fa4ff98c9e1a12256c49909593fde1138e5e9feb073c140819905f93cde05a8f369f6b03ac7da4ff39e5a3e2a7f2c22b1fc93fc62e082349fdf02840614fed9f8a0dd27f5c1a902d93fa6311856e9fcf18147d54fe5854a007a18bc137062d3f8e09e813f003d1af61128268862f0cec18b46a78d7a1a9a7f0c3c91b813f7e080816c9fbb0eac7edc54707d116162c2861484e3151c1384fd98c56195a723ce4707fd3f460a08fd09faf1a7c1d24fd58932186c2574fd3844a17e42fe832b03263eaa7e8c2251f56181419543178b760c5a350c6a10d913f3e07f80fb003d3f3635b846c9f9701dc0684f97813a06047cb455384f60a042a982349f9304dc7e3c15d1d6e1b1425b4fc58cbe1a527e1c6710c793f0603b81ad1f623efe0cc812e9f7b16f41d58474821f043c17e4fbb81460faa7dcc0a91f613ede2e384849f6b04cc0ad4fb386f61694083846c9f6301dc7d7c1ad01993eb608682fa9f23150c7c84fab844a397a7d4c13b08e93e9e11b82669f4b08741334fa381522f0a7d0c0ab17853e7e02781de9e6b3cd42574f9d8286120a7cdc50907193e660d4810102dd3e5e18b821d1cbd3e560548e5e9f2702a47a34f9181420fa27c7cdbd07aa2f627c6c3d317a13de60ae8efd095d3d9e2a1837b07d53d6608c81a09e9f0dec1d24f4d809a01e27a4c6cb0dcd3d1e2a78e5e9e6f156472f4f358baa3cb636a86c49e4b07dc6784f238d261932789cda71b3e0f845e64e8b8d9e1b0a026c04b009a06826b9c54d07f91b062dc86c0984f2f6c6f5824b1ae51c46056827a8e1f153c13e470d81ca162c158470b836e3d9a336c1b30cd90aa61af82a884ff06dc13f470386be3d3a25cc61f0971173627385cc8e033a2c61346fb89623de237bc3cf1e911bc60148f4c8dd71704792425f84b6097a372c3611eb11b8e14b8f348db306bc7a346cd8a4e3cda33cc36f0cf11b062558f2c8d7f0d9436c468b80623c4a25dc1af1e4506fe0d781be84e30d6c13842238366088a110c1b3044112be25484ba85cb0d6417241cd836207320e5c1b103950b9e1ac82e685c30d64170427386b609ca0e2c1af038907060d781c0838f06bc0e342a3836a0a8a21fc369087d0e161b2838488eb12ac23a43e9895e0fa2343c68b0d0d19fe345867e8c9f1b3432746ad8d9a1ab2351c6cd0d7d190636686408d131b34351465f8d12197a31cc6890c71002636080088d671b0435946dd8dca1b8a355c6e50d551a8637286a08cdf1b9433746b78dee1ada34fc6f70d3d1b5638187008d7b1c0c35e46838e061a0a367c70d0d9d18c638686308d77) (ReplayFast.packedGroup 6 0x25120eed063150a0f1c26185330a4a265c50341c388ba070c4ea803503ba250482b821103ca294c0e285ad0cae18ac28e41dd806a0e4c101895306e9070e22e839309f615e40da836306ba0d7c1b081c305662494023852703ca076c0ee8013099e08dc4d68525078e19344e28697070a0ee2293c4fb036a0d8c1e389c5132e26b429286fd0c990ace308860120ae08442b589b11372157c2d68912838715e41ae835f06c21e9c0f2820303b6077482b84c30026133c29282371255033e017845d06c6418c0e189c1146a2a140d7803513ca033c53d81e50aee071432a865d0cb61a4c36986f10b2a262429a865283870e4c0e180cf03ca0acc4ea8081806a0202159c0cf03ca27941c984fb06c60d741af83610f4e272c2bb852703c6133c26882b30032037c11b897b135a00cc0d985251e460dd2293c39306c60d741af8361007e004c00a804f0566249426a86f1046e1a344d681b30a4d033e1ae835f06c2076c0ee8015019d1e9e01a839301033fb40e2402f805e1e9c49980809243195c315851b0abe28620e1d06306be0d845188a35136a291401a862703b6079449e84ba8103418c1ae835f06c2248449b893b136a291401a81c3099e189c0ed81e5127a37c411c8247010124f60f284fb0cae18ac28d855f1429189e0e184cf006a0d741b08013009e08dc4968a010406189c1238df0838700d41ae835f06c207740f181e50026013c49686271be208e412381c292770d741af8361055a0aac268801503c524861ae835f124124de1ae835f126d24ce1ae835f126624de53889a9146124ce831835d06be0e4c490ca3513522a223d3c35d06be2abc4d48a42805f00bc34cc45d14d10e161f2838488bb2aac1f0896e805f00bc3d3869914e224bc82b81e508ba263c018803a8d33418c01a869912822a1482b82110726079452982b71fda12ea34cc0351312418c1e38533132e1a6428f852512b224ac82b821113fa280c2af82b7140e0e4c0f28921038d1a661e38533098615ec34c4533806a2624831893714ea14cc82b839303ca260a34cc35f06c21a640f281db03ba415c00984cf12760eec23b83dd12791a6634c83e112391a6601a898920c60d7c1b0804f03c6133c4ac8df10cae18ac34c855f0d7f0f844aa46998a360e4c544844b14f5130e1e3803506c626240da835d0986194434c865f0d7e079425d8df1056e08e412385331796280c108892a8d7f418c1af836103b6077482b803f0026133c499893707720e4c1f286be9313418c1af836109ee13ec0f1804f126514ce303835d0c220d7c1b0823912b2133c29981e3002608ba4acc35d06c208e41288247046227f2017c02f04061e9a017d063005e296c4e08a85128b25141e38a74928b0e8401a9063132e281c1238df10cba195c31b862b128a157c50e494586be0d8428d84f703c600fc035402f805e1e9e4de89d507c2253237ec0290736011c3d3462780521bf2017c4fb0736011c8318611033a009c0178a6d12b2251432a865d0cae281431386370c56265c35f80690a360ffc05c855d082a10c453149599be209744af4953804e0e6c0238958805f009c1cd8989005e0f8437e8df1048e254a37ec39b008e1bf2017c0270736011c50786fd005e25ca4c4c4fb1312265c54783c912e5265e1ae8361132714c4045823693130f841e389890116259a4c4c35d06c208dc11785310472260e6f88657144218ac4b1c55f0a35256634a863900d525160238247127f1bf46f847a78c6e01aa293c4fb06ca149a010c97f20c6008426e84f306c20d7c26281dd03ca078c027835d098e004c11b84c9002a0acc49f803f128a1e9c542845320ca29fc1dd83cb14e925164e98aaf15562834224845b048e2a6c36c89a28f4f0d741b082370f4e26b45098a01141e114c0138945058a282c25d90590b991e9e27d8365036625644ec89d5136a251422d85250ca625ec3d386e9058e17324acc1b3073613ec1b2802712b2292455884490a4a091c54f8df10af640f24acc1b309f60d944a28959058a12ec32a85278c4e194c35f85270a4a0f941dc8a8e92b325140d98a4508b6114c2928989147e194c16d86e90b9925162bc8577089228f249fc945128224cc49f8925125624b4292836509f606bc1238579058a194c32a81c092433f6428d490b8a4a194a3d0c4cf0771033e26882b2804325fc06780211e0d1bf637e806a87fb1bf46f841c3845e2802040c231140100ee06d82c313e50086831835d06be0d84005800d001e008401d803903b6078c0f284cf09a213dc11b82b30102070c5418a071326270451a84e5048a036c1618df10cba191c07b815508a629fa0e1c35d06c208dc1fe89a3133624844bd898309ca0e6c02382451be2195432e86570c4e18dc315838500d2146c1f280b903850ff61ae835f05660d8411b83fd124a24ac496824501b60b0c0df865d0c8e03dc0aa845312790ff61ae835f05660d8411b906507760ff41e6807f0f4e1e841cd845315451e860d7804706ca0d741af82b30f42189406e80db088a28f23d3c453139d02061ae8361046e25bc4a4896312b224744a6808107360b0c02383b909760f9432a86270d7d1ace22086b30cb91e86319865500d2025c8268df10586139452143fd932e29d45048937138a28e41b281b3048a01f402382c301b60ff4826408192de))) (q (ReplayFast.packedGroup 6 0x27ec48d8a49074200a401f891909f212fc26084a709620b1c1ba868d0d2a1a4435786490c721b4c03589d51302037421f80f10882054409c80410a1a16442e58493094a27c2035c4b3130d010e27e84fb0896260422a89f10982143c092891101ba246c52483a1005212fc1ba868d0d5e1104239843f0d2a18e4324891909f2129c0788151008214343ec404180da01ac0d1804300820614236450f92ca017c287491b807e13ec27e891b12162594167885a9237217c27d84fd123611644fd491b807e0b6c42d403f89f613f401f812d1252217c27d84fd1236292425f802510b624d432e864713c611244c049e381ba03d249ac2030389246e4f18033097e246c1ba86950cbe228c2868934923713ec27e803f074204b449449198966246c1c7891893c7217c01f49a5a0b207124d0c9eb133b08440278948933300c407a4987946e0e3c4f1403f807e143c4b24981896627bc1c78a7c92cb13f427d86fd824222ba376c1c113f5143e0748f62807f00fc4ea84fb141229f4091891112ca037427e890b097e03d432286470cb61a4437686fd13f6116452483750a1e24d60e2885a8dfb12fc26086fc807f00fc488893512cb00c442d4935807e24440cd860b05f613ec27e84f71ec628244f58a371eba079401d885a807f066c30582fb09fa13ec48584bf09ee216c10081231252009c0e2865d0c6e24d44f5803f0746252a01fc06b007e086c0f0493589660e1a494c4b3126a0e3c494494b943a29e2485c4b314a20e3c4f348af89662592319cf090c65217e092830e90b712cc51a473185d20ab21d7c4b109660ebc1d688ae8a3b13940fe851c870706cc26f890a861f252c090c121061e1cc422983828e63048418783e313410e0e1f08990861f048422b845b070504864eb807b930225c442d807b134a0c3c09089fd15390c3e25984fd09f628e2090c121140e1cc427281af096212cc187851f076904865038731005a139432a8df114b608044a1812114a90c3e1b486690ca630742bd8577061e291c5188ab280f701ec42f898690c70ba40ed485f80f60f8c1f08a2708c2286a42dc981140e01ec4ff473184ba0914508407b9302183c2ff84b30ad601ec4d283db085a267203dc60f0bfe15ac4b8845700f50e0e1f083e314cd01ee503826714e21954127802d035e12c425989fd076e0ed403d80130a3e133c79c89990abe217c431885b0e620f8c54c83831501266632f84e5035e2a9c54e8a8707be0da427d8a6f0ca211942bb8ab29303260422b899894e300b4272824f03fa37c2535c8d1051e21da534c5ad109d298e27e804503ee072a52dc4e51e3529362728df094732a1c1c789f692730e841c9839d14f2282449c4a3589fa13ec4d5c9ab071e270a4ccc999079e26924c0ca391469244625984fd09f626041c789948fb31f642468910939712cc4e54a3988b628e21c1c43d07061892524c4b309fa13ec51fc9e9071e29724fdc4b313f60e3c54549f1896613f427d89f1071e2a0251cca39147e0f245334a3f879a28e251ecf490acd28e654683df14c128d64d083cd133128c62c08a2181be0ac2492c4f11249287630785ff096615ac216462f8c5e18b2509cf6f0b6527ce2ca815113e5061635b81849417014479c4a09896626f24fec4b109660edc1da801909aa11124b8c9fd12e1281e25884b3011614c41de4a038b020ac24fecaad07c229ac22983e3154927ce2e584a493b30c641a749d5896227124e9cf810b2909c60518270939f3d0c07845699e9215a2368c5bd0da2402a1fec0230176093c1fe806c93970e241c3800b098a3c1a4e2c3711e61270616d81c49227146c489806892cb25941c78950937b01441c449b58c3617624d6c1b70429268e02d8f9a93373dbc2d849978c463c7a4c7c30b05f9258e1048962931301240e5498384ba1a2a4bfc97f058a0b1c568497f95aa0b6c576497b9e223c5a23ec5c308f9054e0a981c79e22071a4bbc23312e7133c0ef496f8a620eea4b5c34b04d525660958955823606824a9c1430909000e001806a929b0f3c57b494985d207824a2c4fd202924f61e78b7092770ba415749379e8a3c5a499c08901160caa497c4c7098a0fb41c580130771249601a81c685470f1c4b940ef81b603ba002c0050545244e14781ca88e311c42204697929a0a7c34b84f109de24da34bc69712be1e9c4a489e512d600d4489802103ce25522bac5750559244e16d89130389248600c82aa922703747a247a786ba0d7c80446fd8b5a164a34bc35d06be26a44bb462789aa0ab2299c25d1be1149e0348f510a3514762b1851a89870a1c441445d89f6146a1c2c0dd1e2a16542498440856700a41ba8f2b00d102460488624805f0d741af83610462416c1174021804200bc15984e509c626f2159ca6909e2274a017c021005e25fa0e1c55d0a3507062d688a2819f13542cd402f805e033c49d81c10386274c1628a42838724ec831835f038627044ea89b5072615e415d82b31372249429381dd83ca0c320e1c93b20c60d7c1b082c5006a28d452283930c4e076c0f2893d1be2094450a41c1937a0b1451840cf805e418c0678a5b14d226f453684fb038224bc1cd8203004e24840e241c1a0c6296c27d90570422079450c8a4d04a2157c2d681c11fb21462067c02f20c6033c2bc845d0386270454281dd0406) (q (ReplayFast.packedGroup 6 0x2abe376877a95573bac21a8aab155b157c6a14aab9dd610d46a246a99fae1aa2552c07714152a8e58083951a712a7e23686b50d392a7637680770ef52a6e68a855f1a252a1e42288430fd30dec42347e78fd22a1c3f346a18d4212f2546c31f010e154a544c31f04692a1e1bd87ea950b0e6c69b4a8381523eba540ce3b07c22fca53fc305107129f63f2828d105929460d68a5114f706640664a7987360e8473e4a778ab602ac7c34a758ab210ca534c5bd1d15282e416828f0ef113d624783ab1d79095627a82551415296e50984bc94b3073c4b2425584aa13cc69583e11771294626384c50c22287c066851d0152156a12ac6050bfa179c12a8d1e946f16842d9425584aa213412a8a3694930a444084a478ef20a5c3f24a3f9ede12f251cc0a9122528de29b8850946b18742d085650b661bd43704a31815209ea505c4f51aa11c4636486dd0ac913d638884f4922f14fc48b44f593de13d468a82070fca213410d85631a8a27b469b8a0b09e634b41c98842941734545348d548fe31fc43f985110fcd27f6288884293ef20c44f5c83f066a2142499c84d0fca144c42744f589ea1c464f7871090db2fec1e38bf88e631cc469383cf175d1cc61f083c717651c462af884c89eb27bc27a45d19416398a27ac4c709ea13cc69685d10e2227f46a247118ac627da2e8c4f31a5a21342b18d450ba21c444fd45d19a42132426389df19be1cc44f58d0689eb348426484c70c0a17f427a85e71aaa28c42e885631a8a24cc5dd8d3d079a28d22e8c86d0ba228d62298d4c9463348441882c105b2341c5108c52943f061c0c980cc94373a6c76183c9187d1c4626384c507de2f2c2ad87110771284607082ae941730041e48e6893ff0f4c1ed8bae8c6700a41d0804514c618cc03449fd926627ee69e83c9177524ce30283ef12660ee24fbc39d10ad27c6028838a93df27bc12a8253177527be5d682571a4127b61f98f1893cf131c26289e693d70c4441f491383560332347c0450d1a1a543478f090c7218ac48949e9851e146a4f3c27703be278e009823293bf09dc118497b805a25ea49bc02d126d26ae13e8ff68cdb092c33642a989b20aa24b1c4df12c526862458f34933b104c806457ba05e40a2256c3350959159e2bd85668a1f069428744c1834e130221fc48d087d24d627289348a6700b429941538062054a4cbc35d132d260e0d789829333028c7ee498f868a3f424c3c13b1f7912e62068f66844312a425c41d584960882088c11103a926060138a5a928b07dc4a24965821a263a4a8c1a51fa91bc61b186f08d9b06cc366468b835e1a2a4a5c0ab1ae524a62588efe9237061c0c980d292330e5c1ce8d2492230d3c1aa81410659242e81981f9040e2bf2110c07d0a4a0882171c5a105c522ee35583ea91670b3c1698b00915f06440c4816e90b714041c547ad80aa068220dc417083610643d641d583aa0bf23ecc205041640da37ec8e7081e237237dc1ab014e0682376c295108515c637686fb0af60e6c2b846fb8dda159c5ab839716b91bb637d857b0dda15c237dc56716a51bb62bd83a31ced1a4e6a183991a6915c62b88e8c8af70e7c2bd469187260e7469846798cf20e4c1c88ed08cf33ac41ce8ea28c2713f40e5460b8c160b0c16d8e188c1732d41628c768bff17fc16282c3195117fe63a82db1c2516462c88e2305b631ea2c8c2c5058633022bdc3a1072a3a7a2b8c3a3073239ea2b3c56716ea0e4c5b14567873a0e445b245518b0a0ac228ec4b301560682287c48d1f151436298808b09420eea27cccaf1a820b6c76644f78aa2136a260c28f013e10a433c8f3c897f14e430c8566894f028420a854307d511ce0448479077511c62fe86050bc911160d686fb208612c47fd443f82720ff60d2815c875f187c813427f85b60b1c4db421181ba11c20e0c6f50b61067e2c0893a830b00c478881c482a70b3c0e2407b943a27b44a883db13ed01ae1128f4a807700ec020c4b3135500ee03589fb008224a401384e5007624d416d82d110be242a01dc03b130201ac4fd8369008224a4013865d0c8e1a4c378818508b60c3c16d89e280d7010449484b300f60e3c03583a108b2061203dc4e5008224a401f89df02a627dc4b18fd900f501ae02089290406139450f83fd115d00ee25883711e6201ac0cf80411252080c013803a833f11341874185896628fa0a9c3a108b227a203dc0411252009c10184e50a6622ba021cf0f13310106504894b1412010452c89c300f622ba020c6fd141227ac4e185ff0802183c2b88a1f009e010c2688613033e00c402082c3059e01ac48582e904220ab418c827e8083158c01f84b3116622ec205804080f7010c26884e500f6061416a803104b2054a0c2c4b101b2037422289808087282c02189c280db0b4c0e04043941627ac03680430df901b60c2806b00da242c50583af14ba116437643af941622bc1f08a86830b282c4f5804f007e183c0cf819b0c1606d414f812d12160bec0f081e303ca270c72f84e5056e281c53b8367030a27ec37e8031038a195422589810af60ebc32941858382242a078c82908162082020c4e503fa14747ec81c4807f13dc27e84fb008224a4505803f12c901b650589a0807f13f427d8041125200fc27b89eb10b6010e16182cf00d6267448540418a1e217c27d84fd0086) (ReplayFast.packedGroup 6 0x3740c246798cf23a641cb8e7e90a721542028852999333246a181e71ac933260fe81f31991333610481f103f63332531cef914c5388e12689ee9c3312847ce4e13863208c26c4c54d085d360e217856c838307043824d538c3e12f269ccd391aa61de414287849aa71db469ccd3905220a2c4164d398fca0a1c3fa4d37888e1212692c3410cc134167f989b4995f187c2c78cae8bff16442ff839b02f1334e083846a995f12644a88341206931462118a348da30d643684b01839e085254dc20903f62a6a2c8c59115372a6c6288d528c17182c6a38c4f058e34020bcc17916012f166578bab04762f12657c24f047e334a51ac5111469314616382db1a09305e1c88d2a8397108c0e54c019f9a0faa5f5c07709852f063488d428d13103430e85110aca1a247a74a0b8986282a5bbcd890726360a5bac41d105e21542ac840d10b12db633c8e908d231a4469446358ab202a460e462996da08240fe8af880d301a431a862896db350c0fd8b7495db188425e4ae58c4212d254dc59118a117fe2ff8aec8307060c1f54a7d8986282c4264a5194ea29f4426497f87420e6c69241cb8a22072a373ca8d034110c619181a08397188438884bc81e3072c078807708611b8671a8bf517ce0f1c5f54677970a2db41e78aca8cb32d141f08abc886329440e543a788a6116c2248cb901ba3b52109c4531d51072e10980f1074e156426181ca874f084c07884c7098a156c1d38ef904ee0dfc10b43a7842603c40e5c1cb10990dfe09682148533196433b82988397072c2618559052a1e4c12782511562103421a8c2a83970dfc2af84c51536282c2ac89f112fe2abc422826d03ca137437083a70a66195478484311aca072c74f43a78abe282c2ac897f074d1b862af8a0b0ab225fc13681e504ee2b921d3c43118510dfe54d805f06fe0dcc505855912fe2abc2a0884f0c3a14442b283a70d131a24373437f898a2a6c505855913e225fc55784310dc1072e1bf837d03952cd661d8c0f0726305a370c6e11d9e0e4c7504a9b95363be42618277042d2a6e505855912fe2abc13681e509ba085c13b8a9b0abe2b962188c291b1e14cc79d81d49537156410b81d110b610c45bb8ecf07363a824f3c84513ce211a4f6cc3b159a0e6c60b49e786f6129a4c4cb851d2e0e54757497f8d3a214c20a877a904718142fe83490bd11b8674785631d2d1ad60d384bd017f3c1405f469f89fe262234ec427081a1df22f8cec118760f2474b43e781c632ba078c4ad04260f9c1288ef9049e279c5e081e70be229d42ac895501e21a7a2f8c24f04a229d42ac81e71012101c2168c2a87cf213453e85590fca211410981fb03fa12b42a088430d3e01bc42d8a87108e101c1d2869d07ce1a9435a85f10972060c236469f885a03421f3c4070d3a1a7c35286e107ce15941e78c1481e320840788c2b13da305c1bd882282f325fc57282c31669058654d8ae082bf057c0bc816095370b0c5994a47849a09441278c008cc312644a88efd02c112b65248a471099095630d84ac8427095410980771536198412a8a63098609dc10a4cfd8f1a0c143c44cdf852a1e7212ac21315360954308860f149229d40548a6313ce2a3466f80cb1eb1337e5248a75015233760d680d296e3081c0f78ccc8427198454d821b04262dc453a421381a22924261821304ee298a3b7c7750ede336e20887728987130c14a82890f09336602b81e0983b06b406a4ba590260a4c4824a63974a298a576cd3918960b1c67e4ab191be0a543c849fb93f634b2555cab10af60e4c5558257175d2ac65d882571a6d29265248f7d052a1db2330c12d0cc127fe4ff8d2d07aa2eea556c8df14ef0a2443c4a7594ea0a2414987f492ab237c14988068cc3198454d895514ee2ab410b84c515da237c55882570af61ac41cd8bb094ef131c6b98aad098a29dc2ac8cdb121a10144874aad955a0a2410b84c515da307466e8878983b085c13b8cde92ab33643308a9b04aa255453acc1d1021016e02d81de92ab18443078559015229d454681ad12a92b9e57381f315f929d626289e714ea35cc46f881d91d2102c47f40f181e2207266cccd91535337629d8ab099b30a2414987f50ab210b455646618cc22a6a53accd911bd19863308e1314ea130a66ccaed15d32ba4558824119ba0e6c66c46619c2613143304cdf8af6157c531ccdf047e2eea330c29305120a543b687850f22085c57682771562157c1208cdc8a3713f453186610a352ba657f824115d12e9612b824117492c064bf8b009c27384c2618a4911be336e2ac821703a209dc42d8ab10482337466d83a315d1384e14482950f0a15643c88793081a35ce6a282571769266e2c7899b0979349e47f88e9120a069c05084130c3e0fac35584bc951b064c546827a99832da45c3839316c132be18d82b0995302ac7d844c389861e6a60ec285110529265248f7d0ee92fee768855f1da52d762af8e8e96af2d745ab4b718ab210b25b1c2a105c52d762b18561197d2d5e659855f1961035621680d49567185c2c785b0953721345598a9a94ff29fc4274aab9aa234dc1c98d2c95372a6c10d807715562a9254dca9b16a71f944188309109d2bde35686f8955b2bdc2b08aac95ef35442b18d44956704b45594aed87e6016c1c54ab394a2282c555c55915552ac66a88a8515fd)))) (q (q (ReplayFast.packedGroup 6 0x152c2a7855501e218241be89dd150e26b43948fad14d21ccc26d82a711ae08f2534c5490a96153c2aa80f1050e1e7c389878909b60cfc2c78581054e235c1a7878f043e35fa394ca690e512a1e1858a870e53153c2a685410e5221e2543c30b14d315342aa82870f321e4c3c687910a8223f43ca47298f0a21ec43a88890e510df62a4854f0aaa0df453148899112220211ec34f0479284e1288d7c8e531ca443e487f891621fa505c2b105fd27f653185548e131c243a849e7880a12da3f4c1890fd126d62548a690a1d21262c7861f1091242e24b8f7891af14ac118485d9556093c59a423d9de208f242cd02d205520be6a9859f14251df63aa82930e4916760dc81b70376404a2abc40b06f6242c25e4555909e15542ce85570efa01dc2a685411e62235c417883b10b2217442a80a301a2100460048d78a9a150442288430816235a3bec5550a9a155c2a0884b1086211c30f877d105a21143bc837b107e242e3558fba8efb10943be459d8aaa153442588430b3a242c2ab854d0a82235a485c6090aae152c485812d1f3e1c0a485c8470a9a152c1c388430a9a21143f2837b0a2e34d40fd8b6491fb028c2058c0091af20b442288471d5220e233cc67916d920fe0d38413097915562aa884c8ab7134426a855a906f1b545e34835906a0eac41b4823843a0cb23f4c19901a516ce30b88d68aab155441845b183c608622aac5570fd204042ae8a510aaa3f042ab855d14a2212c42787e9083a1884180830b107216842d888510946210c28885b314b61bcc0bd88230cf62d8c41f45b18b1e18842d886f90d96125457247e98aae212c20e884f0aba2944552821b0aae1574528830b1072168418087b7109606943108aed0d8e1bd43f448ef9f16401c36386c50be61bd436a85af0abe26d22d8c55d14a20c0418585b10b4220e2170c2a10d8e1b0c33e868105c209bc18948d7834a214a445c5970bc90be60db81bb05f1214e1a084990b1e212677f8f8a8fd327f42d945558aba155c50544f78aaa13da207c40f1801155e2ab854f10991ab61a087b68aaf212c35680a90aae153c06ac55901a91ab62ac86ad0ef2188482086c30d4a279a06ac1ad00ee0352356caaf0152155c2a78559153a30722c5c1bb06e2162c26d45578a9e213442785590fca211442588430a2a09b45ba8557070e211c54386ad03f234d2356c59f0c42296c2d9817d0df21ab425c47cd953605e2396cd35072a34aa394c0a1180116d60dc81b714610816485820520650a6e43c82870f2103c6795829b01e201dc0d6854f098a1cb214dc5b501e20a6c2a78e9e8d731e6414388808b6b212c14dc29b01e2153c2da8e8b01e2153c26286b9035a1ca403b872d8436085c185872c8e530a6c40946b98b6a0a6c078854f13b916d614d884e875b186c78d429b81e2137414d861f01e215342a7854110e2226444b85b5114a1ae41d645b58c3e150424a83ad896a1b0c3528fbb06f6226a14dc0f10a9a153c14d81e5075a16741428e7b081621ea2cec843081621121d6c0f10a9a153c14d81e50612187c3028541075a0a1473d887b0a2e16744438f3d0b6a1be436586ad097a12d40be81a509120fa43dd887f075238621d6c29b01e2153c2a688430a2e0c2430f882d108a1ca41d688508e53187c2a0858f0b6a1be435687e91f750a6e078829b09bb10042b6429d9cf6102c404429b81e20a7426e829b0a9a1ca2396c1e300a60332394c61f0c0a17f435c84b50d861a942cc85e70bca0cbc24e84a311ae1ca43e68efd11c91ca62a08fbb13320dec47746b9890e19d62cc847089bb0a6c14e80f10a9a3cac26e80770cea0c0410d46758c3e19d42ce86b9096a1b0c35288ed0a823eec1bd88f68d73121c24b84890fae23f434fc1431f3119d6471859d867e3c6226ec29b053a187c078854d0a9e1504304888b1012163c19f80a3092a1a7c78881c906021c0c181429d81e2153442980f1053a153414d861f108a0eb630285fd0b321794243849d109212d214ecf2b053a0a6a1bec23301063ec214ec0f10a9a02e41ad861f0952157426e8541108a0a74394872d1086214433a8495096a1b0c3528fdb1f760eb41be86530b6e1674367469f896a1b0c36286710daa09cc12089b485cb06943b4429b81e215342a7855d0a823c8c79580b91e76222435c87f510f60a6c03b86751e123cf479a861f0b4216c437c86f30d961ab433d84bd02fa05ec1f5869f05c93cf630285fd0b1a179c2f2832f090e128c24e87bb1dfa21fa444c41711113cee2a783010fea3ce603b821a8d73153c2a688790fea21ec44380770b1e1ae479ac8751e630c2c10d46b98c3e16842d886f90d723ecc43e4f2b81e2360e2a68d829e4703c42a7882c9e3f168451b82a114b61bcc0bd867b05c53c6e24a84b49e331254788c61f0b1e3bfc25a477d8efa102c3bd4eff8d8e1b1437a86d50b6217cc5e34efd834a3bf246bc8d71332236a77ec4b70d8a026475b843e9df310e42424ed5810608ca424c8491d5f1aac4cc488b90a2221c14288148d4f261c35389989113222c20288889d53028c600c10718013a7e4408285101d1c26202841711ad11d61d585b9202211d43844c0186f616946004e8b850a221273dc807050a21e273bc23301060332584c1fd03ce2c22429c853082e100c42c4e419c9239041c98e369c6b) (q (ReplayFast.packedGroup 6 0x69c30f854d0a821a1425e83050d8e1b0c35b86a5030504c60d3861f0952153430285411136224444c867f0b3e041c1ac80a1075220fc36386c307561adc318889d08d604c477c440f8a9a150420745b18d0e02f42a6888f1202107c2a085b08d0f035408586870d9709ac133835103520d5a343c0d50c120b843398aaf0bee02f42a6879f0f321e243ca858f075e1be4365840907591a1630f8a3f075d19fe44f899d113117de339879c8ab70abc26c8f0086270d4413542e186161e4a05ec6730bfa2a1c06a86051502187c1708aa5034e0c4c05e855b03520d2c2f385e904d2107c2c6848706ae12bc08686c715361e3437a8305075d156e3398a8705c20c4c5528a810c3e1f4c535813706660ca620f86f6817b2a04552861f0952150448380bd035229ac19a85bb06521e34086826706af1844307852b046e28d404181a086530d5c2d08305054217dc33f868705c70b8c0bf8314817b241c552835104d229ac5b1821d01790c4e3398eef01aa1a0c19488c706250ca6302860f0c1206a40a08345204205b4194822b01fe03ec7e78f010ab6408a189c2e101aa182418986850f273eb4368c267063209aa342c673150e2a0455281a70f1a0c1442943138ce62a1c54082e1154a069c180885285c319cc54080d516da23bc3cf896b0ce61da424b867301aa1a0c54387890f1e1da43c98333026e0b942a0860905c23eb4133870d053e1e3c3c48333026e187c302821d132628d418984850d0a1e5c365850e85c31e6c3c28789150e187c2548aaf0f1a168417086d1095e1e5c2b0849d1ca51e4e3cd87850f1e1da4199813705ca187c2548eef0a820c2c3c685a105c21b443cb849d111619d427b8793082212f2477c6730f1e1e245408a8711de0cd42dd8b750dfe2f1c243848b0d3e1e5a5bac78f0c3e12a42a090530b3e1e525b6c6730f123bbc06a86830c221814307860915ee1e7c47781a902820d14810816d065208ac07f80fb1e023f3c0d0855b80a602cc4b2855b055d23be543858f1502187c172876909320d04477879a95ef0354463c34704d5193e0d3841f095d02f654087d3093229ac18b81370d0a1b2c3278951017a0ff237bc1a7118d0f161e28e830dee0f8c1ef8e8693cf266435589e692173cb45e348c7812a242a445c49d11151ad61bd86b5204d098e0dc82628d6b2bdc7dd41cd812a1ad2024c04903991e36463878c881f103c4714b658252086a5b1c333066a1f5a446c0a1013e223259ac5630ac23b8a085c10d0232042a379c6f315652c4e0d38d5295d310dc72448538c3e1f4c42989069557086c10a807103c502fe05f84ae905f187c41748c79556231a557ccfd0f39103e465888711da103c47b47d38fa60a3c3dd4907920e0a3c4434aab851e21d252dc1a70c3e109452d440f8146103a552c8a1051e21c24eec9dd11bd2a7629b888695372a6c3ca4a8195021e6254dc87d051e23ca540ca8111fd2a1e3ce8f5512092a06147888093bb0a3c43c42a98c120aa417d89dd1ee9222e30285fd111519ce03b867294f7028c1394a7787261172534c6171205296665c8d4b05863872524ca811cad28d6043887a8d431a841d241cb8a6e072a4eec01d0561258e1e48c9e8887110c242495598a60b1c68346e79fca1b9c43d48e98b020aba1fcc0ab07f1230630f88fe91770b1463e488989f6258a43dc52b046d1ca60068fa68dcf006415843878a020e1a35cc18914f50aa608882a88d131cec3ac858f0eb91a0e0dc82668cc309a41948236847b0694330410b8216046c11e46739f62029c26d45b191c223d44758c011191136e30886050c1e17f426d437d8c22181430785fd06f9162e7d88555815610b226dc21b042e0c2c1be423d89b616c20c1c8bf0306230206ac0d5047a162c2a78a490aa909e6308860f04ee09e437343778c22183c46b8ed506ed18d6071831b0555015602a838a8b17035411e8d388307167c1bd818308d90a5605480cc8527145c408423d81aa08f42ae855505260a542c58559174a25544048511205e017c2a086891015162e06a855d14a10bf61508ffe847b03542aa823d052a255406a8555174a20444508517061206f40968d12852b08f431a80d514a10a16574823b04a2364c6c6839b162508f606a854b0a9e15340d685550a82182473d8e9f050a08f414a8f9f0b1633243fa8809025a046447e82fd0ffd162e2a4854f035a1554308860f0192298c08c8233053b021c0d042958a92153c2aa8e7714c50a1674f829d050a222211ec80b050a21f206ac609047a155406a84c314b215642a08ab11dd610d42c5829519be14443c68789060a28d412b8c288b1708f42aa80d5098615642a0879b11d2349c1bd88f286fb3d6c0f140d580ee3cc406a4289834a349206ac289047a0df406a888486fb0df411e80d5815203521bec289047a15542a08883110221d4438830514ee14ec628428980ee3cc42aa8289047a0df447f44db8a0608621bec23d0aaa0a244638ca9047a155414488f304da150447488fd155908f62a7855501e2182411e837d13ba1ca44b2830b09b61ae42a787850a9a21ec20980a10c3e150443c887d20820dec45d44db8a92152c3048fad0b160a7c0e4854d0c2218143078541050e1e4c38980a30e160a9c3c4878f0662087c13986730d063c9c1898797026e24a43b4423d8a92) (ReplayFast.packedGroup 6 0x3dd42b54247848e361c6968245181d09064af82670481257e536835d06c2264c4af424194da0d741208bcb12bf297c1e7895e848329b450c8a0513a209041b0882c93a300841378a0483670dcc38083d507a230da0acc5471d51055e0ac8b8d02ae2f3a03ec1b300fa18924b6c96d13a1289e05d852692db289c5538a6712da13bc22c8aa892db25b45538a67024211645548a41160f0b6c4fc4aa792da0f845534a99898e04724d2c3a112e119ce27789a50ce5290606e80db1481289e4b881fd144d290652089d515312b9e20e8ae68de7186c682467b81ba15dc22042e3860a0a842d085bb0de619ec34082e282e706ac0b941478296051c00f45c38b861212581c14d1f6d2bde04483ba95e708040a94ae78c4212ba572c8d713261a6a4b7c08b12dd2ae677381e292ff2ae416d82c518e51cb66c08d8507362c32297c52f12fe1cb2561c12d024a17fa297cafd15e60e4c57a4321864214ba55ccc49058e33ea2c2c5850559161e09b83171ff2412a2c1c4ef20bd15fe2c385830c2902b60568e5e8533093c53881fd053115f62bf857d0c292ac60d1834301260572535c62114d50ece1d983fe94d7069c21484bc91cb2e2c1638ba8878329ac40841f58782239410081f519892abe2828614954b0c143c64a9b9f8a238a4eec9dd0f212a06552878894d71fd4147876c870f268c1408559070d29a613e801f1efe013c14047fd8a221ff251ec1e703f2358a141c1b705052676086812e8ef7267465846ed95621dec37688568ab7213c66f8904878336941e08ce2821306ec084810d0ab5277e0288078936b18142fc856a88871874211844281f3043417f40f389e203744fc400181f200040794527808e157c26f820909f60e6c293415982aa056462f499d99360e4c651464f8c9e203a234ce4108d238ec1c88e4283df07bc1038d648497298c12546cb89e21b2a4cdc61f14d1230630e88c092cb151c7dd49358a56277a487c027126914ce27585328a13170c70c405b8a12016a486c3491ea523966ae81e919e1216e40388e1060e22fa1f9c3f310b50f060f68d56877f30641df83d307b60f0460345298a5223941e983db17cd23965f683e11c6d14a67258e3d07aa2fd2125ccd111ca3bec1228bdc848f091c12e824b19ad091e5e48247175d0f0e29483b4877f0efc1e183d51d0d0efe60783bf1841214e664885291f7038c0a74117822e0682146c80711be0a3443c481d88322072281c04f0a0523be1ec83df1b75214e6768ddb03da356a3e7c621147a2b923c9c8530f9e080c0f58d6685531884154467f8f2619fa388c6210e2212ba473c1ad019a02a473b48e599a2091c77d48d39652080c67947298e5235ac6a881eb17091ca63948aff03da2c2a394c2030e51230e55e83a117cd223e6d28d9f07422c5a446cac307262b2a445c3a1072a3ac2429cb0715f607b45bf483f977207ac5df47d5957207b456547d3977207dc5d147cf9a9607dc6654793999a2c245734729999e07dc6a846fd83fe2c0a37cc0dd1ed51bde2778dee8dcf139477146cb89d2138c6a846b589ca13ac2788e968a07140c0ef463383ee18ca33fc6b5164e19fc57546b58d6a3c9466246b5840607ac6ae4687964e0804575467f840607b458146738aee1652327c8ff051a2202325c7250eaa0a34399460f8c1e2c9c58e83931635183e81d839b074236da2fbce37167e0e8472445b1880a24320e2c0271e4207122a5c03115b1136e6b982511856093c6b944cb99da09745eb4243848635c2195c4cb065636fc1c88dcc899736ec6e383931bb5090e7728d75048633ca264c29f083a106446e44699c820e741cb8e3288872bb42888568881f3ba448743e997b616b45ef432b872e0e746db42e1872a3052154ca3d096d0a7e46f841711fd09ce2cf846884cb08940a083450655060e112834704c904c60a38442822304b410b410b80ea086a05ec0bd0a9a152406a86830bfa1814304813102160c2c0868fad02220a7c207872909b61c342d8854b09920aa400c8a031ed217941978183111a233c47387d105c2192c37e827285c304dc243904a84e718142a086810d4a3c9c1f482e111f1060e2fe8605061618247d68683021a1524394811109920aa400c8a030bca121c7b4832f056215344b2870d09b60a7c0e4861f0c9e1b0c20f86810ce2187c2a082731e4e132c2a086811e4e18144ce83a90bee060c3e745f7834e02547e444cb91162392139c877013e3e9413944c9899613222a5c5b10c12042c4b280bd021a0c2c7d6840f01aa04c426d85490e5204442fe86110c0a183c3ac8901083e1f54264870b0b023da42f2832f11a6152c24381a7012a3f1a2d8c6730f3217dc05e810b021a18244b2830b1f5a103c06a813109b6152439481110ce61844302860f0a82187c3c287130f1e1da43ca835b09921c2c2cf89b511161e5a264c68309921b9c13344db83520d2c26d410b81aa02f4207810a89b70d5c134410b8216136a2a5c13702761f5447d834b1e5d136e2a5854904ce2aac11b83570026049c26d440f95ee04c606a810b02621b2a170c3a90307052c242413181aa182417081310d0e02f42a686fd0262220405e854d11ce23c444f85b1118a0c14481858f14d2150435a88dc826316c434380bd081e04c420f81a70306230c318c5a1060a187c4cd41838b1e))) (q (ReplayFast.packedGroup 6 0xcfc24390110e0e034c36e840101aa12fa126c72f003a1d743aa853912ca1d241b783710efa0934581874d07563752126c72f0efa1d743aa86190a861d0419c8407097e3cfc36f874d0daa11fc2438b0c803b2a7c054836f0a121d3400b872f12ca1d240d583610036135c1d5801d0a9e3dec7c98a6d046a1c94486873b05e206f44e3401d92ca2a7c3a4836f0a121d341d580170e5e02a400d87550a76094c6ea83490efa073c2a940178e5e25943a48017003a1d7429f8aa6803b2a7c126801b09ae3e4c11a84d9003a0abc486424d802e1cbc4b287490eaa093429d825386de14243a6872f07563754734836f04a63082126c9650e921d5400b872f06de0dc43ae8539049a36cc6ea8339163909364b287490e5e14e41b78371049a2a7c4b287490036135c1b783711cd220fc11a8f950c0a254c269483f92ca1d241b78371107d2a9e397801b09ae0dbc1b88b17164e3484734823b154e35f2593c36f06e2093612683391a7a2c7641f8740962f1cbc00d84d706de0dc41218dd5154f08d441fcb0309a70eac3a64017953e1cbc05480170036134c41f872503c23dec2a987550efa0d243ae873b0a7206f4679483f9f722a7a27ac36f09e90af655382bc8fa71f4c101883e961b14e48284b0b8c3e12d223ec36f06e211f2584cc39170602ec6f44ae5812a0572554c59f0e952a7e4b2836b06de10bc1df4a8f88fe1d32538cea11d1e0e4c7674a5f8676414251ec1a7018a18fc3648a6a92cb15644b24a278e8216e44fdcb030e9925961b6836f016a0ffa460c36d06de15341ff48418a9a0fda23fc14308fd20ee7498b5b073639e2143c7130e5e0a1c399470d86d60dbc1e242719fde3f0c1384563816a17b2287ca030e1a038c785415b826e069430f850f0d8e1b0c36286f50d023adc793815b05720b1c81340378ac600da410c3030ff120360d490228e631cc44fd47719c9a351c1648e6a8c9f0f845fb4313844a0c4a2b1c9a3200226f20e6cc931a420b6c739417b82f60b5c15e417b82f631541608c4282f70afc16c8d08806f2084409817b1a7205ec02f8037101e1db420f861f0fea1ecc04f81cc8a0b099c4c983c4806f05ec0288079006e06a4206826b065e0d2c40a864f02de050c28287730ee2122c2b14505901e1414350c48b1019193e0bd8487101e158e3b68505834e20042dd87f90b1e401a206c3451f090e96215856c862314141c6417b904205ea149c24b0e3d05ee1888401144e017c1bc828d1026193c460880b0b3e0a4c35083a502f62a7a188c563144e016c02f837906221032354c84105c620ea206c28d10221fd44098809052610343548964944f15b421589bc940b02ac21580d292ff12941e2482987c20f2454743bd81120ef2410c05b062304b40f9c31116e207ca2b1c0ab19b90e2e4bf838a886313c42b142f185e210c2067c4c7019d1b2e410841310511ad61db83be8b131ad43658d2d09be34aa2b1c0350b1115862b0856316b916262c483748ac33a342b08e969307204c48282970f39245e80085728dc7281461d8a05185228141e98c0c8d571b8c441828b0f351a6e05580a5077107ce1888cc703e6344a188c1fd1479088e2a780bc800b0c440028222810313c4040466b81520a02331c0ab0a9a10ac34d44b9814212e43558a6a860f0c1c44846138c463e22149c5110525097e0868cd884b30cbc711825f19e609645ee45199b360b0c636438b922e34ba0bec51114bd024604883e10a3235841c583db1c0a0f3c7018d9702fa2cb4022892f0c2638044fa8d7882fb02441f08d970a3235841c5817d14e233ea0bec3e107b60244702824114660f8c70383cf1c061954334817d1af214c42b9847307e204a47ac461383e605f4137866b0cc6184a28cc38b09be0f3c1f080911c060f6c70283e31c0e1acc7008d970abe24bc5968cfb1b2e29c40fe851892e70eec21c89728a331acc70084fb0cae18ac28c812d1be616b422a8e0c925f008c51346b387da0e3a21cc96f1e6e0eda1c5c3e11c12024604883e308b6114c63c4383925e0fb4783800b001a1e841c5409187c60f3c1ed8091001a0e0c78384531552385a1c1c45307c60e0c22c8e2087070f8c04883cf1c2a022c6bd83651a0638744c184fb0caa0e0c2bb86b281231124585809107c62b92048cb090872011c1f1845908a638840488d0288730f8c21c84531c1d10e621c84c71e0e002c1f183cf099e0e2c1f684531c292c2e1ed83e308a6385a584c439098e0f8c229905d166110e622983e308721ace2248e1a887310e406e845308b21aca572c4531c352aa670a892f1c1d024606e8369005606bc16d898312f6024432a46b3879e0f8c70a8d031c42386c1dd8577130611bc359493785b624da553c2c505ae0b6c63842bd857a0b0c16a8dfe857b325415e8c7e94db073c1404a678682163c2ec415d826e0cec0ae41d5845e02bc572417d84de0752063c2bb11450306060817d018d297e31084231e3d2906143809f018528661638cf485c70cd4171429d845e020c14e46fd83d207ac58b45698dfa355a147c28f0a8a188453584290ad10836289820c87af0f641eb8c0e940b28141ea83e11d9d281674b83db1d1906ce1e981b2922f25fc70682c3194113a627484e309da3b8a437c3d507c23512435c86f122e21aa141c1b9050527467f1816c92bf) (q (ReplayFast.packedGroup 6 0x1c2a23fc0111e01007e008801e878711fc77b40ad8ae610e41e180ac891b23945de447f849e094461f447d9432338223ac12d002d10fe3498afc814706540514109891e04220bdc32f02f506ce20081b2865b079c37e427984f20cb2209c4e515e5103e008826d02fa3dfa1bbc81d081d0cb62958376847f2464348423b847e1a0c3954049865a012411d42639c1602445f040498092098c39583310e6d10460db8327802e04b433f4049837606e402483270e7d0126024823b065901263ad832d047206ec0dc8343087e012438d44078286127c7cc432d84c61caa141c61b097905f620381b7037228c40be427b98a60ae4683417d82fa101c1418413086505f62088723080e09f4304859d0e7a101c13e81b703721c3c3a787530376181413d8193065a1cfc4d6873706021d5c0be8744882706dc0dc870e8823101c0db81b90e1e101c14185b50e9e11d4208871908261d8223ac1b710a504de09b83288823101c141847508221c5a23ac407050610a420a875e8887340468782b9189d10462088714887f1cac3ad83390e7d102e3e987d5156d0a0e05a85590505101e3418727047f06e4125423b8372101c11d8bad047e335211dc23b1425101e0dc8d70880b17642f785d687fb187c51b40eb81d603b480b43f981562782188c9a306221c0a1f5c34902e10f0601980dd139e0dd21b8c18b032605ba1b7c03900f1055e0ab8dae86db06940d18798817f069424b841f012a02fa1b5c6ab07810d6e5ea8db907c23752199c33316920e6c7304333872a0e4c5a742f1873638ca154cbf307262fa2143c54711f909c659d8393168509561ca83a11c85094e37e8568849b0e846c5421f8c363e2a0faca1b1eda3a241e78c1083e7101410f4197844615aa0adc333091a056a0c1cbc51ade338c1228bcc82e701dc7bb415d8a8e155a084c3ab0d81028e0cb861480930504192401d89fe012200dc6030bcd005e0f981f480231d44008871d034a028c20080170e66125c25b86c30d4a006c3a689990e920db40c180ab06de0ffc2a0894b0eaa1d44008871d034a1d1c00b8759088602f4325401b82ba00743ae4011802e1ccc1ad836d030605cc3a4894b0eaa15143a8862106de05743ae85090e9a028c2448401096a1b0c25484b3015600443a085bd0d9e2aa43ac40118356006c008890d0212408a0b9c15d0eba060c1268741094605ca126c0170e660dbc0ae875d0a121d3405184010ea2087e24486a682e70d240a0817281471d440c1815d0eba0db41b783f90e92028c38e85090e9a128c75a40a38ea21d1c1b6818306de0fe43a4840b002e1ccc0518547034a125c25b86c30d4a0fac1bd874a83071d440c187550e26005c399870d090e1304389815d0eba128c04a871c830705743ae80170e661c4c04f870d090e1d440d3824d03061d244608193096e1b143648eb70c7e087c3a684a30e3a025409c83fd01860cbc1358286843f0dbc1b885c283071c4c3a8824d034e1c3424380170e66060c10f89e70e99087e0ae875d049a069c24380170036135c1b78371160624a411b87410e3a0254134832f1f91060e389824d034e005c399836f06e21cbc1438097148209c431e821f0d4a1d044cc89fa82bb094c0ae81830b961a220aec75102ba1c74243848b151d094e3a8836d06de1004126871307f21c22126c4010852104c3aa82a90e91060e126815d0e3a005c399836f0e1a127c3a685370eaa060c38986630e923abc1784183849a057438e870d0a6e1d5424f874d0ea2186c0c180170e66069c25786c30d8a1a9436a899904aa174a126c24d0eaa094c200870905530db41b7884084a7094c15482f1875a1d42154c751092a09343aa861b02ba1c740c180170e661b0c36286a50daa26642ea82558e920cbc460819303163f7a129c74d0ea2125430d8183096a1b1436a85d506e20dbc5818741066a1cea126c36b06de0efc129855d0ea21c34243824d002e162c32542538ea21c34243824d04a6005c39985450f9d094e1b6836f080210441fc8748849b005c39985450aba1c4c77781a708520aa20c1c36f06e216ec513415d86da09340ae818312961d520aec751034a186c24d80170e660dbc1b887490e1212bc36186c50d4a3adc36a89991fb61d34581874102ba0f3c52f424d8ea2069430d849b02a2172c1b5836f06e21c4c20f83c5095e12943628b031d6e2b943a041838ea2069430d849b02a2172c00b873306d60db41b783710a8a14dc20e8ae70e221b1436a874714be1d0458184a51d560e4c74a40178e7625943a48751002e102c3a34017802e060c38e837106de0934581874d0eba1d443449004849b005c0c187410eba1c744b287510e1209520c1c36f06d6006c00b8183077e1c7439780990ea2125c4b28709034a2a7c26b8371085a3e4c25b82350d8a2c0c75b874d04b210fa0c1c751002e1c7424b81a503061d044b28749080a12dc36186bb130e1d3400ec49d08f9005e54f801712ca3e8c309842c802f1d7454f80170152263c3a08fa3080225943a48751092a0eb436186bb130e1d3424f847e802f259454f87490036135c1b783710e5e00743ae80171f2608d43a88709160614fc55384950c361d341978474802f2a7c00e875d002e1cbc4b28749035602a400d836f06e21d542a186190a7209340e7866b0aa62c0c3a6873b09ea) (ReplayFast.packedGroup 6 0xf1c5cb447f88fe32745708395194d11fe23f83a107262b6a23fcad90736325a116c26d02fa0d84116831f08fe047226dc4db14c61a9c10a81d104ea09b40be83610bae08e403a81190252047418f84d906991a9e09684db8d6215ec35382390dda0e8c21b84da8d4f01dc35346ab858637e2353c6a704720352353c5d71f2a086c0548361047228e434a834c8c7309b40be8275045a18e234ac31f07551a4e800842e860b225c45f830511c118f65ff863d17f102de04180b68d230e74713468f8c0218442b540f793a603da346cb771b1d198e4c48a7916be0e4c5b3424d8e5a198c1268b0e8cc70e4c1ca8b10823f38bc59b83a31c55045608a811f02390cce19986631cb91a264618bf28d0f15cc1df41718326062c0b846838a82313a335c80705221e42331ce6707422d2a325ce3105b6320231ec3a1157d18e623f84088c2b0e941c740d78106035a2f7c30b20c1176617490608baf291c4f745d5884a227a2e7c2d31a45170e09485b5823204722d1c4d90239146606f801e88fb146423e4585828205ba2c1c2cf05a633d22bfccf51dea37ba2beca7f1061010e021904c8997136c2658ddc8903051c2404551831a06740694541859e0b4c6a34525851621c2291c267063e09aa28cc2db0a3113c642c84f08a0313bc01889c089e340b46d344ed851621f225bc2d505ae31b2259c1c506a912c625882cf056e31da258cc85058637d2254c0d31236039c25b446b8292051400f446183163efa22ec35f021a047222bc1ad0152047215ec2bd0a82311a02bc05700a604721dcc3a1040602021dbc087023901661dc83b70a5a120201dc03b00b1114601d850081af00ec06b443b80761612204c03b10190eae01d8958853b00ec14e437b807615421bac03b0afd0c3e01d857c84ff00ec55c424780763d32089c03b022507ce01d86fa838b00ec4cb41c38076408a026c03b0099068601d86ea833700ec254418f80763d6a090c03b0c29047601d81a081730c043ec82050d0d01061458794807f205c3fb881b100607cc40c403b808200ec1e983d512e900ee020803b12e2287449c403b808200ec4b884e302460c3c50e803e811b10ec2d1846a8083010408e845312d9019e214881e8083019c020808d14c2281c12382671065023603380410966229c25883ab1151019e01d8a0914ba010425980670082226a01dc03b060204744b6819b031e115c097403b807602344df89711396270c4a7892713ae24bc4d9408d8076249c0908971024a25f41b980b8807702340e181c512e200ec1f083d5152907160e1808d134a02340e18041010207ec4ab41c38242217c020811d12da12c422a8453088e25845378a731e66299478b85b501ba196c4bd86d313e5023608e896d011a114c49840b9808204744b689bf09c60e8437c89cd08a227544ed827f136d00fe020811d12da1be4549845113aa2a5c13f8a3a807713c4020803b04060e840e280b909e20104259803f0406243c32b862b038610ca159c6570c561172090c18f03360484074812e84ff13b42e7408d92860f8448f407b9136019e1bd88988083118409285d900f6276c0208461023a25b4229812d0b0626fc49384ed008e0e541ba86950c72019c05c840880f701ec16d830e80f704744b684530bb2269c018827f01ba06bc020837906d211842f784f1025a18f42eb804706ea1a34312807b08620acc046897880f717642ea40418bb212cc020864b071e282403d8971061e18f40f5803f0b860b6c01889cb0bde1bc41d0868f145d01062ec827f06d204744b689db0a4a270c0208a0912e2249c2e185230d1a1bc422989be8a4700fc0d886530a46275a325c5d9132a0b6c545463d8bb2251c16d89228bdf176453982db132117560fd8a2e88c317542ec8a57023a25b44dd82db131a17bc2308a4e8bdf17542f74121824225722f7c5ef14a9186600c82348bdf0f844ae45d9823a11544b645d7928e29cc1ca8a8a8bab175408e896d08aa175c4ed82d312f9175e16782d1134d175608e845712d9173e1638f828b07160c01980291245160e4c8802512610ed6016858284ff12c413f89c5076a267a292c5770af2173c4e645238a4614944e38a07135d173e4ea89b6881312cc204842f139116560098078876b2a8416d89cc84ff09fc4d3897d058a262a13fc27f14960b0c4ed403b808a011c01d411d896612c408e83b50b29170e27084e513b516d62bb857914ca2754519411d823a16562ca8975079a2a422cac3e3079625a208ec4c7096212cc1db811d0b2a29bc1f189608b2b0f741ef897489cf08040ff8676824f1694669411792aa0b6c45d40d7810e049c08b40058af2139c2e785250b2a1ba433480d70009167624a848f116d024e049901a8b170f8c6e0456985b631ba149c6830525155e6368c5b058a31022a9ceb71561016602c87ac8a8f13640b74545811614c411943eb82820faa2a1c1a91eca05b22a0cd23058e33e2059c0b3003d14ee20a8cda8883037422045398a8e29ea284c871112e226444881591135087e2dc848b0d9e1b0c10f45018a022aba008c011200513fe008895e828f00440a344f78022274227ac01114d113660088fe2821f004408744d7802213da222c0110889134e00890428983004482244bf802226aa25bc011208d12be0088fce81fb004407e44a98022))))) (q (q (q (ReplayFast.packedGroup 6 0x4263ee88a316161b0c33886bb08ea042444c44758f7214e43e24109914a042444e4287865e0c0423a80d1031a287c35c84010856115c2fc8509092a3c444708885119223d414388ea88eb01dc186435386a62b141e38acc86a70f841e48b6e838b0d4c0e243bd810e08da1d6cd3709490d6e0fd8d4a86a70d6c1e383cf17a107161ad8fe117b9052e0a58f3906a5032e06580c90239052e0e283010ada10041a9830b075a188c7c4814b038a0ef421587e50616210c41c882d108a212c1438846877b3f2c1a943ad909620e4427883110a216841d68f6f15650d4e0a581c50fc90cb6074847c84bf1ab4428425384be06b402b845703bd07c61298ce315de07c4663414f8c4617a20a5c14b0172052c541814e83bb14bc23f82d50665053e0a781dd05d2052c0f281c500b6210c196812508b214bc307847f03fa07ec59982c310610cb6561883084a7094c19681fb03f22c120a7c67f0297052c31181e508ea140c2b5414b825a079423a9057036e01cc03784db021a052c7c980a908ae021c222846b0982053c07186a305f5052e09184db021a06b4037807308ea079482b8615129604b40db8f9f098a133c2b680c920ba0d4c222814b077a13dc4bf44db88ea04640f2905700e601bc0f081db099e3e4c26d845683cf285c0f389b88d6328dc41c4695872e2da20ffc6950d62347c0ff8b4e8d6308041058af08d2b38bc6858203166d1a4e0a284d288d70d74235418f8042063a2e4c39b15f1052e0278f9f20aa13440c7845d0296051c00f81450b9111ae23585c28d070cf43e14337866e1f0a0a5c14b02921722335c14715ed12a63f484a88bf3238c47688cb11ee0a1c44345f78bee379205cc0b9206517de592839b1b9517b624c86f28a07153c281424599ea09146bb435380e60d4c2e1430386ba0472118c303046107160e2856c8baf17dc2eb83a3073e38ea2ebcb39073a2d0a1a9c06f098211ac1a943bd8bf60be430087031f3e043422e8445099e0ef22dac3a315e915061cb839915f9096e12d8ddc860f0c1c436440989e63c1a119c37f04650c1e1e78dfa8463208418388a2845f08c454c822e83e736c458c83a11b55078e6728db104062c620e2c409038a08e40c68a1f0d72096412581b90a82133c26384d50a5613fc0f186a30c46244c0f9834f0152077c18c82ff0cfe0c3441084f08a83092c204823911cd136e0438235046605142a784f48813032c0648259049610241ae831f0b691026125825904721a8c347834f0c261022261cbdb17a20e4c5e944b398be0b6c6da41c5838a09621a1c34311490cf619e833f0fad090e017824284b300bc12c8ce5179e09746d941c584963ee40d6807704721ae413c81c503c5102611881a1069d0dd627586f6861f1a0c2a082d119690a6e0438a8882fb187c7b8904081e316ac1878374805f00bc0be82391a7200bc0be8a750472175c0be80f1035a298c347856d019204642e1831f053900be14d80f102fa175c11c868f14c610242b585fb025a04640948215053a0c6418f8fad005e170a204c54911ae3b5418f85c2853703c40be8bea847f08fc5e08c171a690a16311856a81e308e420480f10c46095e06a856a81e3102434780f102fa175c11c8d39042e086c1428355069e05041858256850b05f407882390812035469c821704360a6c2b585f90bae0a142ec891087f304ac092816e87e7227c2c789008523238c127c8970b1e2382078c0f1122610240d583f902fa08e45318ed5099e01540e286b11cf5071611c821704360c2c14840f1881205f42eb8239038a15b40f180f10a9227f4119800d00263c1c1f9824f1cf506360c6819d019907162eb8239069a102411c85d703c615240be8a6313c607120f1c56b0c460d520e2c40902fa175c11c82170436078c177835501aa07120f1c1e306fa141c2594409881205f47988a74881305f42618a1f155a29d411c821720c20a140178fae86ff131c783405980b20f12170c5dd0d9d095e1d5802f805e062c12b4291805e287c48981ab04af3b54267827e82fb05f453142519a2e33dc1638c44849f093c116c4db111a0e84170403b80760e220bec37f04da05f42eb82390bda3e24311840904ae09d4027822d06aa06a422e84c104a1095e2a7837f05023dec0588251806e19ac1b7885d04ae094434a422d86fe102401b85ed1f12188c13a8f5d098a08b4148905d0a7e2174335422d881217b47c486230ada09b40be83610bae08e403980cb045a0d4c26085c2881317b47c486230bf6175c11c8693021a0d541a783190df21022223c4a5088e2c0a148c81505221e7a349c37f0bda1ba42b686fb1d021a4a37dc66b0d6315ec37d86b08dd317b47c486230bae08e437445ed86fe175c11c84ad015206b466e8faf006e01cc1168bcb0bda10b2355cd150d56322a37dc24f073627b41288bb0849f093c12b857b150a1ac237cc27505fd1bc60c781e0834b06940d187728d2b1a545d744db980a30341cd8ac086ff136c1bf856d1f263cdc217437f89b6184c1bf4639830202fa233c1a70c610dfe23385d704720d541a780750c720dfa375c4d504691a565d883931771122e44b88dd11b6122c788446789b6184c11c85d7042e09d410d83610d2a0d3a1bac37508cd1ba651c83548dbf30442d68c0c8d9f178409046c192c632b2353cb95173e) (q (ReplayFast.packedGroup 6 0x106e20d873e83a3074425f439d927613444a4416782ce058c026435786ae0ffa1c8c39d07210c76176831d02411d2e64782db1cc90bae1758d288077147401d474985b611fa1c4c393165d0e1e483879e81630e1c05880b50711124624889148e8f245c4c947458cfe0ba43e6832c8e7b1cf46334741841207f457d473f8f4a108420e87a28e7b2b7c05d8b9a8e77201c39d87908b633cdc4b78562805300a40198ad088eb072401081b904ea0744113847486ef0ddc20e85b08bdf17bc10b473b852e237a39bc1cf042d0f461e88f8f1bb10f464778bd107a22f5a0c5c193031605b2314c62919da376c1018b208e6733bc6f28203164902ce05780b281f303e4186471388e61c4a397c2d505ae3282396c59d11791cae04a80c08e4f3474623815517591c961e483e11d811c8e7a08b5f07c62b02387ccc1111639fc1cd8e988d1326d47b44043859e010a2ebc0990e1510be3d980950ed907c610c872304621c9410c803f03e2223c2eb868904aa10bc3b683ed0e1d1c96391821910b608640f888068e471a8c3814093834e024a38ec1a91eca05ba38dc61f147e1c6630f85ae8e2f3dcc14343b7805e210a178c083076d09c6331822d07c60f8441d425585e209541384715807e360c2b545d58baa1e22389c3f102391c461f08b5a87732c846768ddb077236ea387c0bb16720f2459e42f19c760bc459c470d810a0eea384c7090e1a0f7c1f08e528e1b2fd41ee8bf08133025c04c87688e171edc04a87788e1338f471c83e317cd05660ac88068e032d1c16d8ad68dfb153c00846e98dd2201a37dc4311c4d1be621984ca8def00fc21746e991c20c2444b45139dda144c3748db487630ec425245ab8132025c3b14451824211442d546f385ae38aa325c64b1a151ba61688ce48d9f038415845139dda36721fbc4d707ed0f5e47183410f950cd6470851311bd0c6e4678335120506ce38081b307ae3a541ed8c0a85d73a441628e04857b0bac18d811c82f705ec15e466193fe19820c4c19103111b2e0b4816502391b06196869a8d7f06ec26c45f98bf2310223ac01f01c3038423a457f82861afa2a4c57f0a911afe24f8f028d5b322468982c31bed1a9e35386c1079e0f8464c43138626099a181cc4d1a7e0b1c67f42ad805e07f421840e391d2160407180e106060ab22c1c58319c6317416d8da88d37228c34d87fb0a2622b234dc5170ff9162e34d8bd10b1636f234dc69b07ba0f7c5ee469b9bce0f845ec469184960c6412c467199ca10c46d546619a5221bc5da461599c631741618d94890b08e424245838b0631041688c6c8bf30b6467a45e9840e07e46a141ab835610321c8c391194d155e2ab8cf0896712cc672448b8916343a2d4c6d10561166e63282db1bbd16563688a028aaf31a416d8dec865b0cb42ab458792b60f84529457f8a2e113c4824549889e204229dc3ed0f4227c2284d01f0d0d06fe4928509037d07560ea824a8a733cdc5e585628a3716a47cf4515852e1e62284c02d00622e52242c5450495019e3b786cb0ede14ec03344839c5238bc1c98e2688af406425f444f8a2a144440943c398d233c41618d98831306240b6433d878615fa002c2c1000909f60178c2684bf0cf412f401184fa004219dc49b06750986017826088570d8422b4415882a3e420c7c1c9031d0ef630b8a6686770cec2c341f783ee146a1d6c2d505ae3232187c02f188231ac12e8b8c85f3020c043811284ff370c67382db18c1066e187904e82b31e441458878829700342ca41099336186c484403f877a287c0ac835f0d72115c068842b007e09fc0a586a3136a3eb417f81c904a60e3c26284cf09a2066c2cd8faf014a287c330869b01a2100408483451f4d0426197835110460eb4241830105f22b0c084889e880712142278482877b056401f86a3025a3eb214ac52306a1039629183bc81bf099c3688236807f052c36889b50d4615b42158159021a09fc1af814b04ce0a542b98509099e131c26a82290342287c7d7825300aa282c33f800f01b2037c07280cf1e0e121401f852f045a198c23f893703e90a560d682670a123ebc14a84028a1306ec06480cb088a021c26088fa89ef13dc5ee8f8d17ad13de27b8dbb07c2377227bc3db07aa3702245c1fd1c910fce1f9890285f3238424588e2821f0be4087427f82b20c2c79c415984fe056479c44db8d2238ba13fc23104fd11f6529824107c2256a13fc27f0c4615ac2a4815908fa1ae47d78f770d36116c370447d84fe188c0a5856b0ada1a3c7c480c904d60d1c2e18a3504cd11d6071811c874b1afc51541e783ce008213fc3a5046209fa1d2c14b074a0d742b685230192170a1d2c3a502b202e41434403814a08da1d2c15902960e9411882670ae60a1c00b8f5d098a4174370428790261ffc400881505c61fe213fc6b9074a05640a582670ae61b8422d8f7682b3052c0ac88c70296056418686230ad63e24096847482b3052c135830d08060d440a5812d143e06340d68295140a0a1c1338319025a085c1c7827f098a13442cd815915862372201c30d029604b41a2814b1f5e029450f818d035a0a541338237099e09fc10b4159915622c420188b1112621cc0ac88b4850f0a1c0d6812d02360a540a581ad0c4609ac133834706ae15aa23ac267042e0df643d801306f90a1e143826b0295) (ReplayFast.packedGroup 6 0x111610a818f15550ace6f68bdf1ba233d4595824505650d960ba87b683ef00841ae835f06c21e3454081f704de283c5008a0d0abe0a8446841f786be0d843c6802100d20a844968a451486137c2af81f680d30d741b08876808f0d9402380090db60e6c27d820913d201a219cc8a506961f0a198c331114a172c4fb83391129110e244848f105510b60d4858488573f9c372441d8aee164a20cca87154a2a02208c01713bd0ace272820313020e6c159428d89ca080c1cd804705190f7e712809117c50f7623b896e80033c3c00040898112170a1d2c62309590dde2fd80f886a712cc25b85f88687106c574433783e210da19ac8951f52227200dc5fb00350c8e39781b883d701140f5828c85370a6c0b743198936125c434431182ee171c80740f78af2036c07b430784961a4430c82aa854720a4151896685f33c1406042f7807e1db2176c03f1b110036009800d00f3005c03c429382420bb421d428d804e24fa13ec6f70859094e007801500f1081e6cc8b1504063382059c193016507be5d38abb04062f6a0f3c07704061cc20dbcac9186a0e6c609419d833a06da0edccb11da20b6c6a141b98e9634620dbc857083a21520d6c1ad07461a520d6ceb107322e1a0d5cb791da20e6c751419d882e1064432419983120a740c481c2832b1d2438741739b920e6c6f1411d9a960e6c69940e7980a39d41e78e7c81c316442af806e815302a4630406986ca011c03440d3866a152440340cd8bfa18142f340cb86320382064c2d90d4d029617b851b1f5901de1a9875080e7039c2af8a5880df045c7128d550586330a01dc08706461bac3674017807604042bf801700de2f0c7d080a480df033403b81190076032c03781ad020201cc0d5896b0aaa032406984c10d7e06dc208871681a7117408e823103ce0a1a065c03b0202005c0d6857f0196246c2a880d30fd21474052c0a50d6903f605885b08197033403b80cb0372092c38f40cb819a0464064803b00ee005c01f84c10b8610ac52880d8815713a479940a998d20e8456940a784be0652024c5250ead00ee06581990aaa00ec02480a7014a03f40b98f77015603240548017007e06743438268833b294427b4195868620c2065c0cb007609aa0c8cdbf02932f6c1f08dea819700fc7d7807700e600ec024806f08d6048c2aa825912662d4c6448e2f1a260b5419b40438962110a01dc0cd008606b401d811906be14740658555062210ac01f80770246005c1bb84f70a5206cc371828d08aa081c3bd867905a61fe201dc0cd00ee010c08c842b00de076c01f8555002e06b40a4819d019202ac01d84f706ee0a3429486e314e207bc2af88108293033403b80430aaa005c2e182410462161a06cc3a50481010e50f807700de06540c981910aaa005c1298149088a0d3411c826705f2021c4b784d301b21cc40e286a70dc207e4021425383721044149422f8e4a0f3c74241df860e1742068c0d1181a30ec1ee8c3481a3034474b83df1db903461f183e11d2503360d6803f019a034200bc1ad0aaa005c02a807300de0404229823b0a8d0156080874108a622ba00bc6b920ba133426384c5007e01dc039806f0aaa11640d681df01a6246c2a880a5015202ac02a825301fa005c22483770952132c06f869283bf1ae40ef82670192417426684c500e601bc0d6803f023211ac3ad838d085a25bc2d8835683bf1ae4064905d099a131401f807700e601bc2aa846b0eb60e34216853903be08bc00b827d04961fac3f687e30f621fbc0ad87f28eb7046483284448d7306b42aa86b90e83116c097471f88221c7a1adc74106b51d6627284e109be35521bac37519e6137c67847578f92125c45e469b986a3b741e78eba8aab04b42aa80d0866b079419a46278da2189c06f4555825a1552349c7f10fce1a4a2aac1ad007e03362aa80cc866b152419a427d8d3609f43f046939d623a9c65386d91a6905260a4869281cf353465d82c31c3d02ce0cc80e70165146628c8788858f39946fe82c7191d0f4e1e98acc8eab1e4c20583e30e511d465af8b55079e2b02396c02f109d1aa60e790008d072b4c3a88b2a86870d0c34145e98d52219a2cecc351592080c5db448b8b3a1cb2100c2010bd2122a100cddb19da08046d146398c720ca2325c28b11090d6e1ad8b7e8c6f123c47c459d8b3a122445c46098eaa227a124c2490fba1f7c24787da8b9f01043c344bf897e1ea424787ae8a4b125424d87c68a3314943fc44bf892a12243d54491969a02ec5fe42f985f203f205bc275016d000e31b8002812700bc0494377903a0dda124c49709210016124800486630cc44f544ab890e0f1219fc1bb0a3103c62fd80f081d70da4075421f8956087a198c331067e2352210cc811c5a05545f243ad897e357a19bc895066e20c2166c02f10610b2e185899c83b3076420e841f0f0107663bf842110c9043e80c81d90c12043a0ebc3ad03ae0b2c2e78c4685970b341658c54875b192c1d68d1705b231123aac1a70f111bce3798771059a0b4468d46f38ee21bcc68746fb8df6342a172c1a705c9066e2198eeb0335075e16782c905a2325202ec1d700b9159630e856481c303841554491893612423a9c39b1d391d4616d8aea8e9f013c1b7474d8ece125c3c541798b22182c1d181788e7f2b4c634839b18c512fe62b82db1989))) (q (ReplayFast.packedGroup 6 0x35c0668ffd007617842ee8eeb01ee0b3406a82930c1500ee06b805706920d2c0668ffd00ce049400d801708e206a40b78193151a397c0e780cb1dd600ec16680f681af019c00b8437002e019c02b834b14fa0d2406b80f780ae0d2c09284cb19da166c41840d783b2075477540cd802e10dc033c285094611c202bc125094605d201dc4370c15006e01d8125007625ac00b805704b2033400d8067024216fc2e28a21056a20c2033c3a50a2620c202bc03b02d6058c7cc403b82da015c0bd802f12d61784311824b0af606a40b7819300761b0202bc18301ae015c0bd816d069225ac00b81a9021a059c14e827901ee40042b580670df1060e125817a81af05ec0b6834912d60c9c06b89350495035e0bd802f00ae0c9c0b4816d069225ac0cc80d70c060bbc17a88a3017202940c180f784ea0d5c2f240d792d605b41a4817b00ae0c9c0cc802f02d2172c0a882e10242092c4578375067a0c3c2e0823505f6035c55a80f683330bcc1608121049600647f84169865a0ba42c1405780ae18140bd816d12d611c40b48165062e0c9c3fc802f065a092c295830680af05b402b85dd0b8205ec0b6896b049606a414d405782da0d240bd802f05da1794090816902ca0664283805703c10666193832d0ff105ee4b5817b002e12b41d2825682f725ac0bd87e50b060c340cc82e9064d0666196817b92d620c20b6c1a9019a06640c58e5f12d605b401d825902f506664b580171a7206641218353106106660d481988307060c61385ad048a0fa21e3c0170efd0ece1fa82e48137005c0344023805e008c04d43ab88f20c921c6c25d13010df6407828b110102261f88324810b021404441c383860d721bdcd0d07c234521b2caa31a5d05ee0bd8830851b2e0c6a7828d1d59071e01881c68643158c0fb41d1847601d403881d0862f015c18b425184a20c84235836385860f7a190c2c50ad1068e3db81a30ef1059e178832081ef03dc10340218042059a044c02101110bc601082f0833300840cc429380420a4a15ec021057900ee010803a81970084065431d80420c721b0c0210e250d7e010845086bb0084367435780421b2a170c02105c103c601080f0822b008408a43258042170a18bc0210de1015e010805681af008406b42ed804210ea172c02107550a76010829c858300841bd41138042044a026c0210099068601081a08243008409042bf856e0b3c63d8c73072631d2152c2b7059e31ea151c2d108d50a8613b83df05b231cc56a83a118f509de15f82c108d509be354827c845f1b0c340822e8093012473741d1804206a42d1401183a20042123c253056108be7d2831682af09640ab8364829305246df822f08a63792117ccf1029236fc6f583e3045d090601080170252091a0fbc99306ad07b600b8518831b005c54040f981f2323c649845319220f8c5c9411184ee417207ccc9307c22e4a06cc225064a064c21540c783ca25dc33f406985da10da001c4ef05b6000a010c01700d218443008361031a031c01081c90221031e00b80690c2218041b0818d0c0e18041af8361088901a603480d9145901a60348a2313ca00840638a1703921834096821701f101a601089b1145207b40fb898505b600c425d865d0c8e195435780690aee19cc2208f150926114c51241f788b601a2063ca2906ba0d7c0638a151352031c50a87a7130a27945118a2d09c216b4169841d0dde197c20989b0818f01a40fb8465145a16b406341f7930a03640368a2c81b31164034c0d904820d841ae82a300d106362b5836a80d301a4347836106be0a9423e40698d3209041b0812d00d224ac1d0804680d304b430886010d3215ac010826f09fa0904271836306ba0d7c1b0818d150201a43c682a103ee24744a0892d0aea19b20fbc6110c021a642b58241004218cc1d080bb0d2e07da153c07100ea007a151c99305450a9600b8418813702ec04d403385ee1dd2015c02b004a00cc5604289910e2054145879e84c319bc13041998316066213bc4c50719003e00a800f00f1084e12783db07c6087c13b8383042509de2298ec8849f2ee4117c24f205e116461e868b045e1124618422f8cb61b4c16d85770b9a114c61a421f843e0f1c1e78c0d08a608ba127c45b1739000e018850113f2000c32e422f843e0f3c1e58c34843f307c1f18ebb08a608ba0cbc01706d505fe13b837c816f02bc1d9405380a602da0acc01705c903b630d821e808f005c02340bf83020ca2023c8dd11c21e441db81a7083e011c3e5896b11c6065c45f8631112d011e44b88e1008e167c46c4047892e1e4404a841f11c2187c43c809f017e054458986c51d6e1b1c35b81a713ba05641118743050a238c14883d7195e0a2438d8329026a3ed429e80ed008e05fc23688d8832f172c12782a7065e065c1528a9a854f0edc15385bb119a0d141528196854f23743c881a7092a401a152cef3054a0a9c2d483b6832f27740cb815889a7188c38a44cd84d6029a260c9b50476188c2f2859709fd12de13e856c835b16ac3db80950ed506ae0d681aa887f10fc25b85410b6912de2e48d30896706a42a344b191c2187c46e44a991ba10a446f449b85b63a6202ac1a900a9123e00b843689130fb413e446b891211ac650448999862e841f18453197911de01a84e5005e07f45268fd914ed11ae66183e11741) (q (ReplayFast.packedGroup 6 0xd601a80ca85db1d1405c40a5821a0292170c4ed0b9d0b5e15d82d31885060623583df05720942049c09312a206042a986c48583005c4c142bd8cd60c9203ec07d19450ad61a7801b06990ac616982d118a50846108858a855f10dc013421189ee08440e242ad842e0dda151c28506250a7629883be853710dc0d9405d80ba2bea149c21b033109e619784cc8093029c1aa8048823f100408f804909b50976426825b807e1de212bc0170ab5076600b855b059a095c0ec823484af005c123802f0ef2069c426842903320c2c318883883b3005c0cc830b005e090c12383010036068c37681d9097a1b1c37a8839109a14441fe4247805e212a121c61d109908d601788508383185c0e085d284270b0c569416982d20eb2108c5730a620d82024c45b20ba13cc22985eb037603e40ba812d038e075c03680488377114c7388e6d07c62ffa0abc26b02ad06c607c8727059e108207fc26b033103a602880fe804f03a4632844d004d03a60d880e9004e33b40dd859b08920ee20ddc44b004f009c6ef845908aa0f42013c1b1004e33b427b845b03763192013cced09ee13bc0d88b21004e196c369865d0c8e19543578dd70aee163422d845318ca166c1c28dd8837718a428041b1825a06c422c8ddf19da13bc0918c651b460b4c6ed84130b5a196c369841d0892375a0d8cdbb06e613da0d7c10d142104860ac836d0fa100a601a8028822311cc19240f785b601640dd40dd88c20ffa06bc2bd06b903365b987531d9101fe2218121104d01f61cd8399196101162298002805b0b5416b846a8007116c224800308b200b40228edb1db201f40888b7c80fb35241018d49186632dc000c15505b600042804045805a1124001845908b6268c0888729156a035c03e8c5315fe355466785770362011403f8d3d07060f646a2407f81ba0da403f862f042101f622d800308b200b4088844913461ca406b8ab5046a116c001845907b20f3412183831d823b0c10180cc805b11240018459186e3b8476b845b197603741b48d4d005a06bc4d181111ad21e4c5c080450a021954357807d0c4a19ec6c8807f08de25bc75e40038222000a018c0170eed000e2298449048a000c01883cb07c6306c1c18c24806330bc76283cf07063ae2001c45908b60914001837904260f2c1f1824704ae00c45d98383176900c607b803084af30b41c18c22848f2e641c18b9681ef102c101838f158e0fb4562400388b20de4109875908b62ad42298245048e0f3c07b825704b6000c5b9838316d5000e2bb825d076a06bc1b4845308b6080c1c68655134619cc29a865309fa142c0018c5884b7095c27c82db070632aa12bcd41070634ea123c759173630e42ce8bb701ba2c1a122c01709ba106a121c4591da63b2c224845b1d8e00c4659423596fa2b8c5c48031170107862f7821a83ab0eec1e241c7838e11640dd41c788a6066c2788449038e1b646888bab07c634520e3cbef1ca20f8c72741bb88a639545fb83e31cb5066e0dd819b08a6320a0cdc19b191506ee5c88c8707c6322a0cdc3e11721066600b802f109e0edc01787791096069c3f281990802145c5a9882f108d06662b684ac831f108c576418383060164380418395de22cc568417b850a05c633a84c082db0df43cc416b9f3e1344123416787de09f20b1c2f91625048624a882482272b8456c82ad15a103fe02583fe81fb0d540ab40fb86a21b441aa40f79d7e122476640f188f20b92065c0270a9500c601880ca81af2eec5cf8c3f156a032c61940cd9a7a32b4065c5010cba191c32a86af05b619cc33d84931e29028e36c8de1017630ba02ecbb7017633ba02cc2cf0545015e32588128077005c2c0803b068e0ac400c85e30a1e116402b84390789015e01d8459068e178c282403b80ae006c1a684590bc6177c02c803b0639016602b84590bc600ec22c85e301460a141798215095a162a02bc0170b020f9c2f182af003205dc22c80590b020abc00c85e306221b5c22c85df0bb606ec2cc84d70146015c1af83f70776133c0784057837616042cc84d701461b5c22c83e70bc6177c2ed805705ca03c4192818f066d015e1f883c4803706a4251810107d6006c22c85890896128c2cc84c1019604044b5801702a2015c0588539086a3bac1958dd718ca0f046dd4057820206a44b5801b00ae017414e40578946006c2cc84c1002e10dc251801b0b321304065805712d6005c125893303b2376a065c01b0b32128c02b896b002e130425640af81ba071a056cf611ebe05c40e840a38bbe176c090405d8312178c457405789460084033812d035205bc0c9801b02ea176c2ef830b115e25ac11d859708b200f4259805701460d7c02e80f080af116401dc0d50b15008609280ac803725ac25180210076019c00d40218042005c02b80cb14fa10cc7758ddd1bb20f8c5eb40218bd603340108163047602bc08940cd803600ec10d40af815e12ba065c471050902b6091821a80af006c01d80570bd6019c0b180fb01fe103c08a4067835205bc457819303a23d9202bc0671fd2019c05683fb12d6015c250803b002e3bac37982cd1ba636b4676825b106902b6250850d1e6e02b2033c057002e1a2421b405780ae128407e827c80af17841a4834b0ade3ff400b8eeb02d60d2c01d819b099620c201dc017024a015c1a5834900ce) (ReplayFast.packedGroup 6 0x53a01fc4d30522238401f8791018623740d3856d08021a1446c406d802e106c15740699ce22ffc0dd83e11cc1007e042803f047615b40348285096e26d4026807500e200dc2528147016e007c0448130809b268c10a4037806e0134038823b00ea1364192819300d901362b6803700e2040411d8075096e071c26c80f7064900de0d48101007e00dc0408141009a0dbc20681991e25020601b8101038e020401b86e11e261d1c1074081807e052c01b804f0e9e1b842038972806f00dc0d481010216046201bc03f03aa00dc0b58080806f0754118810d035200fc08584b70e9e2d4c05a845d04ce050c108896f006e0c820eac03f0462043412982f8823310345a9410b80ba092c08c8129005e084207bc3f10dc1021625b854d050a15b411d805d00ce0f1404283f102160a9c29880f706a209a2036c12306e2017422a82990d4e01b40fa41938ada09f41f8811903a1017601f905d08a6116c02284c70ada09f4034805d06e205dc192405d8ada00fc034805d050a012202ec05d0ad9030e18283010dd2030c43c81879fea3e22061c4dd0326027c2588305021a0c0402388dd034e12f4364863f018a030c02f81f9030d064e01f8790830f1f2c01f80950f210516080871c8217042c03882bc80fb159c13d807d15b903de0a2832481c703dc0cd40d989de0982035c62704ce08ac4904047802e01ac2b68401008e036430988e311ba0c043c881a705061b1c37a88e105220ebc46c40d980d6099406c8327100d036603582650332011c30980d902961d3c08c826b04ce08a413a824106ae101c0ea40d980d60994102880680d7238413788bf0f221bb40238897060a237425481a70c622c4c47186c700d619f446682fd11b101ae03583470b8a061c0c980d91fa6038c2f3426f8e76011c580830b0e7509961db80470ada09bc46e80470a9e0a144da856d08020b5c132815911c6225c45f863111c10b5e47188cd112e22fc17188e085a7029c0a0833085a333ac1018b1e858f0c3c81c42438486213a0f3c1e70533087c2f8427b88b6074a120c31306a90806314812d0401040e081833e83a715b4013856103a63a34604826d004e0a6469441d39a52005c0e9802703660efc13389930da2381454082c305d6118c64d41d39d1e009c746856d00a1019e080806681cb09ec68a40b3859e0adc63e40a3970a0f8c2298b7e80bb08e422980450892116422d803f0476099c4da805d0072417426380a3042a013c0948481023225bc13e806905e2074c05983fe81474174263803904ce00fc129814b048201a427a80e480bb02e410d881300fe0bdc39e805d1612028c5a085ad16fd09de163827707be0b6463942bf86f62eaa15cc02b18910a763d9828b0ed1092614e8266847f11cc38682e48007000c2ff41f982023d5a0f4c35b0e65060e180818300b20d941698c4b072a31220dfc0770d4e07d40ef82d9112e1e2403287f88117020c04583fe82ef064c7234155849217da0a9c15307122cca0a9c39507423842059c0df0165024e24c809281e70554079901f0ada054a079c56d01e5021e043832481e703cc0aa8153802e29f419540f38a1207a42b8812302a604b4234823f059e055413680f303ca005c0bb81bf0d1a195433486cd109a1de442284150d4a1b0c535884a81e70cac079819883d300bc19541778d3a21320a9c77b0722054a0aac0f30655054e3bd8c97072e3272079c56d01e611a411f80170ae20efc13380850a62142406f8a8106d6008415f40f3825a15c2040c0a520a901462af802f109900766aa8261187e0074028803900f207942298ee108b611ac0aa84491db638d409680f680a33a6c61f8123025a396c02c805101023b8c1ea83931da63acc4de83ed07923b0a040c0811d3501460968e5b03f237ba00ec123009e35b40288eb3025a396c0f480590572396c02c81e908d602ac74d815301e6195476d8f09003a0b7416f817707bd0ae6091846b187e0ae40aa812308d609842248e351db50ae62298ee084c313ac373424f849e30ea128cac107a63ca205fc341017d083e1338198830309440c082d105ad01fe107801b041e101c03f420f901e125c3d940bf8c3602fc80e41bd8202150a09dc01b080e23e409d830106220cbc00b8799020206a448185b911ba227c15c88c50616240440780650a2e06f41a28261119d06f6407889f12060cbc425834f033206f40a0820f02de1994243883685730c4409d889f1206101c47c85b906020cbc08081a90572233c0a0890107e605bc2d0848703810ae6171890084c318dc18b413b8276115409d810100ce1164407890111ba145c068413b8202227c09d8067101e240446e83090a2e396400d83f2827723c4188832f090e128c24f890311f216e41308345119e04ec481889f020224041f98bc70b3e11ac38286ff0dea1a0418a82b915650986481889f06220cbc00b87990202212c04b853f12020fcc5e3846b17ee1c1c16782608623227c188810103523e140ba84a30636115422983f31cca0f847394317920616f448083f313362f1c28b87050dea41244784311835204047c28175113e128c1f9831b08aa300a187c8d3041207f457f43078e462b243888b8085f7409c7b7822085f3169c38142f5851a3b7a14dc01705350bce13a82e485df005c53e410f8016043a065c39b1111)))) (q (q (ReplayFast.packedGroup 6 0x11b4062837900620ffc0a2840d0752121c24f8334809301b401ec03d113202c40c6403d913e00ac15782d9097a1b0c352826107ca00f4450807b094d008e142854f004500f61f284b68057187c45140278026043a00ec01d1711008e05e8016800f08240f14005803604b40018005000e116424784c9008a06ac34f843f00fa033416d848a800f0014001829a800b114c0028003080e132400380ad077e092411f4007804e00162478003825a15b401f84b7000600140b282e502020fc41fa845308fe08b43078663005601dc14c83e1079e02ec2938e74800b04b40038003000a04047f5804508e6115401f81bf020206a47c2902502a2079418580ab0556008c03b86a705320e8413180db030a1cc2003c56d035204040c5818909aa070c28f8005008a12dc001815108aa0fb401f800700470a8413b801180d20e8405b40078156228c03b86a7053207d41d080250a16098c0da80ef0af2190c32486510c760d9c0038db90046301a002c00308a612dc2ae8005061a02242a6810103523fac812818b027e05dc11d83ff0a6214b4199826900e20b4a002c4b70a9a04040d4810d1fd6062c0bb83ff09aa14c429681c300e200fc067812d010a09341998663000a1c3a001c10102ea029c13380a700060c2c024810106e222bc0e8821702fe06a40b7801103c207dc25b4011827a0044114803d096e01140bb4003820206a4053816f027a1a7c1b8834b025a01442a7830d20323c3422b839d007e00f422c80d500061fe206ac2ed091607a2028c101035205bc34f8371061a035406b84d5096e153409f81770776014206ac4b7014e04040d4837101aa22bc02481f704cd035608088af00b603da053c0490569014602283c4809304042164031815a03ac0288031020e05d406a8285014e00bc02487b6820f00c402880eb015a0354142802f02021edc053804984b60c642484031809204940178049060202b406a8285090e041c05388510346042410883c7109200c2084c0eb00a202b406a8285014e02dc05d804708a618f2083c1a9090e03ac0248199015a15b420080d5050a0c2c180802f1f0a0cc442888310bd23c4442740eb815a0354142802f10a201240cc80ad0ada100406a8285005e20c41aa855d0616213c12e883908ce04ea056c1d900910146096804980a20664024803704350126028802f033203ac0c3857d0c26029c1aa804705260134024848280a300bc426805101d6006c0d18247005e090c12b8047015a3dbc0c740ad833200bc02382150a22073c2be86b080a30b34083823504ae163c0cc824700a20404056845503ad014611a802f0f6e097c0d180510bd9041e1238235092a00bc4268621065e03ac0cc8047042a06740e481cf096a1b1c362867d0daa042441e814310c21694083903f05760b9a0a1c32f10d61012084c621096a1b1c37a858f0a2204242f9871882731444023410992162c2a075c109033200bc177856d0e5a10041238139020200dc0408f571eca086408281c902de121c58586c70cfa03ac818883882730bbc06a828504f200bc0cc80d505de0a143db835500420b340eb8455036104265b28198816302c413740ff831a0af42c7826481d70b2c2be4057885228f2020c1990626005e07f81ed01d6015c02080eb00ae066400b828b0296167c00d8289068a083c18485bb0b1e0cbc0e084870d3e0b7a02bc017003603ac0b6810903aa015c0d382890612163c16b82fb080e21fa00bc19701d6005c14581390f76015c04a804700ca145c14283270a062b2a09cc0eb002e0a2c3dd80eb002e0a2c44280eb061204e4144401783aa06640ae8017068e051a00bc19701d6052c00b8351041e01040b6828502b605c424e814282bb052c00b80eb061204e62d9816c802f005c10240eb832e094c07587b300362054409858f1026006c40a8199068a05b40d3899b050e0204180880b080e1a8417d40eb832e0cbc0d2816d1026011c075858f09a62052075c80b02be204c2cf861f04a61fd4390817d2082057436386c510121adc75b854d050a125c31c8329102a401c09a8061073604e42db80eb04e5057e409861f02a2094c82086c51d6e125c148815e852f054c14b88f2853b158c25b4209816e0824034426f891e407a128cead1a66329436c8ea4806b00d412883db16bd00d612883d51e5100a60148035057108be13788fe84432cd45fd415982b2088440a87b3045e200200bc017053908ee11d82a6837f005c0df4121802e04820b6c01702d9068e00b81a2835b005c0d64289802e0a22019c01700650b8600b834285bf005c25f42d9802e1822029c01700a50b5e00b82e08587005c3a642bd802e0e1a157c0170ba90a4600b842e84f7005c3854275802e175a04cc017013109be00b8514834b005c0d24041802e0102132c017150d098600b878884a7005c3b6422b802e1de2108c0170f05083e00b878e840b005c3b241d5802e1e120ddc0170f21064e00b879a82d7005c3b94153802e1e520a7c0170f31052e00b879c828f005c3cf4143802e1e5a0a0c47f05860212098cd0d05b638fa072ca9d110502ce35580b301c901460288068823304b400f40f7861a1a8c17f40b796a202dc5a48abf07c6114c5a640b7957e0f845a84089807e237a042c1531c1238041cd8b2c8103043401b81f880eb0c7c17240718946) (q (ReplayFast.packedGroup 6 0x9600088fe803f00043df401d8b120c9c2188b1b03d63562009c26b00620d4c0928512801b00c4004400b8002123a004c00100d9000e02c82b11aa90006004800d0002000c0cc800b0fca0b1c01281ee80171c54009845908b6000435182590496011400181990bfa007425b801f0016022c19680c70ff100960a483cf05a1004e0008003033200340e240038026000c1358267001a00044da8025096e1534142856b0482005c01f835101f60c7c156840300b612940aa40258026000c133821d001a000425581c503ce005c4098613044a056401b4013801a004c370800100a6005c00ec00d008a0a72009c00d003a0a64006801d001207c4009803f07360e844d180e6803b116c02280090ada003413e854d01b9004e00680090026139c0388afe802700340048077000219dc22c88130b5a2b3c49e801c801b12dc0128009001a00042ae804b00c2004c2b683f1009e3d1c2d883dd08f2162405c804d0066095411686630c1e14bc1f08095022a02ec5ac845508fe060c057404f809600240308001002e019a009c0250012012c009804b096e00242b683ed04e201360008806809700940048055004a002405c8453000212dc03f856d07da201c0048291036d0096000830d096e000c2b683ed004a0024006803f08b61164229844900960134127804f1dba0e9c17a8cb9126e0472027c00100fe0f8c3aa80651dc60ba408b82c2809b00041cd804d00fe0942025c4b7004a15b41f6803f08b2116c004800d009600042298449009a01fc1468afb15be1b645bd404d8a2e1d5445182e90bfd012e051824e804b00340258843096e012c2b683ed001208b40068024809712dc2b683ed07e2099c4b780f1001209c4023858a804b000c13d4013804a0342006c56d049600344b784070131003601789f5001a002455d8bd301860e6c5ed400d847225bc2b98bcb029a0fc401782e517990026000855d00be00340048013007204b402580490a521b8415f853b149201441f08e4508ee3c4a025c12d096e042c00480130072000400680c30096240440783090035012e02f8417009600c4427822b04f6058a025c04b009a00040e282670a62037c0528230809b02d40e2858b04ce14c4088404b8a9a00041518016806f1ed40b5882b06762012009c00100f2012c0278411001e1bf42b68327096e026c0748807002604b402e40138002005c2618325035a018c1334009800600da000c0090026000425b8075038900260098009043500060268045000101c64a68ab6800304b400080098062002430980030625000601f8071001200040f284b708b2116c05a85b10ac61cfc237807b07362f4c6748dd10a661954357867b02e611ec172407b88de11640f28abb15d62cac29986550d5e19ec2248b2280e300042ae807d16510026000855d00260024038807b1652011403ecdcf0736022203dc07d007e000403d800900260204042839b079e3712042c3cf163d0206022807080fb00fc03880090026000455d839b008a2f4a03dc56d00e20e0c02680090026157422c8715096e121431183f100f615144188851109e163c159407b84ce264c29182e480c7018c4c940718026002403884b700eb15b41f6806680e300240e240678aba183c04440539b4e2f341e78da0801300c42b6801304460a1402680530011018e0a6896e80a7085c135826713260d1418f82e507e2014a004c22300c60f14026828500060024223835103bd00261e2800900ce0494064406788aa07d2031c04d061600c401f8459008a01ac561801a80a709ac133835100a601d2026c21b002704b4009803f023200c4026803704ea130a009c119006226d422c8453024604b40338f1d01f9002e00580130465008e09d87d0803f384c0d089d88003008c229817b0002087c2b6855d0112007c00284b707e209e403482e5052a0d52011c0010aba022400f821f01a200142b6827d02ce04ac08d828507620d82000c001025a007a000c55d0112008c000866300c312242b6400188b2116c65f824f1aa23b8c00084531db900060f280008047157404480610cc6114c0114061808a0a6200fc21b00ba007c018819080a30aa40238bcc809301240158d9f1c7634340fe8e3d0abe01442b68811008e013407940518dc209f41f783f10e12123c01b828507561292024c45b038d00f616d819a80572d1455e86591672114c1f18b40804b0c1c10587088047087c127869b079a3b0200dc8970092002600487c3113e134c452861b112e0abc4a886c51d6e098404988310e721cd424c82d9012a09ac197823d065218e409a802502660184316864501e9002644b8407000a04040d4889f0046017c0978145003622940de832f133a224444d85a500560abc16c84bd0d8e1adc082846d07360e541c0812706b2098403080630e6a1ce444e808d087a03b44d0805508aa228c290853d14b6193436f808f0011008e002889f00560abc16c8261007a0274050809f113221c42ac8049006e12f436186c90d0218fc03880c1004600c47d588a5037a2254197805080e300dc13080a11132027c438855902a2025c0de8831065e0d1419c889500a316ec7cb403d913e098402888a1007a015a028c005113e00ac157810103520b64130856d006e020425b809b025e11844488105097a226c36386c30d92169435b86bb0c7e) (ReplayFast.packedGroup 5 0xc00d80110042003c0168353000e01a40e6855f00a50046017800303ca008400d8011003610c41914015804200bc0148017003600ac001800f06a600cc00e8863002a067a019c00f03e60b5405440298042003c014802f03ca006c0158003042e16242ec8df103ba195c218862b00660b546308113192e327c0658c9c8023003c0168011037100ce017800f016e01a43388e6301963972015c003005e0084007801b006600ac0cd82d51c4e01a41d081ff0df5000e0108003008211542c083e700760fe407d40418006006c2c0803b001e086c05c81af03f2010440380a9059e223a001c003006b011c00440038006006c01a83a1073e002c0ed4035801e00d2001c003003609fc023804300c201241d181d3008e003c022821705d20e3c31a83b2808b01740224049801e0652021c00f15b20b6c5b0400380360164001819b05b6193c0984035801600d4794400f804204b400d800f0066066c16a8d9d008e047c0058e2a807f01bc01b846b058a2e3c00d82c5012100de16d83628033088416d8b56801f04b4010800f006e006a007c021007e00ec06780090062165436882670032003c4d48b01046d00fe00d805f00b2000c0cd804905b6193a01ec615056e0b3c62d4037848a002c0214033859200f200fc2a50d590016440801f065e075401b804d0c4200141a583470f7604dc43b401f84d60132002c88703aa2214019801f034e040401b8429000a00fc000804b10ea18c400d404d805e20b2025c101035204340e8899c800b001443c403f813a118402f8056806700dc01f86c70dea04e4019403f8852069c14140338852186c2e58b130d921b7402d85cb0b5e17d402a8564803f069c01987c1003e10a43de851100ce1c6c2fa81ca8067069c20f82830d8a1b540198037007e14dc24c83bd003500ce05f801a804b03646f8402180420002011c05901c500060318033003601341848001009e009401188dd084e019403a81c9041a199c320872a800300cc000842900a1000601981a70036018c0268309009620bc0008008809b00cc031890111c2109400582008067052c025801b00c60c240dd8033000a0132019c063061200cc0a78423024220bc0a94075864e018e40580530096201c4078253051e1fd425c88090ab202d414089a300c501c60418086807b0b3c07c40038006345401e8e5a80db060400d40678b1e006a031c00b203d017628b805c80c3126c64e402f805e002202ec44f00a50006000829680b7000407f405580020392029c00110210146000829e809f0004117404d80020b82025c00101a5011600082c0807f000413240378002220a019c0010325))) (q (q (ReplayFast.packedGroup 3 0x81c1018212802b000c1e140118036005c00480210022115400782170042006c1e281b30d66005402340178042006c22c8003007d0056001800f0281004e001800f02c10046001803700de11ac1c582c507c22e3a001c00308b2006c0088003002600240cc801704ce1b4411380232012009c081401380360044017800f00420c3455a82e905da009402986551e12004c00b8019200209f2009c2dd001e1a0c2ab894502d10046008800304d6004c232845f0062055a009c0110026006a008c00f0436085c006800785d218d403582f304cd000e0008003002a00ac003800f0e6e26a435e8125003600c40198034800f) (ReplayFast.packedGroup 2 0x12001c0030605004e0018660802309b406f400f891a000e01080110026003c05c80530036000c00b801480270024008801300fe014c00d80030032049422a807280330084008801300a6006c004800301c1004e00d81250025005e00f855f01650056001803c802700540fd81fd00250056001800f002a)) (q (ReplayFast.packedGroup 1 0x86c00380390812086c003803904ce08540368071025200141bf8010800f002c0094003804209ac10b800702f217fc037800f0d660f3c001400588ea) (ReplayFast.packedGroup 0 0x340008021000e1164002801b0012011c001812d000b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21697 : (runProg 6 (evenMask 217) (s21697,get4 s21697 0) p21697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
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
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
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
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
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
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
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
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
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
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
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
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h70 h76 h82 h88 h90 h96 h100 h102 h106 h108 h116 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21697 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5247 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z985,Z6298,Z985,Z985⟩,⟨Z2030,(R (R Z6990 u70 70) u118 118),Z2030,Z2030⟩,⟨(R u127 Z3252 127),Z7588,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z5460 u32 32) u96 96) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),Z6588,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2344,Z7107,Z2344,Z2344⟩,⟨Z3589,Z7741,Z3589,Z3589⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R (R (R (R Z5748 u32 32) u96 96) u112 112) u124 124),(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1394,(R Z6763 u82 82),Z1394,Z1394⟩,⟨(R u113 Z2632 113),(R Z7220 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3874⟩,⟨⟨(R u15 Z732 15),Z6108,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1773,(R Z6879 u118 118),Z1773,Z1773⟩,⟨(R u113 Z2947 113),Z7444,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4796⟩⟩,⟨⟨⟨Z35,Z5289,Z35,Z35⟩,⟨Z1046,(R Z6370 u88 88),Z1046,Z1046⟩,⟨(R u38 Z2046 38),(R (R Z7014 u70 70) u118 118),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3272 63),Z7629,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5539 u32 32) u90 90) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1236,Z6672,Z1236,Z1236⟩,⟨Z2384,Z7136,Z2384,Z2384⟩,⟨Z3656,(R Z7780 u118 118),Z3656,Z3656⟩⟩,⟨⟨(R u76 Z605 76),Z5958,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1482,(R Z6799 u88 88),Z1482,Z1482⟩,⟨(R u49 Z2701 49),(R (R Z7246 u82 82) u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,(R (R Z4209 u32 32) u96 96)⟩,⟨⟨(R u79 Z757 79),Z6156,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1834,(R Z6900 u70 70),Z1834,Z1834⟩,⟨(R u63 Z3025 63),(R Z7504 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4860 u100 100)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5359 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1080,Z6436,Z1080,Z1080⟩,⟨(R Z2108 u42 42),(R (R Z7039 u82 82) u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3397,Z7653,Z3397,Z3397⟩⟩,⟨⟨Z376,(R (R Z5600 u32 32) u96 96),Z376,Z376⟩,⟨Z1295,(R Z6721 u70 70),Z1295,Z1295⟩,⟨(R u49 Z2515 49),(R Z7171 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3756,(R (R Z7815 u116 116) u118 118),Z3756,Z3756⟩⟩,⟨⟨(R u79 Z647 79),(R Z6022 u118 118),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1519,Z6825,Z1519,Z1519⟩,⟨Z2806,(R Z7274 u82 82),Z2806,Z2806⟩,(R (R Z4472 u32 32) u96 96)⟩,⟨⟨Z886,(R Z6198 u82 82),Z886,Z886⟩,⟨(R u38 Z1927 38),(R (R Z6930 u70 70) u118 118),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z3152 127),(R (R Z7529 u88 88) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z5100 u124 124)⟩⟩,⟨⟨⟨Z148,(R (R Z5406 u107 107) u124 124),Z148,Z148⟩,⟨Z1102,Z6540,Z1102,Z1102⟩,⟨(R u106 Z2180 106),(R Z7085 u88 88),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3498,(R Z7694 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5715 u32 32) u96 96) u100 100) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1363,(R Z6745 u116 116),Z1363,Z1363⟩,⟨(R u49 Z2543 49),(R (R Z7202 u82 82) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3828,(R Z7851 u118 118),Z3828,Z3828⟩⟩,⟨⟨Z697,(R Z6064 u70 70),Z697,Z697⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6847,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2875,Z7322,Z2875,Z2875⟩,Z4638⟩,⟨⟨Z967,Z6242,Z967,Z967⟩,⟨(R u38 Z1943 38),(R Z6961 u70 70),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3219,(R Z7553 u88 88),Z3219,Z3219⟩,(R Z5194 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5260 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,Z6318,Z989,Z989⟩,⟨(R u38 Z2034 38),(R Z6994 u70 70),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3257 127),(R Z7594 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z5465 u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1186,Z6598,Z1186,Z1186⟩,⟨(R u38 Z2350 38),(R Z7115 u116 116),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3613,Z7747,Z3613,Z3613⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z5752 u32 32) u96 96) u124 124),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1409,(R Z6776 u116 116),Z1409,Z1409⟩,⟨(R u113 Z2636 113),(R Z7226 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3878⟩,⟨⟨(R u79 Z743 79),Z6118,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6883 u118 118),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u113 Z2956 113),Z7454,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R (R Z4815 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5307 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1053,(R (R Z6390 u88 88) u116 116),Z1053,Z1053⟩,⟨Z2050,(R (R Z7019 u70 70) u116 116),Z2050,Z2050⟩,⟨Z3319,Z7634,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5546 u90 90) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1277,Z6700,Z1277,Z1277⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7144,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3683,(R Z7791 u116 116),Z3683,Z3683⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z5968,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1496,(R (R Z6804 u88 88) u118 118),Z1496,Z1496⟩,⟨(R u113 Z2738 113),(R Z7250 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,(R (R Z4269 u32 32) u96 96)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z6170 u82 82),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1871,(R (R Z6904 u70 70) u82 82),Z1871,Z1871⟩,⟨(R u127 Z3062 127),(R Z7511 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4894 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5368 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1085,Z6446,Z1085,Z1085⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z7043 u82 82),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3420,(R Z7670 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z386,(R (R (R Z5606 u32 32) u96 96) u124 124),Z386,Z386⟩,⟨Z1299,(R Z6727 u70 70),Z1299,Z1299⟩,⟨(R u113 Z2527 113),(R Z7181 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3761,(R Z7827 u116 116),Z3761,Z3761⟩⟩,⟨⟨(R u79 Z658 79),(R Z6030 u70 70),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1536,Z6829,Z1536,Z1536⟩,⟨(R u127 Z2834 127),(R (R Z7281 u82 82) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R (R Z4524 u32 32) u96 96)⟩,⟨⟨Z917,(R Z6208 u82 82),Z917,Z917⟩,⟨(R u38 Z1931 38),(R Z6936 u70 70),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3175,(R Z7533 u88 88),Z3175,Z3175⟩,(R Z5114 u90 90)⟩⟩,⟨⟨⟨Z164,(R Z5414 u112 112),Z164,Z164⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R Z6558 u116 116),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨(R Z2210 u44 44),(R (R Z7092 u88 88) u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3517,(R Z7710 u118 118),Z3517,Z3517⟩⟩,⟨⟨Z459,(R (R Z5729 u32 32) u96 96),Z459,Z459⟩,⟨Z1369,(R Z6749 u82 82),Z1369,Z1369⟩,⟨(R u49 Z2547 49),(R (R Z7206 u82 82) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3842⟩,⟨⟨Z713,(R Z6072 u70 70),Z713,Z713⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6855,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2884,(R Z7393 u118 118),Z2884,Z2884⟩,(R (R Z4757 u32 32) u96 96)⟩,⟨⟨Z972,Z6256,Z972,Z972⟩,⟨Z2001,(R Z6973 u70 70),Z2001,Z2001⟩,⟨(R Z3227 u118 118),(R Z7563 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩,Z5200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5265 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,(R Z6344 u118 118),Z1004,Z1004⟩,⟨Z2038,(R Z7000 u70 70),Z2038,Z2038⟩,⟨(R u127 Z3261 127),(R Z7602 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u38 Z256 38),(R (R (R Z5510 u32 32) u90 90) u96 96),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1194,(R Z6624 u118 118),Z1194,Z1194⟩,⟨(R u38 Z2357 38),Z7124,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3637,Z7753,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5784 u100 100) u112 112) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,(R Z6790 u116 116),Z1452,Z1452⟩,⟨Z2664,(R Z7234 u82 82),Z2664,Z2664⟩,Z3886⟩,⟨⟨(R u79 Z747 79),Z6132,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1819,(R Z6889 u70 70),Z1819,Z1819⟩,⟨(R Z2986 u42 42),(R Z7484 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R (R (R Z4849 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5329 u32 32) u90 90) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1071,Z6410,Z1071,Z1071⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z7024 u70 70) u116 116),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3325,Z7642,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5562 u90 90) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1286 u90 90),(R Z6710 u118 118),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7155 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3703,(R Z7795 u116 116),Z3703,Z3703⟩⟩,⟨⟨Z618,Z5992,Z618,Z618⟩,⟨Z1505,Z6814,Z1505,Z1505⟩,⟨(R u113 Z2745 113),(R Z7258 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z4303⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6178 u82 82) u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,(R (R Z6908 u70 70) u82 82),Z1911,Z1911⟩,⟨(R Z3094 u44 44),(R (R Z7519 u88 88) u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z5057⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5372 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1089,Z6460,Z1089,Z1089⟩,⟨(R u106 Z2168 106),(R (R Z7050 u82 82) u116 116),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3460,(R Z7676 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z5660 u32 32) u96 96),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1303,(R Z6731 u82 82),Z1303,Z1303⟩,⟨(R u113 Z2531 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3767,(R Z7831 u116 116),Z3767,Z3767⟩⟩,⟨⟨Z671,(R Z6040 u70 70),Z671,Z671⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6837 u118 118),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u127 Z2846 127),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R (R (R Z4540 u32 32) u96 96) u112 112)⟩,⟨⟨Z949,(R Z6220 u82 82),Z949,Z949⟩,⟨(R u38 Z1935 38),(R (R Z6949 u70 70) u88 88),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z3196,(R Z7538 u88 88),Z3196,Z3196⟩,(R (R (R Z5144 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R (R Z5420 u32 32) u90 90) u96 96),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1153,Z6566,Z1153,Z1153⟩,⟨Z2300,Z7096,Z2300,Z2300⟩,⟨Z3536,(R (R Z7730 u116 116) u118 118),Z3536,Z3536⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R (R (R Z5739 u32 32) u96 96) u107 107) u112 112),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1381,(R Z6753 u82 82),Z1381,Z1381⟩,⟨(R u49 Z2551 49),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3854⟩,⟨⟨Z720,(R (R Z6092 u70 70) u116 116),Z720,Z720⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6862,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7400 u88 88),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z4779⟩,⟨⟨Z976,Z6280,Z976,Z976⟩,⟨Z2007,(R Z6978 u70 70),Z2007,Z2007⟩,⟨(R u63 Z3233 63),Z7567,(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z5205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5272 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z6362 u88 88),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u38 Z2042 38),(R Z7009 u70 70),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u63 Z3266 63),Z7617,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u38 Z267 38),(R (R (R Z5534 u32 32) u90 90) u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1204 u32 32),Z6660,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2364,Z7129,Z2364,Z2364⟩,⟨Z3644,(R Z7767 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5890,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1478,(R Z6795 u88 88),Z1478,Z1478⟩,⟨Z2669,(R Z7238 u82 82),Z2669,Z2669⟩,Z4038⟩,⟨⟨(R u79 Z751 79),Z6140,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1825,(R Z6894 u70 70),Z1825,Z1825⟩,⟨(R u106 Z3008 106),(R (R Z7498 u88 88) u116 116),(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R (R (R Z4855 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5341 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,Z6418,Z1076,Z1076⟩,⟨Z2083,(R Z7033 u70 70),Z2083,Z2083⟩,⟨Z3359,Z7648,Z3359,Z3359⟩⟩,⟨⟨Z353,(R Z5580 u90 90),Z353,Z353⟩,⟨Z1291,(R Z6715 u70 70),Z1291,Z1291⟩,⟨(R Z2477 u44 44),(R Z7167 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3722,Z7804,Z3722,Z3722⟩⟩,⟨⟨(R u15 Z622 15),Z6004,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1509,Z6819,Z1509,Z1509⟩,⟨Z2768,(R Z7264 u82 82),Z2768,Z2768⟩,(R (R (R Z4379 u32 32) u90 90) u96 96)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6186 u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1920 u102 102),(R (R (R Z6914 u70 70) u82 82) u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z3127 63),(R Z7523 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z5088 u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5393 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1093,Z6500,Z1093,Z1093⟩,⟨(R u108 (R u106 Z2176 106) 108),Z7064,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3491,(R Z7686 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z406,(R (R (R (R Z5711 u32 32) u96 96) u100 100) u107 107),Z406,Z406⟩,⟨Z1307,Z6738,Z1307,Z1307⟩,⟨(R u113 Z2537 113),(R Z7193 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3794,(R (R Z7840 u116 116) u118 118),Z3794,Z3794⟩⟩,⟨⟨Z691,(R Z6050 u70 70),Z691,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6842,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2852 127),(R Z7310 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R (R (R Z4548 u32 32) u96 96) u124 124)⟩,⟨⟨Z960,(R Z6230 u82 82),Z960,Z960⟩,⟨(R u38 Z1939 38),(R (R Z6955 u70 70) u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z3203,(R Z7548 u88 88),Z3203,Z3203⟩,(R (R Z5155 u100 100) u124 124)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z5454 u32 32) u96 96) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1171,Z6576,Z1171,Z1171⟩,⟨Z2330,Z7103,Z2330,Z2330⟩,⟨Z3553,Z7737,Z3553,Z3553⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R (R (R Z5743 u32 32) u96 96) u112 112),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1389,(R Z6757 u82 82),Z1389,Z1389⟩,⟨(R u49 Z2596 49),(R Z7216 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3863⟩,⟨⟨(R u15 Z726 15),(R Z6100 u70 70),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,Z6868,Z1765,Z1765⟩,⟨(R u49 Z2921 49),Z7413,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z4788 u32 32) u96 96)⟩,⟨⟨Z981,Z6290,Z981,Z981⟩,⟨Z2025,(R Z6982 u70 70),Z2025,Z2025⟩,⟨(R u127 Z3248 127),(R Z7576 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R (R Z5224 u32 32) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5248 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z986,Z6302,Z986,Z986⟩,⟨(R u38 Z2031 38),(R Z6991 u70 70),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z3253 127),Z7589,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5461 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,(R Z6590 u116 116),Z1181,Z1181⟩,⟨Z2345,Z7108,Z2345,Z2345⟩,⟨Z3591,Z7744,Z3591,Z3591⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R (R (R Z5749 u32 32) u96 96) u112 112),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1396,(R Z6765 u88 88),Z1396,Z1396⟩,⟨(R u113 Z2633 113),(R Z7223 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3875⟩,⟨⟨(R u15 Z735 15),Z6110,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1783,Z6880,Z1783,Z1783⟩,⟨(R u113 Z2952 113),Z7446,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4797 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5300 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1048,(R Z6378 u88 88),Z1048,Z1048⟩,⟨Z2047,(R Z7015 u70 70),Z2047,Z2047⟩,⟨(R u127 Z3292 127),(R Z7631 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R (R Z5540 u32 32) u90 90) u96 96) u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1260,(R Z6690 u116 116),Z1260,Z1260⟩,⟨(R u106 Z2393 106),Z7138,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3658,Z7781,Z3658,Z3658⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z5960,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1490,(R Z6800 u88 88),Z1490,Z1490⟩,⟨(R u49 Z2706 49),(R Z7247 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,(R (R Z4210 u32 32) u96 96)⟩,⟨⟨(R u15 Z760 15),(R Z6158 u116 116),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1837,(R (R Z6901 u70 70) u82 82),Z1837,Z1837⟩,⟨(R u63 Z3030 63),(R Z7505 u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R (R Z4864 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5363 u32 32) u96 96) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1081,(R Z6438 u116 116),Z1081,Z1081⟩,⟨(R u106 Z2116 106),(R Z7040 u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3415,(R Z7657 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z377,(R (R (R Z5602 u32 32) u96 96) u107 107),Z377,Z377⟩,⟨Z1296,(R Z6722 u70 70),Z1296,Z1296⟩,⟨(R u49 Z2524 49),(R Z7172 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3758,(R Z7817 u118 118),Z3758,Z3758⟩⟩,⟨⟨(R u79 Z648 79),(R Z6024 u118 118),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1520,(R Z6826 u116 116),Z1520,Z1520⟩,⟨(R u63 Z2814 63),(R (R Z7275 u82 82) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R (R (R Z4513 u32 32) u96 96) u100 100)⟩,⟨⟨Z887,(R Z6200 u82 82),Z887,Z887⟩,⟨(R u38 Z1928 38),(R (R Z6932 u70 70) u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z3153 127),(R Z7530 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R (R Z5104 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨Z154,Z5409,Z154,Z154⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z6542,(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R u106 Z2181 106),(R Z7086 u88 88),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3500,(R Z7695 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5716 u32 32) u96 96) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1364,(R Z6746 u118 118),Z1364,Z1364⟩,⟨(R u49 Z2544 49),(R (R Z7203 u82 82) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3829,(R (R Z7852 u116 116) u118 118),Z3829,Z3829⟩⟩,⟨⟨Z703,(R Z6066 u70 70),Z703,Z703⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6849,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2878,(R Z7340 u116 116),Z2878,Z2878⟩,Z4751⟩,⟨⟨Z969,Z6244,Z969,Z969⟩,⟨(R u38 Z1944 38),(R Z6970 u70 70),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z3222,(R (R Z7554 u88 88) u116 116),Z3222,Z3222⟩,Z5196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5262 u32 32) u96 96) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z990,Z6334,Z990,Z990⟩,⟨Z2035,(R Z6997 u70 70),Z2035,Z2035⟩,⟨(R u127 Z3258 127),(R Z7595 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5469 u100 100) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1188,Z6600,Z1188,Z1188⟩,⟨Z2351,(R Z7116 u118 118),Z2351,Z2351⟩,⟨Z3620,Z7750,Z3620,Z3620⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5764 u100 100) u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1428 76),(R Z6777 u118 118),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2655,(R Z7227 u82 82),Z2655,Z2655⟩,Z3880⟩,⟨⟨(R u79 Z744 79),Z6120,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1814 u100 100),(R (R Z6884 u70 70) u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2958 113),(R Z7458 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4822 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5309 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1057,(R (R Z6394 u88 88) u118 118),Z1057,Z1057⟩,⟨Z2066,(R (R Z7020 u70 70) u118 118),Z2066,Z2066⟩,⟨Z3320,Z7636,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5547 u90 90) u100 100) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1282 u90 90),(R (R Z6702 u116 116) u118 118),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7148,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3684,(R Z7792 u118 118),Z3684,Z3684⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z5970,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1497,(R Z6805 u88 88),Z1497,Z1497⟩,⟨(R u113 Z2739 113),(R (R Z7254 u82 82) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,(R (R Z4270 u32 32) u96 96)⟩,⟨⟨(R u79 Z786 79),(R Z6172 u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1873 38),(R (R Z6905 u70 70) u82 82),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z7512 u88 88),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,Z4897⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5369 u32 32) u96 96) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1086,Z6448,Z1086,Z1086⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z7044 u82 82),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3451,(R Z7671 u118 118),Z3451,Z3451⟩⟩,⟨⟨Z397,(R (R Z5607 u32 32) u96 96),Z397,Z397⟩,⟨Z1300,(R (R Z6728 u70 70) u116 116),Z1300,Z1300⟩,⟨(R u113 Z2528 113),(R Z7184 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3762,(R Z7828 u118 118),Z3762,Z3762⟩⟩,⟨⟨(R u79 Z659 79),(R Z6032 u70 70),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1546,Z6830,Z1546,Z1546⟩,⟨(R u127 Z2837 127),(R (R Z7287 u82 82) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R (R (R Z4532 u32 32) u96 96) u107 107)⟩,⟨⟨Z940,(R Z6210 u82 82),Z940,Z940⟩,⟨(R u38 Z1932 38),(R (R Z6944 u70 70) u118 118),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z3177,(R Z7535 u88 88),Z3177,Z3177⟩,(R (R (R Z5138 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5415 u124 124),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R Z6560 u116 116),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R Z2212 u44 44),(R (R Z7093 u88 88) u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3519,Z7717,Z3519,Z3519⟩⟩,⟨⟨Z465,(R (R (R Z5730 u32 32) u96 96) u124 124),Z465,Z465⟩,⟨Z1370,(R (R Z6750 u82 82) u88 88),Z1370,Z1370⟩,⟨(R u49 Z2548 49),(R (R Z7207 u82 82) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3847⟩,⟨⟨Z716,(R Z6078 u70 70),Z716,Z716⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6859,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z7395 u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,Z4768⟩,⟨⟨Z973,Z6260,Z973,Z973⟩,⟨Z2002,(R Z6974 u70 70),Z2002,Z2002⟩,⟨(R Z3228 u118 118),(R (R (R Z7564 u88 88) u116 116) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩,(R Z5202 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5266 u32 32) u96 96) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z6346,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2039,(R Z7005 u70 70),Z2039,Z2039⟩,⟨(R u127 Z3262 127),Z7604,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z261,(R (R Z5517 u90 90) u112 112),Z261,Z261⟩,⟨Z1195,Z6632,Z1195,Z1195⟩,⟨Z2358,(R Z7126 u118 118),Z2358,Z2358⟩,⟨Z3639,(R Z7763 u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5786 u100 100) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1468,(R Z6791 u118 118),Z1468,Z1468⟩,⟨Z2665,(R (R Z7235 u82 82) u116 116),Z2665,Z2665⟩,(R (R Z4008 u32 32) u96 96)⟩,⟨⟨(R u79 Z748 79),Z6134,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1821,(R Z6890 u70 70),Z1821,Z1821⟩,⟨(R Z2989 u42 42),(R (R Z7486 u116 116) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,(R (R Z4851 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5330 u90 90) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1072,Z6412,Z1072,Z1072⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z7025 u70 70) u118 118),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3351,Z7643,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z344 79),(R Z5563 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1287,(R Z6712 u118 118),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7156 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3704,(R Z7796 u118 118),Z3704,Z3704⟩⟩,⟨⟨(R u15 Z619 15),Z5994,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1506,(R Z6815 u116 116),Z1506,Z1506⟩,⟨(R Z2750 u118 118),(R Z7261 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,(R (R Z4328 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6180 u82 82) u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,(R (R Z6909 u70 70) u82 82),Z1912,Z1912⟩,⟨(R Z3096 u44 44),(R (R Z7520 u88 88) u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z5062 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5374 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1090,(R Z6486 u118 118),Z1090,Z1090⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R Z7051 u82 82) u118 118),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3463,(R Z7683 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R (R Z5661 u32 32) u96 96) u124 124),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1304,(R Z6734 u88 88),Z1304,Z1304⟩,⟨(R u113 Z2532 113),(R Z7190 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3773,(R Z7832 u118 118),Z3773,Z3773⟩⟩,⟨⟨Z688,(R Z6042 u70 70),Z688,Z688⟩,⟨(R Z1550 u96 96),Z6839,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u127 Z2847 127),(R (R Z7291 u82 82) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R (R Z4542 u32 32) u96 96)⟩,⟨⟨Z950,(R (R Z6222 u82 82) u116 116),Z950,Z950⟩,⟨(R u38 Z1936 38),(R (R Z6950 u70 70) u88 88),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z3200,(R Z7539 u88 88),Z3200,Z3200⟩,(R (R Z5145 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5427 u90 90) u112 112),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1155,Z6568,Z1155,Z1155⟩,⟨Z2302,Z7097,Z2302,Z2302⟩,⟨Z3538,(R Z7732 u118 118),Z3538,Z3538⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R (R (R Z5740 u32 32) u96 96) u107 107),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1382,(R Z6754 u82 82),Z1382,Z1382⟩,⟨(R u113 Z2575 113),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3858⟩,⟨⟨(R Z721 u70 70),(R (R Z6094 u70 70) u118 118),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1712,Z6865,Z1712,Z1712⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R Z7408 u88 88) u116 116),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,(R Z4780 u112 112)⟩,⟨⟨Z977,(R Z6282 u116 116),Z977,Z977⟩,⟨Z2009,(R (R Z6979 u70 70) u116 116),Z2009,Z2009⟩,⟨(R u63 Z3237 63),Z7568,(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z5206 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5273 u100 100) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z6364 u88 88),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u38 Z2043 38),(R Z7010 u70 70),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u63 Z3267 63),Z7619,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z268,(R (R (R (R Z5536 u32 32) u90 90) u96 96) u107 107),Z268,Z268⟩,⟨(R Z1207 u32 32),(R Z6662 u116 116),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u38 Z2368 38),Z7130,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3649,(R Z7768 u118 118),Z3649,Z3649⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z5918,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1479,(R Z6796 u88 88),Z1479,Z1479⟩,⟨Z2670,(R Z7241 u82 82),Z2670,Z2670⟩,(R (R Z4146 u32 32) u96 96)⟩,⟨⟨(R u79 Z753 79),Z6142,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1828,(R Z6897 u70 70),Z1828,Z1828⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7500 u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,(R (R Z4856 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5348 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,Z6424,Z1077,Z1077⟩,⟨Z2095,(R (R (R Z7034 u70 70) u116 116) u118 118),Z2095,Z2095⟩,⟨Z3375,(R Z7649 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z365,(R (R Z5581 u90 90) u112 112),Z365,Z365⟩,⟨Z1292,(R (R Z6717 u70 70) u88 88),Z1292,Z1292⟩,⟨Z2478,(R Z7168 u118 118),Z2478,Z2478⟩,⟨Z3733,(R Z7812 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u15 Z634 15),Z6006,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,Z6820,Z1510,Z1510⟩,⟨(R u38 Z2769 38),(R Z7268 u82 82),(R u38 Z2769 38),(R u38 Z2769 38)⟩,(R (R (R Z4380 u32 32) u90 90) u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6188 u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1922 u102 102),(R (R (R Z6915 u70 70) u82 82) u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z3128 63),(R Z7524 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z5091 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5394,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1094,Z6534,Z1094,Z1094⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z7082 u88 88),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3493,(R Z7687 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5712 u32 32) u96 96) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1308,Z6739,Z1308,Z1308⟩,⟨(R u113 Z2540 113),(R Z7195 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3799,(R Z7842 u118 118),Z3799,Z3799⟩⟩,⟨⟨Z694,(R Z6054 u70 70),Z694,Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6844,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2855,(R Z7313 u88 88),Z2855,Z2855⟩,(R (R Z4550 u32 32) u96 96)⟩,⟨⟨Z964,(R Z6232 u82 82),Z964,Z964⟩,⟨(R u38 Z1940 38),(R (R (R Z6956 u70 70) u88 88) u116 116),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z3210,(R (R Z7549 u88 88) u116 116),Z3210,Z3210⟩,(R Z5183 u112 112)⟩⟩,⟨⟨⟨Z194,(R (R Z5456 u32 32) u96 96),Z194,Z194⟩,⟨(R Z1176 u88 88),Z6578,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2339,(R Z7104 u116 116),Z2339,Z2339⟩,⟨Z3572,(R Z7738 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z486 76),(R (R (R Z5745 u32 32) u96 96) u124 124),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1390,(R Z6760 u82 82),Z1390,Z1390⟩,⟨(R u49 Z2597 49),(R Z7217 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3866⟩,⟨⟨(R u15 Z727 15),(R Z6102 u82 82),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1770,Z6870,Z1770,Z1770⟩,⟨(R u49 Z2932 49),Z7419,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4789 u100 100)⟩,⟨⟨Z982,Z6292,Z982,Z982⟩,⟨Z2027,(R Z6984 u70 70),Z2027,Z2027⟩,⟨(R u127 Z3249 127),Z7577,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z5225 u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5254 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z987,Z6310,Z987,Z987⟩,⟨(R u38 Z2032 38),(R Z6992 u70 70),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3254 127),Z7590,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5462 u32 32) u96 96) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1183,(R Z6594 u118 118),Z1183,Z1183⟩,⟨Z2347,Z7111,Z2347,Z2347⟩,⟨Z3595,(R Z7745 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z512,(R (R (R Z5750 u32 32) u96 96) u124 124),Z512,Z512⟩,⟨Z1398,Z6767,Z1398,Z1398⟩,⟨(R u113 Z2634 113),(R (R Z7224 u82 82) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3876⟩,⟨⟨(R u15 Z741 15),(R Z6114 u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1788,(R (R Z6881 u116 116) u118 118),Z1788,Z1788⟩,⟨(R u113 Z2953 113),(R Z7450 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4802 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5303 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1051,(R Z6386 u88 88),Z1051,Z1051⟩,⟨Z2048,(R Z7016 u70 70),Z2048,Z2048⟩,⟨Z3317,(R Z7632 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5541 u32 32) u90 90) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1273,(R Z6692 u116 116),Z1273,Z1273⟩,⟨(R (R Z2398 u102 102) u112 112),Z7141,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3680,Z7783,Z3680,Z3680⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z5962 u82 82),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1494,(R Z6802 u88 88),Z1494,Z1494⟩,⟨(R u49 Z2707 49),(R Z7248 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,(R (R Z4212 u32 32) u96 96)⟩,⟨⟨(R u15 Z762 15),(R Z6164 u118 118),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1843 u44 44),(R (R Z6902 u70 70) u82 82),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u63 Z3037 63),(R (R Z7509 u88 88) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4865 u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5365 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1082,(R Z6442 u118 118),Z1082,Z1082⟩,⟨(R Z2135 u107 107),(R Z7041 u82 82),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3417,(R Z7658 u118 118),Z3417,Z3417⟩⟩,⟨⟨Z378,(R (R (R Z5604 u32 32) u96 96) u112 112),Z378,Z378⟩,⟨Z1297,(R Z6723 u70 70),Z1297,Z1297⟩,⟨(R u113 Z2525 113),(R (R Z7174 u82 82) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3759,Z7819,Z3759,Z3759⟩⟩,⟨⟨(R u79 Z656 79),Z6026,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1534,(R Z6827 u118 118),Z1534,Z1534⟩,⟨(R u63 Z2815 63),(R (R Z7276 u82 82) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R (R (R Z4514 u32 32) u96 96) u100 100)⟩,⟨⟨Z888,(R Z6202 u82 82),Z888,Z888⟩,⟨(R u38 Z1929 38),(R Z6934 u70 70),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z3154 127),(R Z7531 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z5107 u90 90)⟩⟩,⟨⟨⟨Z160,(R Z5412 u112 112),Z160,Z160⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z6548,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u106 Z2182 106),(R Z7088 u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3509,Z7696,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5727 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1366,Z6747,Z1366,Z1366⟩,⟨(R u49 Z2545 49),(R (R Z7204 u82 82) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3830⟩,⟨⟨Z707,(R Z6068 u70 70),Z707,Z707⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6853 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2880,(R Z7380 u116 116),Z2880,Z2880⟩,Z4753⟩,⟨⟨Z970,Z6246,Z970,Z970⟩,⟨Z1977,(R Z6971 u70 70),Z1977,Z1977⟩,⟨(R Z3224 u118 118),(R (R Z7561 u88 88) u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩,(R (R Z5197 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5263 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z995,(R Z6338 u116 116),Z995,Z995⟩,⟨Z2036,(R (R Z6998 u70 70) u116 116),Z2036,Z2036⟩,⟨(R u127 Z3259 127),Z7596,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z250,(R Z5484 u112 112),Z250,Z250⟩,⟨Z1189,Z6616,Z1189,Z1189⟩,⟨Z2352,Z7117,Z2352,Z2352⟩,⟨Z3632,(R Z7751 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5765 u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),Z6783,(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨Z2656,(R Z7228 u82 82),Z2656,Z2656⟩,Z3881⟩,⟨⟨(R u79 Z745 79),Z6124,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z6887 u70 70) u88 88),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2965,(R Z7459 u118 118),Z2965,Z2965⟩,(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5316 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1063,(R Z6398 u88 88),Z1063,Z1063⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z7021 u70 70),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z3323,Z7639,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5548 u90 90) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1283 u90 90),(R (R Z6704 u116 116) u118 118),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7150 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3686,Z7793,Z3686,Z3686⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z5978,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1499,Z6808,Z1499,Z1499⟩,⟨(R u113 Z2743 113),(R (R Z7255 u82 82) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,(R (R Z4271 u32 32) u96 96)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z6174 u82 82),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u38 Z1874 38),(R (R Z6906 u70 70) u82 82),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z3086,(R Z7515 u88 88),Z3086,Z3086⟩,(R Z4898 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5370 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1087,Z6454,Z1087,Z1087⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z7045 u82 82),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3452,Z7672,Z3452,Z3452⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R (R Z5653 u32 32) u96 96) u100 100),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1301,(R (R Z6729 u70 70) u118 118),Z1301,Z1301⟩,⟨(R u113 Z2529 113),(R (R Z7185 u82 82) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3763,Z7829,Z3763,Z3763⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z6034 u70 70) u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6835,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u127 Z2840 127),(R (R Z7288 u82 82) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R (R Z4536 u32 32) u96 96)⟩,⟨⟨Z941,(R Z6212 u82 82),Z941,Z941⟩,⟨(R u38 Z1933 38),(R (R Z6947 u70 70) u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z3194,(R (R Z7536 u88 88) u116 116),Z3194,Z3194⟩,(R (R Z5140 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z5416,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1129,(R Z6562 u118 118),Z1129,Z1129⟩,⟨(R Z2214 u44 44),(R Z7094 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3525,(R Z7727 u116 116),Z3525,Z3525⟩⟩,⟨⟨Z476,(R (R Z5731 u32 32) u96 96),Z476,Z476⟩,⟨Z1371,(R Z6751 u82 82),Z1371,Z1371⟩,⟨(R u49 Z2549 49),(R (R Z7208 u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3848⟩,⟨⟨(R Z718 u70 70),(R Z6088 u70 70),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6860 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z7397 u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,(R (R Z4773 u32 32) u96 96)⟩,⟨⟨Z974,Z6268,Z974,Z974⟩,⟨Z2004,(R Z6975 u70 70),Z2004,Z2004⟩,⟨(R Z3229 u118 118),(R (R Z7565 u88 88) u116 116),(R Z3229 u118 118),(R Z3229 u118 118)⟩,Z5203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5267 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z6350 u88 88),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2040,(R (R Z7006 u70 70) u116 116),Z2040,Z2040⟩,⟨(R u127 Z3263 127),Z7608,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u38 Z262 38),(R (R (R Z5521 u32 32) u90 90) u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1198,(R Z6648 u118 118),Z1198,Z1198⟩,⟨(R u38 Z2362 38),Z7127,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3641,(R Z7764 u118 118),Z3641,Z3641⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z5865 u112 112),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1470,(R Z6793 u88 88),Z1470,Z1470⟩,⟨Z2666,(R (R Z7236 u82 82) u118 118),Z2666,Z2666⟩,Z4018⟩,⟨⟨(R u79 Z749 79),Z6136,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1822,(R Z6891 u70 70),Z1822,Z1822⟩,⟨(R Z2990 u42 42),(R Z7489 u88 88),(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R (R (R Z4853 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5332 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1074,Z6414,Z1074,Z1074⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R Z7031 u70 70) u116 116),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3352,Z7644,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5573 u90 90) u107 107) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1289,(R Z6713 u70 70),Z1289,Z1289⟩,⟨(R Z2475 u44 44),Z7157,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3716,Z7799,Z3716,Z3716⟩⟩,⟨⟨(R u15 Z620 15),Z5996,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1507,Z6817,Z1507,Z1507⟩,⟨(R u38 Z2761 38),(R (R Z7262 u82 82) u116 116),(R u38 Z2761 38),(R u38 Z2761 38)⟩,(R (R (R Z4377 u32 32) u90 90) u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6182 u82 82),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1918 u102 102),(R (R Z6910 u70 70) u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z3097 u44 44),(R Z7521 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z5069 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5378 u100 100) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1091,(R Z6488 u118 118),Z1091,Z1091⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z7052 u82 82),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3488,Z7684,Z3488,Z3488⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z5662 u32 32) u96 96),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1305,Z6735,Z1305,Z1305⟩,⟨(R u113 Z2534 113),(R Z7191 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3774,(R Z7837 u116 116),Z3774,Z3774⟩⟩,⟨⟨Z689,(R (R Z6046 u70 70) u88 88),Z689,Z689⟩,⟨(R (R Z1552 u90 90) u96 96),Z6840,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u127 Z2849 127),(R (R Z7292 u82 82) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R (R Z4544 u32 32) u96 96)⟩,⟨⟨Z951,(R (R Z6226 u82 82) u118 118),Z951,Z951⟩,⟨(R u38 Z1937 38),(R (R Z6951 u70 70) u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3201,(R (R Z7544 u88 88) u118 118),Z3201,Z3201⟩,(R (R (R Z5146 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5432 u32 32) u96 96),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1167,Z6570,Z1167,Z1167⟩,⟨Z2319,Z7098,Z2319,Z2319⟩,⟨Z3545,Z7733,Z3545,Z3545⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R (R (R Z5741 u32 32) u96 96) u107 107) u124 124),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1387,(R Z6755 u82 82),Z1387,Z1387⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R Z7214 u82 82) u88 88),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,Z3860⟩,⟨⟨(R Z722 u70 70),(R (R Z6096 u70 70) u118 118),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z1736 u42 42),(R Z6866 u116 116),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2912,(R (R Z7409 u88 88) u118 118),Z2912,Z2912⟩,Z4781⟩,⟨⟨Z979,(R Z6286 u118 118),Z979,Z979⟩,⟨Z2010,(R (R Z6980 u70 70) u118 118),Z2010,Z2010⟩,⟨(R u63 Z3241 63),Z7571,(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R (R Z5211 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5274 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z6366 u88 88),Z1023,Z1023⟩,⟨(R u38 Z2044 38),(R Z7012 u70 70),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z3269 63),(R Z7627 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z300,(R (R (R Z5537 u32 32) u90 90) u96 96),Z300,Z300⟩,⟨(R Z1208 u32 32),(R Z6668 u118 118),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2380 106),(R Z7134 u116 116),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3652,Z7778,Z3652,Z3652⟩⟩,⟨⟨(R u76 Z602 76),(R Z5954 u70 70),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1480,(R Z6797 u88 88),Z1480,Z1480⟩,⟨Z2671,(R Z7244 u82 82),Z2671,Z2671⟩,(R (R Z4148 u32 32) u96 96)⟩,⟨⟨(R u79 Z754 79),Z6144,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1830,(R (R Z6898 u70 70) u116 116),Z1830,Z1830⟩,⟨(R u63 Z3019 63),(R Z7501 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R (R (R Z4857 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z5350 u124 124),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1078,Z6426,Z1078,Z1078⟩,⟨Z2096,(R (R Z7035 u70 70) u116 116),Z2096,Z2096⟩,⟨Z3392,(R Z7650 u118 118),Z3392,Z3392⟩⟩,⟨⟨Z369,(R (R Z5583 u90 90) u112 112),Z369,Z369⟩,⟨Z1293,(R Z6719 u70 70),Z1293,Z1293⟩,⟨(R Z2479 u44 44),Z7169,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3735,(R Z7813 u118 118),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z645 79),Z6014,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1517,Z6821,Z1517,Z1517⟩,⟨(R u38 Z2770 38),(R (R Z7270 u82 82) u118 118),(R u38 Z2770 38),(R u38 Z2770 38)⟩,(R (R Z4426 u32 32) u96 96)⟩,⟨⟨Z875,(R Z6194 u82 82),Z875,Z875⟩,⟨Z1923,(R (R Z6916 u70 70) u82 82),Z1923,Z1923⟩,⟨(R u63 Z3140 63),(R Z7527 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z5092 u100 100)⟩⟩,⟨⟨⟨Z139,(R (R Z5404 u107 107) u112 112),Z139,Z139⟩,⟨Z1095,Z6536,Z1095,Z1095⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z7083 u88 88),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3495,Z7688,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z5713 u32 32) u96 96) u100 100) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,Z6741,Z1341,Z1341⟩,⟨Z2541,(R (R Z7199 u82 82) u116 116),Z2541,Z2541⟩,⟨Z3823,(R (R Z7849 u116 116) u118 118),Z3823,Z3823⟩⟩,⟨⟨Z695,(R Z6056 u70 70),Z695,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6845 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2859,(R (R Z7317 u88 88) u116 116),Z2859,Z2859⟩,(R (R Z4552 u32 32) u96 96)⟩,⟨⟨Z965,(R Z6238 u88 88),Z965,Z965⟩,⟨(R u38 Z1941 38),(R (R (R Z6957 u70 70) u88 88) u118 118),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z3213,(R (R Z7550 u88 88) u118 118),Z3213,Z3213⟩,Z5186⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5458 u32 32) u96 96) u107 107),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1177 u88 88),Z6580,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2342,(R Z7105 u118 118),Z2342,Z2342⟩,⟨Z3575,(R Z7739 u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R (R Z5746 u32 32) u96 96),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1392,(R (R Z6761 u82 82) u116 116),Z1392,Z1392⟩,⟨(R u49 Z2598 49),(R Z7218 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3868⟩,⟨⟨(R u15 Z728 15),(R Z6104 u82 82),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1771,(R Z6872 u118 118),Z1771,Z1771⟩,⟨(R u113 Z2940 113),(R Z7442 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4791⟩,⟨⟨Z983,(R Z6294 u88 88),Z983,Z983⟩,⟨Z2028,(R Z6988 u70 70),Z2028,Z2028⟩,⟨(R u127 Z3250 127),Z7578,(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z5232 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5258 u32 32) u96 96) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z988,Z6314,Z988,Z988⟩,⟨(R u38 Z2033 38),(R Z6993 u70 70),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3256 127),Z7593,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5463 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1185,(R Z6596 u118 118),Z1185,Z1185⟩,⟨Z2348,Z7114,Z2348,Z2348⟩,⟨Z3596,(R Z7746 u118 118),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5751 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1403,Z6775,Z1403,Z1403⟩,⟨(R u113 Z2635 113),(R (R Z7225 u82 82) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3877⟩,⟨⟨(R u79 Z742 79),(R Z6116 u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1812 u100 100) u107 107),(R Z6882 u116 116),(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,⟨(R u113 Z2955 113),(R Z7451 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4807 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5306,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1052,(R Z6388 u88 88),Z1052,Z1052⟩,⟨Z2049,(R Z7018 u70 70),Z2049,Z2049⟩,⟨Z3318,Z7633,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5543 u90 90) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1274,(R Z6696 u118 118),Z1274,Z1274⟩,⟨Z2401,(R Z7142 u116 116),Z2401,Z2401⟩,⟨Z3682,(R Z7784 u116 116),Z3682,Z3682⟩⟩,⟨⟨(R u76 Z608 76),(R Z5964 u82 82),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1495,(R (R Z6803 u88 88) u116 116),Z1495,Z1495⟩,⟨(R u49 Z2719 49),(R Z7249 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z4254⟩,⟨⟨(R u15 Z767 15),Z6168,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1844 u44 44),(R (R (R Z6903 u70 70) u82 82) u88 88),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u127 Z3057 127),(R (R Z7510 u88 88) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4879 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5367 u32 32) u96 96) u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1083,(R Z6444 u118 118),Z1083,Z1083⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z7042 u82 82),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3418,(R Z7665 u118 118),Z3418,Z3418⟩⟩,⟨⟨Z379,(R (R Z5605 u32 32) u96 96),Z379,Z379⟩,⟨Z1298,(R Z6724 u70 70),Z1298,Z1298⟩,⟨(R u113 Z2526 113),(R Z7176 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3760,(R Z7821 u118 118),Z3760,Z3760⟩⟩,⟨⟨(R u79 Z657 79),Z6028,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1535,Z6828,Z1535,Z1535⟩,⟨(R u63 Z2826 63),(R Z7277 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R (R (R Z4516 u32 32) u96 96) u100 100)⟩,⟨⟨Z889,(R Z6204 u82 82),Z889,Z889⟩,⟨(R u38 Z1930 38),(R Z6935 u70 70),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z3166 127),(R Z7532 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z5111 u90 90) u112 112)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5413 u112 112) u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),Z6556,(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R u106 Z2187 106),(R Z7091 u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3514,(R Z7702 u116 116),Z3514,Z3514⟩⟩,⟨⟨Z455,(R (R (R Z5728 u32 32) u96 96) u112 112),Z455,Z455⟩,⟨Z1367,(R Z6748 u82 82),Z1367,Z1367⟩,⟨(R u49 Z2546 49),(R (R Z7205 u82 82) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3831⟩,⟨⟨Z709,(R Z6070 u70 70),Z709,Z709⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6854 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2883,(R Z7392 u116 116),Z2883,Z2883⟩,(R Z4754 u90 90)⟩,⟨⟨Z971,Z6248,Z971,Z971⟩,⟨Z1998,(R Z6972 u70 70),Z1998,Z1998⟩,⟨(R Z3225 u118 118),(R (R Z7562 u88 88) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩,(R Z5198 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5264 u32 32) u96 96) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z996,(R Z6342 u118 118),Z996,Z996⟩,⟨Z2037,(R (R Z6999 u70 70) u118 118),Z2037,Z2037⟩,⟨(R u127 Z3260 127),Z7601,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u38 Z251 38),(R Z5486 u124 124),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1192,(R Z6622 u118 118),Z1192,Z1192⟩,⟨(R u38 Z2356 38),Z7118,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3633,(R Z7752 u118 118),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5783 u100 100) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,Z6784,Z1447,Z1447⟩,⟨Z2657,(R Z7231 u82 82),Z2657,Z2657⟩,Z3882⟩,⟨⟨(R u79 Z746 79),Z6130,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1817 u107 107),(R Z6888 u70 70),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2978,(R Z7471 u116 116),Z2978,Z2978⟩,(R (R Z4838 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5323 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1070,(R Z6400 u88 88),Z1070,Z1070⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z7023 u70 70),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z3324,(R Z7640 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z341 79),(R Z5561 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1285 u90 90),(R Z6706 u116 116),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7154,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3697,(R (R Z7794 u116 116) u118 118),Z3697,Z3697⟩⟩,⟨⟨(R u76 Z612 76),Z5990,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1500,Z6809,Z1500,Z1500⟩,⟨(R u113 Z2744 113),(R Z7256 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R (R Z4272 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6176 u82 82),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1879 38),(R (R Z6907 u70 70) u82 82),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z3092 u44 44),(R Z7518 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4900 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5371 u32 32) u96 96) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1088,Z6456,Z1088,Z1088⟩,⟨(R u106 Z2167 106),(R Z7046 u82 82),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3456,Z7674,Z3456,Z3456⟩⟩,⟨⟨(R Z401 u70 70),(R (R (R Z5659 u32 32) u96 96) u112 112),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1302,(R Z6730 u70 70),Z1302,Z1302⟩,⟨(R u113 Z2530 113),(R (R Z7186 u82 82) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3765,(R (R Z7830 u116 116) u118 118),Z3765,Z3765⟩⟩,⟨⟨Z669,(R (R Z6036 u70 70) u82 82),Z669,Z669⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6836 u116 116),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u127 Z2841 127),(R Z7289 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R (R (R Z4538 u32 32) u96 96) u112 112)⟩,⟨⟨Z948,(R Z6218 u82 82),Z948,Z948⟩,⟨(R u38 Z1934 38),(R (R Z6948 u70 70) u88 88),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z3195,(R (R Z7537 u88 88) u118 118),Z3195,Z3195⟩,(R (R Z5143 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z5417 u124 124),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1130,(R Z6564 u118 118),Z1130,Z1130⟩,⟨Z2295,Z7095,Z2295,Z2295⟩,⟨Z3531,Z7729,Z3531,Z3531⟩⟩,⟨⟨(R Z480 u12 12),(R (R (R Z5738 u32 32) u96 96) u107 107),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1376,(R Z6752 u82 82),Z1376,Z1376⟩,⟨(R u49 Z2550 49),(R (R Z7211 u82 82) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3849⟩,⟨⟨(R Z719 u70 70),(R (R Z6090 u70 70) u116 116),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6861 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7399 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z4776⟩,⟨⟨Z975,Z6272,Z975,Z975⟩,⟨Z2006,(R Z6976 u70 70),Z2006,Z2006⟩,⟨(R u63 Z3232 63),(R (R Z7566 u88 88) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z5204 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5269 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z6354 u88 88),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u38 Z2041 38),(R (R Z7007 u70 70) u118 118),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u63 Z3265 63),Z7614,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u38 Z263 38),(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1201,Z6652,Z1201,Z1201⟩,⟨(R u38 Z2363 38),Z7128,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3642,(R (R Z7766 u116 116) u118 118),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z599 76),(R Z5872 u124 124),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1471,(R Z6794 u88 88),Z1471,Z1471⟩,⟨Z2667,(R Z7237 u82 82),Z2667,Z2667⟩,(R Z4034 u112 112)⟩,⟨⟨(R u79 Z750 79),Z6138,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1824,(R Z6893 u70 70),Z1824,Z1824⟩,⟨(R u106 Z2997 106),(R Z7491 u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R (R Z4854 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5335 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1075,Z6416,Z1075,Z1075⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R Z7032 u70 70) u118 118),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨Z3357,Z7645,Z3357,Z3357⟩⟩,⟨⟨Z349,(R (R Z5577 u90 90) u112 112),Z349,Z349⟩,⟨Z1290,(R (R Z6714 u70 70) u82 82),Z1290,Z1290⟩,⟨(R Z2476 u44 44),(R Z7161 u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3719,(R Z7801 u118 118),Z3719,Z3719⟩⟩,⟨⟨(R u15 Z621 15),Z5998,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1508,Z6818,Z1508,Z1508⟩,⟨(R u38 Z2767 38),(R (R Z7263 u82 82) u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,(R (R (R Z4378 u32 32) u90 90) u96 96)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6184 u82 82),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1919 u102 102),(R (R Z6913 u70 70) u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z3125 63),(R Z7522 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z5077 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5379 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1092,Z6492,Z1092,Z1092⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z7054 u88 88),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3489,(R (R Z7685 u116 116) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R (R Z5709 u32 32) u96 96) u100 100),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1306,Z6736,Z1306,Z1306⟩,⟨(R u113 Z2535 113),(R Z7192 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3793,(R Z7838 u118 118),Z3793,Z3793⟩⟩,⟨⟨Z690,(R (R Z6048 u70 70) u88 88),Z690,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6841,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2850 127),(R Z7308 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R (R (R Z4546 u32 32) u96 96) u124 124)⟩,⟨⟨Z953,(R (R Z6228 u82 82) u118 118),Z953,Z953⟩,⟨(R u38 Z1938 38),(R (R Z6952 u70 70) u88 88),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z3202,(R Z7546 u88 88),Z3202,Z3202⟩,(R (R Z5147 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z5443 u32 32) u96 96),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1168,Z6572,Z1168,Z1168⟩,⟨Z2326,Z7100,Z2326,Z2326⟩,⟨Z3547,Z7734,Z3547,Z3547⟩⟩,⟨⟨(R Z484 u42 42),(R (R (R Z5742 u32 32) u96 96) u107 107),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1388,(R Z6756 u82 82),Z1388,Z1388⟩,⟨Z2594,(R Z7215 u82 82),Z2594,Z2594⟩,Z3861⟩,⟨⟨(R Z723 u70 70),(R Z6098 u70 70),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6867 u118 118),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2920 49),(R Z7410 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4785 u90 90)⟩,⟨⟨Z980,(R Z6288 u118 118),Z980,Z980⟩,⟨Z2024,(R Z6981 u70 70),Z2024,Z2024⟩,⟨(R u63 Z3247 63),(R Z7575 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z5212 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5288 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,(R Z6368 u88 88),Z1025,Z1025⟩,⟨(R u38 Z2045 38),(R (R Z7013 u70 70) u116 116),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3270 63),(R Z7628 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R (R Z5538 u32 32) u90 90) u96 96) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,Z6670,Z1235,Z1235⟩,⟨(R u106 Z2381 106),(R Z7135 u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3654,(R Z7779 u116 116),Z3654,Z3654⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z5956 u70 70),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1481,(R Z6798 u88 88),Z1481,Z1481⟩,⟨Z2700,(R (R Z7245 u82 82) u116 116),Z2700,Z2700⟩,Z4190⟩,⟨⟨(R u79 Z755 79),Z6148,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1831,(R (R Z6899 u70 70) u118 118),Z1831,Z1831⟩,⟨(R u63 Z3024 63),(R Z7502 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4858 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5352 u32 32) u96 96),Z88,Z88⟩,⟨Z1079,Z6434,Z1079,Z1079⟩,⟨(R Z2107 u42 42),(R (R Z7036 u70 70) u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3395,Z7651,Z3395,Z3395⟩⟩,⟨⟨Z375,(R (R (R Z5598 u32 32) u96 96) u100 100),Z375,Z375⟩,⟨Z1294,(R Z6720 u70 70),Z1294,Z1294⟩,⟨(R u49 Z2509 49),(R (R Z7170 u116 116) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3739,Z7814,Z3739,Z3739⟩⟩,⟨⟨(R u79 Z646 79),(R Z6018 u116 116),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1518,Z6822,Z1518,Z1518⟩,⟨(R u38 Z2773 38),(R Z7271 u82 82),(R u38 Z2773 38),(R u38 Z2773 38)⟩,(R (R Z4470 u32 32) u96 96)⟩,⟨⟨Z885,(R Z6196 u82 82),Z885,Z885⟩,⟨(R u38 Z1925 38),(R (R Z6929 u70 70) u116 116),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z3151 127),(R (R Z7528 u88 88) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z5099⟩⟩,⟨⟨⟨Z141,(R Z5405 u107 107),Z141,Z141⟩,⟨Z1096,Z6538,Z1096,Z1096⟩,⟨(R u106 Z2179 106),(R Z7084 u88 88),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3496,Z7689,Z3496,Z3496⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5714 u32 32) u96 96) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z6744,Z1343,Z1343⟩,⟨(R u49 Z2542 49),(R (R Z7200 u82 82) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3827,(R Z7850 u116 116),Z3827,Z3827⟩⟩,⟨⟨Z696,(R Z6062 u70 70),Z696,Z696⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6846 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2872,(R Z7319 u88 88),Z2872,Z2872⟩,(R Z4634 u112 112)⟩,⟨⟨Z966,(R Z6240 u88 88),Z966,Z966⟩,⟨(R u38 Z1942 38),(R (R Z6958 u70 70) u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z3216,(R Z7551 u88 88),Z3216,Z3216⟩,(R Z5189 u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5459 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1179 u88 88),Z6586,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2343,Z7106,Z2343,Z2343⟩,⟨Z3579,Z7740,Z3579,Z3579⟩⟩,⟨⟨(R u76 Z496 76),(R (R (R Z5747 u32 32) u96 96) u112 112),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1393,(R (R Z6762 u82 82) u118 118),Z1393,Z1393⟩,⟨(R u49 Z2610 49),(R Z7219 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3873⟩,⟨⟨(R u15 Z731 15),Z6106,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1772,(R Z6878 u116 116),Z1772,Z1772⟩,⟨(R u113 Z2943 113),Z7443,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4795 u112 112)⟩,⟨⟨Z984,(R Z6296 u88 88),Z984,Z984⟩,⟨Z2029,(R (R Z6989 u70 70) u116 116),Z2029,Z2029⟩,⟨(R u127 Z3251 127),Z7587,(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R Z5236 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21697 ok21697)
