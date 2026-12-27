import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s31279 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3342667) (lf 1138823) (lf 1138823)) (node (lf 11342766243) (lf 6346391615862070296604) (lf 11342766243) (lf 11342766243)) (node (lf 12953575585) (lf 13959618640) (lf 12953575585) (lf 12953575585)) (node (lf 13355992209000642732130) (lf 8707745986390446866446) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34637904994319) (lf 9298167905236374257692) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906513101) (lf 6936615357632695353352) (lf 15906513101) (lf 15906513101)) (node (lf 132507192107185) (lf 6051252716781923729434) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 120407194837147) (lf 1080956278874701864) (lf 120407194837147) (lf 120407194837147)) (node (lf 9002857885867424759972) (lf 9372026969911710318676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150809) (lf 8781587002582412951560) (lf 14430150809) (lf 14430150809)) (node (lf 8523849851) (lf 8707655924293503942688) (lf 8523849851) (lf 8523849851))) (node (node (lf 122606352326799) (lf 95668786282536) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311925) (lf 98415820718094) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101321377) (lf 792710504929165324) (lf 15101321377) (lf 15101321377)) (node (lf 3260685) (lf 15838576710) (lf 3260685) (lf 3260685)))) (node (node (node (lf 565261) (lf 3195229) (lf 565261) (lf 565261)) (node (lf 10920724719606218145800) (lf 8855193845887406506012) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1459221260487163973) (lf 882808893070671932) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 13429734148749317144620) (lf 8707556838504631844884) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 954862087519248530) (lf 13087604776) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8781505959783715618958) (lf 8855392005370522796062) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449731087) (lf 6936669400828223897608) (lf 7449731087) (lf 7449731087)) (node (lf 974965) (lf 103364428267546) (lf 974965) (lf 974965))) (node (node (lf 33537051025421) (lf 1135014320024813612) (lf 33537051025421) (lf 33537051025421)) (node (lf 1466535) (lf 9127223304) (lf 1466535) (lf 1466535)) (node (lf 745499) (lf 6051198665889813790732) (lf 745499) (lf 745499)) (node (lf 8389615677) (lf 103365099356196) (lf 8389615677) (lf 8389615677))) (node (node (lf 35736342749209) (lf 138550008840236) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021021) (lf 1112503467102568468) (lf 139100906021021) (lf 139100906021021)) (node (lf 59930162274341) (lf 1071933684510670860) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522841) (lf 999895880608301104) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92369178402950) (lf 3359079) (lf 92369178402950) (lf 92369178402950)) (node (lf 11879653513) (lf 8264925057125391384604) (lf 11879653513) (lf 11879653513)) (node (lf 1477224663142154308) (lf 1112519962998456388) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 69826572574827) (lf 8707601874500905631764) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 18143619768329) (lf 15033983072) (lf 18143619768329) (lf 18143619768329)) (node (lf 11216124835161333661736) (lf 7822203208151649861676) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1080978823360118984) (lf 6936714436824497684488) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1859795) (lf 882790194058133530) (lf 1859795) (lf 1859795))) (node (node (lf 86322065875085) (lf 1135024766928781398) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120705081) (lf 1112470481216372748) (lf 8120705081) (lf 8120705081)) (node (lf 1567320846086340636) (lf 693631313126834188) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 14093884494345342271550) (lf 8707709969688055742500) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 123708011454617) (lf 131953878499386) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592315) (lf 1062947928685772826) (lf 4362592315) (lf 4362592315)) (node (lf 134705543946405) (lf 84671925010446) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178801) (lf 999906875724578884) (lf 3178801) (lf 3178801)))) (node (node (node (lf 43433863667727) (lf 3359091) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304007577765) (lf 8412616103305648078876) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695949) (lf 5682227753418909384712) (lf 1695949) (lf 1695949)) (node (lf 8855513644349823500462) (lf 846758098504220692) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805780629) (lf 878297595318222876) (lf 10805780629) (lf 10805780629)) (node (lf 1482931) (lf 9372080992216517935150) (lf 1482931) (lf 1482931)) (node (lf 12544308434414017740820) (lf 7674638242969750470664) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549813) (lf 7231862355198526914592) (lf 16980549813) (lf 16980549813))) (node (node (lf 34636831121435) (lf 94568469331996) (lf 34636831121435) (lf 34636831121435)) (node (lf 855787295844221082) (lf 936847138179645452) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8265145767599913156766) (lf 6936714439023520940044) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114603713) (lf 122057602613296) (lf 17114603713) (lf 17114603713))) (node (node (lf 99517145063587) (lf 138552693194836) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325179) (lf 806241101328810020) (lf 17114325179) (lf 17114325179)) (node (lf 15503794345) (lf 96766553096206) (lf 15503794345) (lf 15503794345)) (node (lf 3408193) (lf 8781713150650979549278) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335435) (lf 3260753) (lf 1335435) (lf 1335435)) (node (lf 11745419427) (lf 7895918118056491204636) (lf 11745419427) (lf 11745419427)) (node (lf 12953559201) (lf 15839158380) (lf 12953559201) (lf 12953559201)) (node (lf 16040943843) (lf 1071934784022298638) (lf 16040943843) (lf 16040943843))) (node (node (lf 5704491029) (lf 3383707) (lf 5704491029) (lf 5704491029)) (node (lf 11142328850567594819598) (lf 1026906485001322524) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15906480269) (lf 5903624711100845686792) (lf 15906480269) (lf 15906480269)) (node (lf 16175194321) (lf 720660607472500762) (lf 16175194321) (lf 16175194321))) (node (node (lf 8043492070650799079562) (lf 783720902490964012) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 516153) (lf 1135033558257041510) (lf 516153) (lf 516153)) (node (lf 15101239449) (lf 5460875833932270125068) (lf 15101239449) (lf 15101239449)) (node (lf 17114833147) (lf 7674728328156437577760) (lf 17114833147) (lf 17114833147))) (node (node (lf 105014032031887) (lf 123156577386536) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570810909) (lf 1062927585371848718) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101206689) (lf 8781442889593360089100) (lf 15101206689) (lf 15101206689)) (node (lf 3211535) (lf 130855843250256) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9597689991) (lf 3342685) (lf 9597689991) (lf 9597689991)) (node (lf 11342766245) (lf 6420241642551826022428) (lf 11342766245) (lf 11342766245)) (node (lf 1026932878649893058) (lf 1071960077420576828) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 139104127639725) (lf 6493974571253223391252) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5838725143) (lf 13087653934) (lf 5838725143) (lf 5838725143)) (node (lf 35737416622125) (lf 9372080983420424912926) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040845519) (lf 8707556831907562078216) (lf 16040845519) (lf 16040845519)) (node (lf 1007715) (lf 122056126218266) (lf 1007715) (lf 1007715))) (node (node (lf 33537319477269) (lf 1026927929504596020) (lf 33537319477269) (lf 33537319477269)) (node (lf 2023615) (lf 846775145363636232) (lf 2023615) (lf 2023615)) (node (lf 14967070875) (lf 7231790286609372577804) (lf 14967070875) (lf 14967070875)) (node (lf 14020088513050675347516) (lf 122056797306916) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 53330676293661) (lf 131953073193006) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557073053) (lf 806234503587856410) (lf 106115557073053) (lf 106115557073053)) (node (lf 15369789637) (lf 8707863078881247084556) (lf 15369789637) (lf 15369789637)) (node (lf 3326235) (lf 8707800048277673082928) (lf 3326235) (lf 3326235)))) (node (node (node (lf 109962438312073) (lf 3506535) (lf 109962438312073) (lf 109962438312073)) (node (lf 33538393350181) (lf 9297942725255005323292) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455598217) (lf 129754385449030) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826572574767) (lf 107762072190996) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10330428900450345598996) (lf 16107724912) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132504104607919) (lf 8265042159511796252716) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728595) (lf 8707601867903835865096) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 8781532969282489057306) (lf 2007157) (lf 2007157))) (node (node (lf 103914654638229) (lf 1135032463510175844) (lf 103914654638229) (lf 103914654638229)) (node (lf 12416622761) (lf 1112477078286237708) (lf 12416622761) (lf 12416622761)) (node (lf 53332690001951) (lf 8781343810401557757964) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114718431) (lf 999889283538534436) (lf 17114718431) (lf 17114718431))) (node (node (lf 1008911880453079196) (lf 138551351017536) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4228341807) (lf 10737836064) (lf 4228341807) (lf 4228341807)) (node (lf 61029808136231) (lf 6051252710184853962766) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391797) (lf 8707863109667572662340) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1216014783430770703) (lf 3375481) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 103915460010125) (lf 8855392004271011168284) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679499) (lf 6493884492663606050824) (lf 1679499) (lf 1679499)) (node (lf 1974385) (lf 8191237155624174780436) (lf 1974385) (lf 1974385))) (node (node (lf 101715631349897) (lf 1026927927893983260) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 954865383637680186) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 8191201120230085984264) (lf 16443416773) (lf 16443416773)) (node (lf 991351) (lf 96767761055776) (lf 991351) (lf 991351))) (node (node (lf 34636831121423) (lf 105563585773596) (lf 34636831121423) (lf 34636831121423)) (node (lf 1548349) (lf 1062947927746248716) (lf 1548349) (lf 1548349)) (node (lf 9371950412022486253726) (lf 8191093036038052151308) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16175079617) (lf 12617039932) (lf 16175079617) (lf 16175079617))) (node (node (lf 125905692598437) (lf 15033368672) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581121) (lf 1112518861339328548) (lf 1581121) (lf 1581121)) (node (lf 16174882985) (lf 114358739402766) (lf 16174882985) (lf 16174882985)) (lf 3178821)))) (node (node (node (node (lf 1597603) (lf 3391829) (lf 1597603) (lf 1597603)) (node (lf 15503515783) (lf 711654511084814364) (lf 15503515783) (lf 15503515783)) (node (lf 12953460897) (lf 16577839214) (lf 12953460897) (lf 12953460897)) (node (lf 62129722712109) (lf 5903651739295679725588) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 117108257235091) (lf 3506559) (lf 117108257235091) (lf 117108257235091)) (node (lf 131404458762415) (lf 9298194926834138529820) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376005711) (lf 6936642379230459625480) (lf 6376005711) (lf 6376005711)) (node (lf 16175177937) (lf 6493992588950267789338) (lf 16175177937) (lf 16175177937))) (node (node (lf 1286173) (lf 878307491996762156) (lf 1286173) (lf 1286173)) (node (lf 516119) (lf 1144052852273938552) (lf 516119) (lf 516119)) (node (lf 123159665344664) (lf 6493893502061884063756) (lf 123159665344664) (lf 123159665344664)) (node (lf 17114816747) (lf 1062937480237989920) (lf 17114816747) (lf 17114816747))) (node (node (lf 122608365592719) (lf 105564659515436) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557187765) (lf 1112479277846396948) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504023779) (lf 882782497476739084) (lf 15504023779) (lf 15504023779)) (node (lf 3326223) (lf 846773491667009584) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222821) (lf 8412490002516081475612) (lf 101716705222821) (lf 101716705222821)) (node (lf 1468220762757857351) (lf 999906881429028932) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 139104127393965) (lf 8707583860102396117012) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14429659287) (lf 13087752250) (lf 14429659287) (lf 14429659287)) (node (lf 62126769446959) (lf 7822257249148155150376) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 6493974564656153624584) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007267) (lf 7231916395095520575514) (lf 2007267) (lf 2007267))) (node (node (lf 4093911069) (lf 1135014320964337722) (lf 4093911069) (lf 4093911069)) (node (lf 9076653869361316282518) (lf 135798813409288) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8389402715) (lf 8707529812508821061644) (lf 8389402715) (lf 8389402715)) (node (lf 16980549869) (lf 7231916400593078714404) (lf 16980549869) (lf 16980549869))) (node (node (lf 10625756967207516225564) (lf 125356405981236) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100905971885) (lf 1112485875318915098) (lf 139100905971885) (lf 139100905971885)) (node (lf 16443613413) (lf 5903624714399380570126) (lf 16443613413) (lf 16443613413)) (node (lf 3277089) (lf 882808885755805756) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1155085) (lf 3260781) (lf 1155085) (lf 1155085)) (node (lf 59927477755949) (lf 8412553052910864777244) (lf 59927477755949) (lf 59927477755949)) (node (lf 1712329) (lf 1062963873282097232) (lf 1712329) (lf 1712329)) (node (lf 69826438291503) (lf 129752305074196) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88520954929301) (lf 16913031292) (lf 88520954929301) (lf 88520954929301)) (node (lf 864788446912544936) (lf 9371900847131911159852) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430134419) (lf 107761266884616) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 1071941381092065306) (lf 8121131061) (lf 8121131061))) (node (node (lf 720662262378037388) (lf 1144052853146370172) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12416524441) (lf 16577036300) (lf 12416524441) (lf 12416524441)) (node (lf 105784551419033653416149022) (lf 6936696424625011425292) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140204578824383) (lf 8707800041680603316260) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 15235063971) (lf 126457259802696) (lf 15235063971) (lf 15235063971)) (node (lf 8523341871) (lf 1112492472791433248) (lf 8523341871) (lf 8523341871)) (node (lf 16040911075) (lf 720654010402734094) (lf 16040911075) (lf 16040911075)) (node (lf 3424567) (lf 1062963868517138502) (lf 3424567) (lf 3424567)))) (node (node (node (lf 927837190347636870) (lf 3473785) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 846773498580074636) (lf 8265105201110486532124) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695883) (lf 7674476113383164837896) (lf 1695883) (lf 1695883)) (node (lf 62129722499121) (lf 999880487445512212) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 6789122479188201341064) (lf 878296495940796446) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 93091568007182266614972436) (lf 1135009369001230394) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1098995421161226388) (lf 8707745983091911983112) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2089207) (lf 114359947362336) (lf 2089207) (lf 2089207))) (node (node (lf 86441664369572614550798358) (lf 125354795368476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 33539064504365) (lf 1071933685114978316) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332689952801) (lf 103363488743436) (lf 53332689952801) (lf 53332689952801)) (node (lf 1144052859925168320) (lf 130854501072956) (lf 1144052859925168320) (lf 1144052859925168320))) (node (node (lf 1026915284316102818) (lf 138553766936676) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 11806208975238779502624) (lf 12617932860) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 126459139653800) (lf 792711604440793102) (lf 126459139653800) (lf 126459139653800)) (lf 3227975)))) (node (node (node (node (lf 303113) (lf 3473751) (lf 303113) (lf 303113)) (node (lf 89462576903014139050622984) (lf 6862945485923151052828) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1859779) (lf 1112503468981616688) (lf 1859779) (lf 1859779)) (node (lf 62129722662957) (lf 6936669407425293664276) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 117110136348821) (lf 10470121500) (lf 117110136348821) (lf 117110136348821)) (node (lf 855780697969049742) (lf 1134992876326813724) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7449731143) (lf 8707529810309797806088) (lf 7449731143) (lf 7449731143)) (node (lf 1974481) (lf 8191093043734633545754) (lf 1974481) (lf 1974481))) (node (node (lf 2214830107) (lf 1026927928967725100) (lf 2214830107) (lf 2214830107)) (node (lf 1515687) (lf 806229004821676040) (lf 1515687) (lf 1515687)) (node (lf 1794139) (lf 8190993956846249820172) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 8781587015776552484896) (lf 16846119099) (lf 16846119099))) (node (node (lf 8191210140627843104910) (lf 123156845821996) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103916399665325) (lf 846775146168942612) (lf 103916399665325) (lf 103916399665325)) (node (lf 8634112179769926238370) (lf 8781532961585907662860) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326229) (lf 7674728336952530599984) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1188989886728962057) (lf 3539297) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12416524453) (lf 9297933718055750565916) (lf 12416524453) (lf 12416524453)) (node (lf 44535120453701) (lf 1062957272185798724) (lf 44535120453701) (lf 44535120453701)) (node (lf 9298240007368015970476) (lf 7231862348601457147924) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14429708439) (lf 14228217940) (lf 14429708439) (lf 14429708439)) (node (lf 62126769446953) (lf 9371900844932887904296) (lf 62126769446953) (lf 62126769446953)) (node (lf 1513271053890756686) (lf 8707583853505326350344) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023651) (lf 8707655920994969059354) (lf 2023651) (lf 2023651))) (node (node (lf 4093878285) (lf 1026930679290298440) (lf 4093878285) (lf 4093878285)) (node (lf 3825639449) (lf 1062947927477813256) (lf 3825639449) (lf 3825639449)) (node (lf 8389304349) (lf 84671790792716) (lf 8389304349) (lf 8389304349)) (node (lf 1139548161054703804) (lf 8707655926492527198244) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 106113677910169) (lf 139650057355316) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401697964) (lf 98416626024474) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16443547813) (lf 6936642382528994508814) (lf 16443547813) (lf 16443547813)) (node (lf 3424553) (lf 999902477678067772) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112160656171146) (lf 3309935) (lf 112160656171146) (lf 112160656171146)) (node (lf 59926403915789) (lf 9371783744745506291740) (lf 59926403915789) (lf 59926403915789)) (node (lf 745551) (lf 1112519964743286878) (lf 745551) (lf 745551)) (node (lf 140203907735727) (lf 792714902975676436) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10805780631) (lf 756690508633669660) (lf 10805780631) (lf 10805780631)) (node (lf 1080969475564880040) (lf 8855301942174068244526) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 5704933397) (lf 129751499767816) (lf 5704933397) (lf 5704933397)) (node (lf 7852564565) (lf 8707863086577828479002) (lf 7852564565) (lf 7852564565))) (node (node (lf 846764701413179532) (lf 98966247473176) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11585104751532957909018) (lf 882803942651101196) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862815) (lf 8707583855704349605900) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114833121) (lf 103365904662576) (lf 17114833121) (lf 17114833121))) (node (node (lf 55528357437477) (lf 139651399532616) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575583) (lf 1112511164489383968) (lf 12953575583) (lf 12953575583)) (node (lf 16175128805) (lf 6936714440123032567822) (lf 16175128805) (lf 16175128805)) (node (lf 3440955) (lf 1071986461069115462) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 1062952877763625100) (lf 8412724189696705167388) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1794187) (lf 5682236760618164142088) (lf 1794187) (lf 1794187)) (node (lf 1657386792527724592) (lf 8707800032884510294036) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 10404369013426501156891) (lf 783718703467708456) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103915996881045) (lf 8855464092651374805076) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038163) (lf 1062924286098456584) (lf 14967038163) (lf 14967038163)) (node (lf 1693419988264583224) (lf 6936768493214165762080) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 122606352326811) (lf 138548935098396) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860077) (lf 806232303759261710) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843423) (lf 122055186694156) (lf 1843423) (lf 1843423)) (node (lf 3383707) (lf 129755526299716) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 139654083887216) (lf 1368103) (lf 1368103)) (node (lf 106115691421857) (lf 1466438) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449976939) (lf 7231970431693979353102) (lf 7449976939) (lf 7449976939)) (lf 3195211))))) (node (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 6420178592157042720796) (lf 11745435815) (lf 11745435815)) (node (lf 106115557171361) (lf 16577593424) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040960235) (lf 8781532962685419290638) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (node (lf 61026184060943) (lf 9371954881531346681884) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027432077) (lf 7231763262812585050120) (lf 14027432077) (lf 14027432077)) (node (lf 1974511) (lf 87971265249306) (lf 1974511) (lf 1974511))) (node (node (lf 102814874558611) (lf 1080971124227833896) (lf 102814874558611) (lf 102814874558611)) (node (lf 9002857885867424759956) (lf 1135023662652391508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255833) (lf 8707863076682223829000) (lf 15101255833) (lf 15101255833)) (node (lf 8389615723) (lf 7231970441589584003104) (lf 8389615723) (lf 8389615723))) (node (node (lf 122608365609119) (lf 102265856147496) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723839311917) (lf 135799216062478) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843409) (lf 7674638245168773726220) (lf 1843409) (lf 1843409)) (node (lf 3293453) (lf 15972810822) (lf 3293453) (lf 3293453)))) (node (node (node (lf 303125) (lf 3244381) (lf 303125) (lf 303125)) (node (lf 10920724719606218129416) (lf 756690507358601244) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 125908377247941) (lf 103366106071100) (lf 125908377247941) (lf 125908377247941)) (node (lf 13429788193594314407980) (lf 8781343814799604269076) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 954862087519273109) (lf 11543863340) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1071961176664227982) (lf 9298113863140357341214) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966989007) (lf 7231817306008113594376) (lf 14966989007) (lf 14966989007)) (node (lf 1007733) (lf 107762474844186) (lf 1007733) (lf 1007733))) (node (node (lf 1946378253) (lf 1144021519279570988) (lf 1946378253) (lf 1946378253)) (node (lf 1466519) (lf 12013600776) (lf 1466519) (lf 1466519)) (node (lf 6376087579) (lf 81373255860236) (lf 6376087579) (lf 6376087579)) (node (lf 8389566573) (lf 107763145932836) (lf 8389566573) (lf 8389566573))) (node (node (lf 53328528793625) (lf 98967723868206) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557138605) (lf 999897533499818004) (lf 106115557138605) (lf 106115557138605)) (node (lf 13134604257418382426148) (lf 8191291194421656813580) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3162395) (lf 1062946276331012144) (lf 3162395) (lf 3162395)))) (node (node (node (lf 109961364447366) (lf 3408231) (lf 109961364447366) (lf 109961364447366)) (node (lf 12416524425) (lf 8412499009715336232988) (lf 12416524425) (lf 12416524425)) (node (lf 1477224663142137864) (lf 114361222430790) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 62129856929839) (lf 8781388850795878055956) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 18143619751945) (lf 15302418532) (lf 18143619751945) (lf 18143619751945)) (node (lf 97318524526761) (lf 8412499018511429255212) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080987069898670284) (lf 7231862342004387381256) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1859763) (lf 7674728324857902694426) (lf 1859763) (lf 1859763))) (node (node (lf 103914386186389) (lf 1135030264486920288) (lf 103914386186389) (lf 103914386186389)) (node (lf 8120639529) (lf 693631311851765772) (lf 8120639529) (lf 8120639529)) (node (lf 1567320846488993820) (lf 7674539165976971395084) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 17114816751) (lf 882795691616272420) (lf 17114816751) (lf 17114816751))) (node (node (lf 864779649745649816) (lf 12483231802) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592303) (lf 1112518860668239898) (lf 4362592303) (lf 4362592303)) (node (lf 9003074083391570215076) (lf 6493947546356924235790) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211569) (lf 1071964470836248644) (lf 3211569) (lf 3211569)))) (node (node (node (lf 148437157003279) (lf 3391859) (lf 148437157003279) (lf 148437157003279)) (node (lf 103915728511117) (lf 9298059818845317169180) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679555) (lf 5903588682303826657288) (lf 1679555) (lf 1679555)) (node (lf 9372026984762365821102) (lf 8781496937186935144468) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 101715094446217) (lf 878300893853155356) (lf 101715094446217) (lf 101715094446217)) (node (lf 1532083) (lf 8264979113515059462196) (lf 1532083) (lf 1532083)) (node (lf 14295916741) (lf 8707655911099364409352) (lf 14295916741) (lf 14295916741)) (node (lf 16443547861) (lf 7674584212968361459744) (lf 16443547861) (lf 16443547861))) (node (node (lf 52229017165851) (lf 95667980976156) (lf 52229017165851) (lf 52229017165851)) (node (lf 1126004373065261234) (lf 1112503466565697548) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918371161194654) (lf 7231862344203410636812) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980517089) (lf 129754184122416) (lf 16980517089) (lf 16980517089))) (node (node (lf 99517413499043) (lf 123159664394326) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819226783) (lf 882803944261713956) (lf 12819226783) (lf 12819226783)) (node (lf 16175112393) (lf 103363622961166) (lf 16175112393) (lf 16175112393)) (lf 3440961)))) (node (node (node (node (lf 1597579) (lf 3293521) (lf 1597579) (lf 1597579)) (node (lf 15503515811) (lf 8264852999531353325596) (lf 15503515811) (lf 15503515811)) (node (lf 106115288670369) (lf 16577822828) (lf 106115288670369) (lf 106115288670369)) (node (lf 16846282987) (lf 8707800029585975410702) (lf 16846282987) (lf 16846282987))) (node (node (lf 10182981059645553180693) (lf 3408255) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 97318524477583) (lf 9298185919634883772444) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062963875027648652) (lf 6051198663690790535176) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175194289) (lf 7674566195271317061658) (lf 16175194289) (lf 16175194289))) (node (node (lf 8043618172539944263818) (lf 878297596391964716) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 466983) (lf 9372081023002843512934) (lf 466983) (lf 466983)) (node (lf 14295834777) (lf 5682236762817187397644) (lf 14295834777) (lf 14295834777)) (node (lf 16980599019) (lf 8191237162221244547104) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606218076303) (lf 95669054717996) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570745373) (lf 1112518859862933518) (lf 68723570745373) (lf 68723570745373)) (node (lf 1859683) (lf 7231970430594467725324) (lf 1859683) (lf 1859683)) (node (lf 3244303) (lf 129757271130206) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134560903) (lf 3162463) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824393) (lf 6862963500321660567580) (lf 97318121824393) (lf 97318121824393)) (node (lf 1026937276696404162) (lf 107764152582212) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 139104396091621) (lf 6936696429023057936404) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10268893331) (lf 12080734260) (lf 10268893331) (lf 10268893331)) (node (lf 62125695688749) (lf 7822194198753371848744) (lf 62125695688749) (lf 62125695688749)) (node (lf 14966972559) (lf 8781343808202534502408) (lf 14966972559) (lf 14966972559)) (node (lf 111830139851395718072385586) (lf 129752707727386) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214830101) (lf 1080971125033140276) (lf 2214830101) (lf 2214830101)) (node (lf 1368215) (lf 882803942382665736) (lf 1368215) (lf 1368215)) (node (lf 14698569883) (lf 666609715362562060) (lf 14698569883) (lf 14698569883)) (node (lf 16980599021) (lf 129753378816036) (lf 16980599021) (lf 16980599021))) (node (node (lf 53330676293657) (lf 105565196386356) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472877) (lf 1112479278249050138) (lf 139101174472877) (lf 139101174472877)) (node (lf 15369789605) (lf 8781650055176219508748) (lf 15369789605) (lf 15369789605)) (node (lf 3440927) (lf 8781587024572645507120) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1155211) (lf 3441003) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 9371729701549977747484) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646789) (lf 135805524607046) (lf 1646789) (lf 1646789)) (node (lf 69826438324327) (lf 9932685332) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10330428896601853558792) (lf 1138808) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106114751766697) (lf 8855337969871575646252) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167571) (lf 8781388844198808289288) (lf 5839167571) (lf 5839167571)) (node (lf 8389599349) (lf 936833390257684506) (lf 8389599349) (lf 8389599349))) (node (node (lf 103914654638221) (lf 1135033563021803622) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416622745) (lf 806234502648332300) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701855) (lf 6051252709085342334988) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114718399) (lf 1062939679261245476) (lf 17114718399) (lf 17114718399))) (node (node (lf 1008911880453079192) (lf 116561655005256) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228341791) (lf 12013797408) (lf 4228341791) (lf 4228341791)) (node (lf 13208400242012121219110) (lf 87970459942926) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424565) (lf 8781650085962545086532) (lf 3424565) (lf 3424565)))) (node (node (node (lf 96217938911367) (lf 3408249) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304812884133) (lf 954848890963263516) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695939) (lf 6936606350433440595976) (lf 1695939) (lf 1695939)) (node (lf 62129856946257) (lf 8707745989688981749780) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10805780617) (lf 1035935127148740636) (lf 10805780617) (lf 10805780617)) (node (lf 33538661720085) (lf 9298113878533520130106) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295802005) (lf 8781496930589865377800) (lf 14295802005) (lf 14295802005)) (node (lf 1040503) (lf 103364830920736) (lf 1040503) (lf 1040503))) (node (node (lf 52229017165839) (lf 109961632350236) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738222026805) (lf 1112518859728715788) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 8707601870102859120652) (lf 1843297) (lf 1843297)) (node (lf 139654890127584) (lf 114361826410556) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 125906229469349) (lf 138553498501216) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738221944865) (lf 1071955128611618852) (lf 35738221944865) (lf 35738221944865)) (node (lf 131956832239816) (lf 129751902421006) (lf 131956832239816) (lf 131956832239816)) (lf 3195205)))) (node (node (node (node (lf 873787397950750854) (lf 3359063) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 8486285992611741450374) (lf 9297870667660967264284) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7121298999747529801888) (lf 882803945067020336) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 68726792478821) (lf 6051225691885624573972) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 99516339658901) (lf 3539327) (lf 99516339658901) (lf 99516339658901)) (node (lf 131403519221903) (lf 1080949680529866780) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449747535) (lf 666607516339306504) (lf 7449747535) (lf 7449747535)) (node (lf 16175177905) (lf 7231862351899992031258) (lf 16175177905) (lf 16175177905))) (node (node (lf 18143888236565) (lf 954857688331354156) (lf 18143888236565) (lf 18143888236565)) (node (lf 93696104730989123072213014) (lf 806221308240166920) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 117661972889752) (lf 7231763265011608305676) (lf 117661972889752) (lf 117661972889752)) (node (lf 17114816731) (lf 1071944679626948640) (lf 17114816731) (lf 17114816731))) (node (node (lf 7010483411371519295630) (lf 109962706092076) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557187757) (lf 12013699092) (lf 106115557187757) (lf 106115557187757)) (node (lf 15369789603) (lf 7674728317161321299980) (lf 15369789603) (lf 15369789603)) (node (lf 3195157) (lf 8707709976285125509168) (lf 3195157) (lf 3195157)))) (node (node (node (lf 747680011046158471) (lf 3342687) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 97318121808009) (lf 8486276978811053899804) (lf 97318121808009) (lf 97318121808009)) (node (lf 1468229558850879559) (lf 999906877402497092) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 9298240007368016167116) (lf 8781370836397368541204) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671546515) (lf 12886040640) (lf 10671546515) (lf 10671546515)) (node (lf 35737416605737) (lf 9297996775047603634216) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396716473473078771784) (lf 6936696422425988169736) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2007251) (lf 792718201510559770) (lf 2007251) (lf 2007251))) (node (node (lf 33537050976269) (lf 1144021520219095098) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515577) (lf 936847137911209992) (lf 1515577) (lf 1515577)) (node (lf 8389402709) (lf 8781316788803793485836) (lf 8389402709) (lf 8389402709)) (node (lf 16980549821) (lf 792723699068698660) (lf 16980549821) (lf 16980549821))) (node (node (lf 10625756967207516209176) (lf 126455917625396) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100905971869) (lf 846775146571595802) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906676933) (lf 6051198666989325418510) (lf 15906676933) (lf 15906676933)) (node (lf 3326241) (lf 8707746011679214305340) (lf 3326241) (lf 3326241)))) (node (node (node (lf 147337511141389) (lf 3309933) (lf 147337511141389) (lf 147337511141389)) (node (lf 59926672416781) (lf 8855274910680699322396) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027399305) (lf 1071971072536854608) (lf 14027399305) (lf 14027399305)) (node (lf 110620845065368920025317422) (lf 130851816718356) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84122774184073) (lf 17046790270) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855301943827497320616) (lf 8855446056262632734764) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8043744303020015894674) (lf 9127378952) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566565) (lf 8191291202118238208026) (lf 8389566565) (lf 8389566565))) (node (node (lf 846764701413228692) (lf 1144052856904466556) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 864792845361676440) (lf 806241099718197260) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 105785658228184424664121374) (lf 7231844329804901122060) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140203773386943) (lf 8781587017975575740452) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1017911383462019235) (lf 131954818023496) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523341855) (lf 98417028677664) (lf 8523341855) (lf 8523341855)) (node (lf 15504007335) (lf 8707583856803861233678) (lf 15504007335) (lf 15504007335)) (node (lf 3522871) (lf 1071971067906097222) (lf 3522871) (lf 3522871)))) (node (node (node (lf 927837191354310794) (lf 3506553) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1062952877965025444) (lf 963856090218020892) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794243) (lf 8190984947447971807240) (lf 1794243) (lf 1794243)) (node (lf 1657386792662171728) (lf 1062930883168223252) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1269787) (lf 1135014319085289502) (lf 1269787) (lf 1269787)) (node (lf 103916265447589) (lf 9372080998813587701818) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 8781532959386884407304) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 122056528871456) (lf 2023655) (lf 2023655))) (node (node (lf 88521357615255) (lf 126454307012636) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064504349) (lf 1112519959240359948) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510223393) (lf 107761535320076) (lf 6510223393) (lf 6510223393)) (node (lf 139654084690112) (lf 13153910852) (lf 139654084690112) (lf 139654084690112))) (node (node (lf 1026919682362613922) (lf 138553901154406) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 11806208975238511067168) (lf 16577429564) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 131956832010408) (lf 7674638246268285353998) (lf 131956832010408) (lf 131956832010408)) (lf 3457353)))) (node (node (node (node (lf 565257) (lf 3490135) (lf 565257) (lf 565257)) (node (lf 10920724719606218145828) (lf 7822176177757792567324) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1613893) (lf 1112511165563125808) (lf 1613893) (lf 1613893)) (node (lf 68727060930605) (lf 7231817312605183361044) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 810733705035423890) (lf 13087506460) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1071961176731410598) (lf 1144000075715772444) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5302181903) (lf 8781316786604770230280) (lf 5302181903) (lf 5302181903)) (node (lf 1974449) (lf 8707601877799440515098) (lf 1974449) (lf 1974449))) (node (node (lf 15944730714125) (lf 1080958477897957420) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515671) (lf 806232303356608520) (lf 1515671) (lf 1515671)) (node (lf 778331) (lf 8707502790911056789516) (lf 778331) (lf 778331)) (node (lf 9372081034554964132026) (lf 8707863089876363362336) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191210140627843072142) (lf 126455380754476) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399665309) (lf 882803943187972116) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876069) (lf 936825693676290060) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 8191237171017337569328) (lf 3375385) (lf 3375385)))) (node (node (node (lf 92919001325703) (lf 3375461) (lf 92919001325703) (lf 92919001325703)) (node (lf 11342749833) (lf 9371720694350722990108) (lf 11342749833) (lf 11342749833)) (node (lf 40136939708425) (lf 1112518863486812228) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298226494919463764140) (lf 738671707447132180) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429642887) (lf 14228676692) (lf 14429642887) (lf 14429642887)) (node (lf 11215908654132681343016) (lf 9372080988917983051816) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1513271053890756680) (lf 8781370829800298774536) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2023635) (lf 8781442897289941483546) (lf 2023635) (lf 2023635))) (node (node (lf 88521223397525) (lf 116561319755860) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120639541) (lf 1071955126732570632) (lf 8120639541) (lf 8120639541)) (node (lf 1567320846489043028) (lf 6493947545257412608012) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 2089087) (lf 8781442902787499622436) (lf 2089087) (lf 2089087))) (node (node (lf 123708011454623) (lf 105565599039546) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808194401697948) (lf 936847139119169562) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369543845) (lf 7231790287708884205582) (lf 15369543845) (lf 15369543845)) (node (lf 3457321) (lf 1062952873400778812) (lf 3457321) (lf 3457321)))) (node (node (node (lf 112161729912970) (lf 3441009) (lf 112161729912970) (lf 112161729912970)) (node (lf 59927477723149) (lf 7379562406379015110684) (lf 59927477723149) (lf 59927477723149)) (node (lf 876623) (lf 1112519965682810988) (lf 876623) (lf 876623)) (node (lf 140203773452463) (lf 7674638249566820237332) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268893321) (lf 878294296783290396) (lf 10268893321) (lf 10268893321)) (node (lf 1080969475564863656) (lf 954858786567913518) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 7852433477) (lf 130851011411976) (lf 7852433477) (lf 7852433477)) (node (lf 7852433461) (lf 8781713113267584204826) (lf 7852433461) (lf 7852433461))) (node (node (lf 1302559) (lf 109961363914776) (lf 1302559) (lf 1302559)) (node (lf 105016045559963) (lf 1112496869495832588) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612319) (lf 8781370831999322030092) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114833089) (lf 107763951239216) (lf 17114833089) (lf 17114833089))) (node (node (lf 55528894308389) (lf 123159530176596) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114341567) (lf 1062947929088426016) (lf 17114341567) (lf 17114341567)) (node (lf 15504023753) (lf 7231862345302922264590) (lf 15504023753) (lf 15504023753)) (node (lf 3522875) (lf 8707863116264642429008) (lf 3522875) (lf 3522875)))) (node (node (node (lf 14161191059) (lf 3375485) (lf 14161191059) (lf 14161191059)) (node (lf 8707709976289488437388) (lf 8486511165991677591580) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1925259) (lf 6051171642093026263048) (lf 1925259) (lf 1925259)) (node (lf 16175194349) (lf 8781587009179482718228) (lf 16175194349) (lf 16175194349))) (node (node (lf 1270064576834273307) (lf 878297596123529256) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 134702859460757) (lf 1035944470581657684) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967038103) (lf 1071931485487415304) (lf 14967038103) (lf 14967038103)) (node (lf 1693419988264583224) (lf 7231916398394055458848) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 88521357582479) (lf 139648446742556) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860061) (lf 12013649934) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321377) (lf 129751768203276) (lf 15101321377) (lf 15101321377)) (node (lf 3227913) (lf 130855037943876) (lf 3227913) (lf 3227913))) (node (node (lf 3154452519) (lf 139654889193596) (lf 3154452519) (lf 3154452519)) (node (lf 12953575613) (lf 2023494) (lf 12953575613) (lf 12953575613)) (node (lf 7315742819) (lf 846754799969337358) (lf 7315742819) (lf 7315742819)) (lf 3244363))))) (node (node (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (node (lf 11342766215) (lf 6862900449926877265948) (lf 11342766215) (lf 11342766215)) (node (lf 106115557105825) (lf 14899634270) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906726115) (lf 999877188910628878) (lf 15906726115) (lf 15906726115))) (node (node (lf 29139004497941) (lf 3539325) (lf 29139004497941) (lf 29139004497941)) (node (lf 61027123585039) (lf 8486529180390187106332) (lf 61027123585039) (lf 61027123585039)) (node (lf 15906480325) (lf 7674485120582419595272) (lf 15906480325) (lf 15906480325)) (node (lf 16175194321) (lf 6936696432321592819738) (lf 16175194321) (lf 16175194321))) (node (node (lf 102815008776339) (lf 1135014319756378152) (lf 102815008776339) (lf 102815008776339)) (node (lf 9002839869819446395028) (lf 1144030862041350228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430052505) (lf 8781650052977196253192) (lf 14430052505) (lf 14430052505)) (node (lf 8389615675) (lf 846764695573987360) (lf 8389615675) (lf 8389615675))) (node (node (lf 87421577519247) (lf 105564391079976) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311901) (lf 1062927584633184270) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101206689) (lf 8191147079233580695564) (lf 15101206689) (lf 15101206689)) (node (lf 3326221) (lf 122059750096976) (lf 3326221) (lf 3326221)))) (node (node (node (lf 565269) (lf 3277149) (lf 565269) (lf 565269)) (node (lf 97318121824421) (lf 9297915703657241051164) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172896167502018) (lf 135802303070268) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13429788191944845590572) (lf 6051252713483388846100) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2080579607) (lf 13087637548) (lf 2080579607) (lf 2080579607)) (node (lf 1450033) (lf 9298194927933650157598) (lf 1450033) (lf 1450033)) (node (lf 16040730831) (lf 693629114103578632) (lf 16040730831) (lf 16040730831)) (node (lf 958563) (lf 10335338522) (lf 958563) (lf 958563))) (node (node (lf 4093878299) (lf 1080959577409585198) (lf 4093878299) (lf 4093878299)) (node (lf 1564839) (lf 16577003528) (lf 1564839) (lf 1564839)) (node (lf 14967070931) (lf 6493920523659648335884) (lf 14967070931) (lf 14967070931)) (node (lf 8389566525) (lf 11006427172) (lf 8389566525) (lf 8389566525))) (node (node (lf 53330676293663) (lf 102266258800686) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557138589) (lf 1062947928283119636) (lf 106115557138589) (lf 106115557138589)) (node (lf 13134604253569890156580) (lf 8707800028486463782924) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3195163) (lf 1071953475719970864) (lf 3195163) (lf 3195163)))) (node (node (node (lf 109962438189190) (lf 3424615) (lf 109962438189190) (lf 109962438189190)) (node (lf 6789194545579406164104) (lf 8855220867485170778140) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399365) (lf 135803645329478) (lf 14027399365) (lf 14027399365)) (node (lf 69826572574823) (lf 96766955749396) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 31338296188937) (lf 15436636262) (lf 31338296188937) (lf 31338296188937)) (node (lf 106114751783085) (lf 7822257251347178405932) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080987069898670280) (lf 7674584199774221926408) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1728691) (lf 8191237158922709663770) (lf 1728691) (lf 1728691))) (node (node (lf 103914386186381) (lf 1080989267981631588) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120639513) (lf 806229005090111500) (lf 8120639513) (lf 8120639513)) (node (lf 1826911) (lf 8191048000041778364428) (lf 1826911) (lf 1826911)) (node (lf 17114816735) (lf 8191237164420267802660) (lf 17114816735) (lf 17114816735))) (node (node (lf 1008894837821505688) (lf 131954281152576) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592287) (lf 1071955127940530202) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 7231817309306648477710) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 8707800059272789360708) (lf 3309873) (lf 3309873)))) (node (node (node (lf 148439304486927) (lf 3424627) (lf 148439304486927) (lf 148439304486927)) (node (lf 130304812916909) (lf 8265096193911231774748) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794253) (lf 6051162634893771505672) (lf 1794253) (lf 1794253)) (node (lf 9372026984762097385646) (lf 882786895523250196) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10268876937) (lf 954848892238331932) (lf 10268876937) (lf 10268876937)) (node (lf 1466531) (lf 9298059835337991585850) (lf 1466531) (lf 1466531)) (node (lf 14295916693) (lf 7231970428395444469768) (lf 14295916693) (lf 14295916693)) (node (lf 16443547829) (lf 8191093047033168429088) (lf 16443547829) (lf 16443547829))) (node (node (lf 18144022421519) (lf 98966515908636) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227824150620029082) (lf 999897532962947084) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161129118) (lf 738667309400621068) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16980517057) (lf 130853695766576) (lf 16980517057) (lf 16980517057))) (node (node (lf 125906229436579) (lf 126458870415456) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325167) (lf 98417297113124) (lf 17114325167) (lf 17114325167)) (node (lf 16175112361) (lf 107761669537806) (lf 16175112361) (lf 16175112361)) (lf 3522881)))) (node (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (node (lf 11745419399) (lf 8412426952121298173980) (lf 11745419399) (lf 11745419399)) (node (lf 12953526449) (lf 15972810803) (lf 12953526449) (lf 12953526449)) (node (lf 1941613) (lf 8781587005880947834894) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657363) (lf 3441023) (lf 86321931657363) (lf 86321931657363)) (node (lf 131403519221927) (lf 9371972895929856196636) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695823) (lf 81372987424776) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 8707583863400931000346) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8043618171440365453450) (lf 878300894926897196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 466967) (lf 1135039055815180400) (lf 466967) (lf 466967)) (node (lf 15101141145) (lf 6051171644292049518604) (lf 15101141145) (lf 15101141145)) (node (lf 16980599003) (lf 8707745996286051516448) (lf 16980599003) (lf 16980599003))) (node (node (lf 122608365592731) (lf 98967589650476) (lf 122608365592731) (lf 122608365592731)) (node (lf 95509714830349899919622172) (lf 1112477078823108628) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6913040483) (lf 846753700457709580) (lf 6913040483) (lf 6913040483)) (node (lf 3260687) (lf 130857722298476) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11208302727) (lf 3211615) (lf 11208302727) (lf 11208302727)) (node (lf 11879653543) (lf 7822194192156302082076) (lf 11879653543) (lf 11879653543)) (node (lf 1026937276964839618) (lf 135802839941188) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 139104396091565) (lf 7231844334202947633172) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671562903) (lf 13087703092) (lf 10671562903) (lf 10671562903)) (node (lf 35737416622121) (lf 7822203205952626606120) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714383) (lf 6051252706886319079432) (lf 16040714383) (lf 16040714383)) (node (lf 2023669) (lf 130852219371546) (lf 2023669) (lf 2023669))) (node (node (lf 33537319477261) (lf 107214464286772) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023591) (lf 1112496869227397128) (lf 2023591) (lf 2023591)) (node (lf 16846119067) (lf 7674512144379207122956) (lf 16846119067) (lf 16846119067)) (node (lf 16980598973) (lf 130852890460196) (lf 16980598973) (lf 16980598973))) (node (node (lf 10625612834976808796184) (lf 109963242962996) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472861) (lf 12013748250) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307497681093) (lf 8781713105571002810380) (lf 130307497681093) (lf 130307497681093)) (node (lf 3178785) (lf 8781650074967428808752) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1171595) (lf 3178861) (lf 1171595) (lf 1171595)) (node (lf 59926672416805) (lf 7822257242551085383708) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490495625) (lf 130853897093190) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833839) (lf 114359142055956) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10330428900450345598984) (lf 1597560) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132504104607917) (lf 8486457131592242069548) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430150867) (lf 96766150443016) (lf 14430150867) (lf 14430150867)) (node (lf 8121131109) (lf 999883785980395546) (lf 8121131109) (lf 8121131109))) (node (node (lf 103914386137229) (lf 1135039060579942512) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526441) (lf 1112479277309526028) (lf 12953526441) (lf 12953526441)) (node (lf 52232909938719) (lf 87970325725196) (lf 52232909938719) (lf 52232909938719)) (node (lf 17114587327) (lf 1071946878650204196) (lf 17114587327) (lf 17114587327))) (node (node (lf 1008911880453062808) (lf 123158724870216) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523341883) (lf 16577200160) (lf 8523341883) (lf 8523341883)) (node (lf 13208400238163494748198) (lf 6936696425724523053070) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3522869) (lf 8781713136357328388164) (lf 3522869) (lf 3522869)))) (node (node (node (lf 783713206178758790) (lf 3424633) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130303739076749) (lf 9298113862040845713436) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794255) (lf 7231754255613330292744) (lf 1794255) (lf 1794255)) (node (lf 62129856946225) (lf 8781532965983954173972) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12416458905) (lf 85771236081692) (lf 12416458905) (lf 12416458905)) (node (lf 93091568025198314593337380) (lf 9298194943326812946490) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443416725) (lf 882780298453483528) (lf 16443416725) (lf 16443416725)) (node (lf 974951) (lf 107762877497376) (lf 974951) (lf 974951))) (node (node (lf 52228882915351) (lf 116558702215196) (lf 52228882915351) (lf 52228882915351)) (node (lf 35738222026797) (lf 1071933684510515212) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510338129) (lf 8781388846397831544844) (lf 6510338129) (lf 6510338129)) (node (lf 139654890127552) (lf 122058407919676) (lf 139654890127552) (lf 139654890127552))) (node (node (lf 125906229502117) (lf 139653010145376) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568176) (lf 12013928496) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 131956832239784) (lf 130851414065166) (lf 131956832239784) (lf 131956832239784)) (lf 3162439)))) (node (node (node (node (lf 106505) (lf 3408215) (lf 106505) (lf 106505)) (node (lf 1384489) (lf 9371657643955939688476) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 1112496871911751728) (lf 1614019) (lf 1614019)) (node (lf 68726792478765) (lf 84672327663636) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117108525703317) (lf 10201686040) (lf 117108525703317) (lf 117108525703317)) (node (lf 131403384938639) (lf 9298239962830412316700) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465167) (lf 7674512142180183867400) (lf 5436465167) (lf 5436465167)) (node (lf 16175177937) (lf 738675005982015514) (lf 16175177937) (lf 16175177937))) (node (node (lf 18143888236557) (lf 954870334929666092) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515699) (lf 1112466082901360648) (lf 1515699) (lf 1515699)) (node (lf 123159665246360) (lf 639588117598289932) (lf 123159665246360) (lf 123159665246360)) (node (lf 17114816699) (lf 8191291205416773091360) (lf 17114816699) (lf 17114816699))) (node (node (lf 8191075032088930599054) (lf 116559775957036) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557187741) (lf 16577101844) (lf 106115557187741) (lf 106115557187741)) (node (lf 15504007331) (lf 8191237151226128269324) (lf 15504007331) (lf 15504007331)) (node (lf 3227925) (lf 8781496952580097933360) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 11879653541) (lf 8855211860285916020764) (lf 11879653541) (lf 11879653541)) (node (lf 1468229559387799623) (lf 1062957271447273523) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 9298240007368016167084) (lf 90169885884436) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14429642899) (lf 13087801408) (lf 14429642899) (lf 14429642899)) (node (lf 62125695672361) (lf 8486457129393218813992) (lf 62125695672361) (lf 62125695672361)) (node (lf 1513262256791076936) (lf 7231844327605877866504) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007219) (lf 7674638252865355120666) (lf 2007219) (lf 2007219))) (node (node (lf 1946329101) (lf 1026927930309902400) (lf 1946329101) (lf 1946329101)) (node (lf 4362543157) (lf 1112503466297262088) (lf 4362543157) (lf 4362543157)) (node (lf 6510256157) (lf 5903651734897633214476) (lf 6510256157) (lf 6510256157)) (node (lf 16980484285) (lf 7674638258362913259556) (lf 16980484285) (lf 16980484285))) (node (node (lf 88521357631641) (lf 131953475846196) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100905906333) (lf 882803943590625306) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906676901) (lf 81373390077966) (lf 15906676901) (lf 15906676901)) (node (lf 3375401) (lf 8781532987974186729532) (lf 3375401) (lf 3375401)))) (node (node (node (lf 112711552966797) (lf 3342701) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538124849165) (lf 837755300651417628) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399305) (lf 1112519963803762768) (lf 14027399305) (lf 14027399305)) (node (lf 110621361578709332567638062) (lf 6936768486617095995412) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10268893333) (lf 17047249022) (lf 10268893333) (lf 10268893333)) (node (lf 1080961229026328744) (lf 9372080991117006307372) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1744981) (lf 114358336749576) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 8707800036183045177370) (lf 8389566549) (lf 8389566549))) (node (node (lf 846764701413228684) (lf 94568200896536) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11585104751533025091634) (lf 846775145632071692) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123710025195679) (lf 720652910891106316) (lf 123710025195679) (lf 123710025195679)) (node (lf 9408965512754617893054) (lf 8707863092075386617892) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1351717) (lf 13422755912) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 936847139521822752) (lf 12953575611) (lf 12953575611)) (node (lf 16040911015) (lf 90169483231246) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 1062971565098647622) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7600842271574514024582) (lf 3539321) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1062946280693858444) (lf 9298122869240100470812) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1925315) (lf 8707493781512778776584) (lf 1925315) (lf 1925315)) (node (lf 1657386792662171696) (lf 1071938082557181972) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 32437673631771) (lf 774711504212951080) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916265447573) (lf 8412670170690432434248) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641470535) (lf 936823494653034504) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023639) (lf 129753110380576) (lf 2023639) (lf 2023639))) (node (node (lf 88521357615247) (lf 131951865233436) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860085) (lf 806225706689396750) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585320401457250336) (lf 9395814412) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 138554573062336) (lf 114362363281476) (lf 138554573062336) (lf 138554573062336))) (node (node (lf 1026919682631049378) (lf 16107110512) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11806208974138999439392) (lf 13154803780) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 131956697792680) (lf 8191147080333092323342) (lf 131956697792680) (lf 131956697792680)) (lf 3490121)))) (node (node (node (node (lf 172045) (lf 3539287) (lf 172045) (lf 172045)) (node (lf 10920688686960707141640) (lf 8264898035527627112476) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 55531042054213) (lf 1112518862144634928) (lf 55531042054213) (lf 55531042054213)) (node (lf 68726792429613) (lf 693635711173345300) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 954848893111279762) (lf 10604339230) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1071953480082833550) (lf 9372080982320913285148) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7449862223) (lf 6051225685288554807304) (lf 7449862223) (lf 7449862223)) (node (lf 16174948529) (lf 8781388854094412939290) (lf 16174948529) (lf 16174948529))) (node (node (lf 33537051025429) (lf 1080971124496269356) (lf 33537051025429) (lf 33537051025429)) (node (lf 2023609) (lf 806234502379896840) (lf 2023609) (lf 2023609)) (node (lf 745555) (lf 5682263784414951669772) (lf 745555) (lf 745555)) (node (lf 2072701) (lf 8781713116566119088160) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 131952938975276) (lf 1318945) (lf 1318945)) (node (lf 103916399599773) (lf 98416223371284) (lf 103916399599773) (lf 103916399599773)) (node (lf 59930162520101) (lf 999876089399001100) (lf 59930162520101) (lf 59930162520101)) (node (lf 3408153) (lf 8707746005082144538672) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110511187370119) (lf 3391845) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716705222793) (lf 6862972507520915324956) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120453641) (lf 1071964475467087940) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007367613317292) (lf 7674584206371291693076) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7895918115861830975622) (lf 14362894422) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11216124826914795126824) (lf 6641611587432091074604) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8855446076609906966728) (lf 90169080578056) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056419) (lf 7231970438291049119770) (lf 2056419) (lf 2056419))) (node (node (lf 88521223397517) (lf 1135023663659057236) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543145) (lf 806222408020246540) (lf 4362543145) (lf 4362543145)) (node (lf 1567305452923551772) (lf 6936669403027247153164) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 14093884496544902529086) (lf 7231970443788607258660) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 106113677893785) (lf 116560715481146) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298010295745849426076) (lf 1112503467505221658) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134706081079493) (lf 666610814874189838) (lf 134706081079493) (lf 134706081079493)) (node (lf 3359023) (lf 1071960072789737532) (lf 3359023) (lf 3359023)))) (node (node (node (lf 918828892453707914) (lf 3457393) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 103915728511141) (lf 7822320292945868685340) (lf 103915728511141) (lf 103915728511141)) (node (lf 876635) (lf 5239505895649074839560) (lf 876635) (lf 876635)) (node (lf 9372026984762366017742) (lf 8707655917696434176020) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88520954912905) (lf 878296495806578716) (lf 88520954912905) (lf 88520954912905)) (node (lf 434227) (lf 8855446057362144362542) (lf 434227) (lf 434227)) (node (lf 5704818709) (lf 6936768480020026228744) (lf 5704818709) (lf 5704818709)) (node (lf 16980549861) (lf 90170691190816) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022454295) (lf 86871887822876) (lf 18144022454295) (lf 18144022454295)) (node (lf 138001394393243) (lf 98415686500364) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579551) (lf 90169349013516) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114734817) (lf 11811733552) (lf 17114734817) (lf 17114734817))) (node (node (lf 55528894341157) (lf 125358553464916) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 12013830180) (lf 12819325103) (lf 12819325103)) (node (lf 15504023721) (lf 738668408912248846) (lf 15504023721) (lf 15504023721)) (node (lf 3277117) (lf 8781650092559614853200) (lf 3277117) (lf 3277117)))) (node (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 8855446047466539712540) (lf 1433647) (lf 1433647)) (node (lf 8634058124478226382986) (lf 78074452492296) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16175194349) (lf 8707863083279293595668) (lf 16175194349) (lf 16175194349))) (node (node (lf 87421711769747) (lf 878300894658461736) (lf 87421711769747) (lf 87421711769747)) (node (lf 134702322458773) (lf 1080980466855444564) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951382) (lf 8191291192222633558024) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 206716307161144) (lf 792721500045443104) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 122606352326807) (lf 95668115193886) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738221977645) (lf 16577052686) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101321425) (lf 130851279847436) (lf 15101321425) (lf 15101321425)) (node (lf 3178765) (lf 13959299142) (lf 3178765) (lf 3178765))) (node (node (lf 6912548903) (lf 6346382606463792283672) (lf 6912548903) (lf 6912548903)) (node (lf 106115691323553) (lf 13959299123) (lf 106115691323553) (lf 106115691323553)) (node (lf 8255283307) (lf 882783596988366862) (lf 8255283307) (lf 8255283307)) (lf 3260747))))) (node (node (node (node (node (lf 1597575) (lf 3244369) (lf 1597575) (lf 1597575)) (node (lf 15503532199) (lf 7822131141761518780444) (lf 15503532199) (lf 15503532199)) (node (lf 12953559217) (lf 16577708126) (lf 12953559217) (lf 12953559217)) (node (lf 16846266603) (lf 1062927584633339918) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (node (lf 11142328850567662002214) (lf 8855464061865049227292) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 13758931085) (lf 8707502788712033533960) (lf 13758931085) (lf 13758931085)) (node (lf 16175194289) (lf 7231844337501482516506) (lf 16175194289) (lf 16175194289))) (node (node (lf 6862900449933387776138) (lf 1144021519011135528) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9002857884217955877012) (lf 9372081013107238862932) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101239497) (lf 8781713103371979554824) (lf 15101239497) (lf 15101239497)) (node (lf 8523833403) (lf 8781496943784004911136) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606218076311) (lf 109962437656616) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570810925) (lf 1062947927880466446) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843361) (lf 8707655913298387664908) (lf 1843361) (lf 1843361)) (node (lf 3162383) (lf 129756331606096) (lf 3162383) (lf 3162383)))) (node (node (node (lf 565285) (lf 3293533) (lf 565285) (lf 565285)) (node (lf 92919941079177) (lf 9371702679952213475356) (lf 92919941079177) (lf 92919941079177)) (node (lf 954875284611965122) (lf 999902483382517820) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 13429788193594314358828) (lf 87970862596116) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5838675991) (lf 11678081070) (lf 5838675991) (lf 5838675991)) (node (lf 26941189365801) (lf 9298239963929923944478) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027448463) (lf 7674539163777948139528) (lf 14027448463) (lf 14027448463)) (node (lf 958547) (lf 114359544709146) (lf 958547) (lf 958547))) (node (node (lf 18143888187405) (lf 1135014320159031342) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564823) (lf 806241099449761800) (lf 1564823) (lf 1564823)) (node (lf 16846151899) (lf 6936642381429482881036) (lf 16846151899) (lf 16846151899)) (node (lf 8389500989) (lf 114360215797796) (lf 8389500989) (lf 8389500989))) (node (node (lf 35736342732825) (lf 105564793733166) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472885) (lf 1112518860265586708) (lf 139101174472885) (lf 139101174472885)) (node (lf 15906676963) (lf 8781587004781436207116) (lf 15906676963) (lf 15906676963)) (node (lf 3277083) (lf 8191291214212866113584) (lf 3277083) (lf 3277083)))) (node (node (node (lf 900812294652502150) (lf 3457383) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1417261) (lf 783712105122873372) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 122057803939910) (lf 14027399365) (lf 14027399365)) (node (lf 62129856897071) (lf 103364025614356) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10330320810210796666888) (lf 16107266160) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106114751783081) (lf 9297996777246626889772) (lf 106114751783081) (lf 106114751783081)) (node (lf 1080987069898653896) (lf 8191093033839028895752) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9224480056518695862450) (lf 8707745992987516633114) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521223348365) (lf 125357412778084) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526453) (lf 693631316415168524) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701911) (lf 8707556834106585333772) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816703) (lf 8707745998485074772004) (lf 17114816703) (lf 17114816703))) (node (node (lf 8265006124671624773784) (lf 12885884992) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523358271) (lf 806234503990509600) (lf 8523358271) (lf 8523358271)) (node (lf 61029808365639) (lf 8707556835206096961550) (lf 61029808365639) (lf 61029808365639)) (node (lf 3326257) (lf 8781587035567761784900) (lf 3326257) (lf 3326257)))) (node (node (node (lf 148439304617999) (lf 3252619) (lf 148439304617999) (lf 148439304617999)) (node (lf 130304007577741) (lf 8412670146501176623132) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925325) (lf 76974940848136) (lf 1925325) (lf 1925325)) (node (lf 9372022478413690945710) (lf 7674728321559367811092) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12416393365) (lf 954870333855924252) (lf 12416393365) (lf 12416393365)) (node (lf 1466515) (lf 8855392020763685584954) (lf 1466515) (lf 1466515)) (node (lf 117112149942421) (lf 846751501434454024) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443416757) (lf 8707601881097975398432) (lf 16443416757) (lf 16443416757))) (node (node (lf 52229017165847) (lf 102265050841116) (lf 52229017165847) (lf 52229017165847)) (node (lf 1126003273486450842) (lf 1112511163147206668) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918370892693662) (lf 7674584201973245181964) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16980385985) (lf 107764756545596) (lf 16980385985) (lf 16980385985))) (node (node (lf 99517413531813) (lf 131956428636256) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 999897534573559844) (lf 17114325151) (lf 17114325151)) (node (lf 15369576617) (lf 9530032142) (lf 15369576617) (lf 15369576617)) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 8855148809891132719132) (lf 15503581351) (lf 15503581351)) (node (lf 12953526433) (lf 15973376110) (lf 12953526433) (lf 12953526433)) (node (lf 68727060930667) (lf 8781713106670514438158) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 99516071190675) (lf 3473791) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015240155279) (lf 1035913684256079900) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436465223) (lf 6493920521460625080328) (lf 5436465223) (lf 5436465223)) (node (lf 1974509) (lf 90170288537626) (lf 1974509) (lf 1974509))) (node (node (lf 8043618172539877081226) (lf 878304193461829676) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 516135) (lf 9372081028500401651824) (lf 516135) (lf 516135)) (node (lf 123159665344712) (lf 78074720927756) (lf 123159665344712) (lf 123159665344712)) (node (lf 16980598971) (lf 936836688792567840) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606218043535) (lf 102266124582956) (lf 122606218043535) (lf 122606218043535)) (node (lf 95509714830349899516968988) (lf 806234503185203220) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7181492323) (lf 8781496932788888633356) (lf 7181492323) (lf 7181492323)) (node (lf 3293455) (lf 7231970450385677025328) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10134610055) (lf 3277151) (lf 10134610055) (lf 10134610055)) (node (lf 11342766217) (lf 8264916049926136627228) (lf 11342766217) (lf 11342766217)) (node (lf 56630687899719) (lf 936856486645727300) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104127590573) (lf 7674566191972782178324) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268893319) (lf 12483387450) (lf 10268893319) (lf 10268893319)) (node (lf 62125695688745) (lf 9297942731852075089960) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712209) (lf 87970057289736) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 6936768489915630878746) (lf 2056437) (lf 2056437))) (node (node (lf 2214830093) (lf 1135009370007896122) (lf 2214830093) (lf 2214830093)) (node (lf 2023575) (lf 98415418064904) (lf 2023575) (lf 2023575)) (node (lf 1126021967331868826) (lf 8191020978444014092300) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139105067180221) (lf 6936768495413189017636) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10625756950164884652056) (lf 123157382692916) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 103915996946589) (lf 16577151002) (lf 103915996946589) (lf 103915996946589)) (node (lf 125909316706469) (lf 5682263785514463297550) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211553) (lf 8781713125362212110384) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1269899) (lf 3195245) (lf 1269899) (lf 1269899)) (node (lf 33538393350157) (lf 8264979100320919928860) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490495625) (lf 135805658841158) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324271) (lf 122055723565076) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10330428900450345582600) (lf 16912572540) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132504104607913) (lf 954857687056285740) (lf 132504104607913) (lf 132504104607913)) (node (lf 14295916691) (lf 103363220307976) (lf 14295916691) (lf 14295916691)) (node (lf 8121131093) (lf 1062934181703106586) (lf 8121131093) (lf 8121131093))) (node (node (lf 6936696433977169445004) (lf 138551552344184) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953526425) (lf 12013633548) (lf 12953526425) (lf 12953526425)) (node (lf 69825364418591) (lf 6493974566855176880140) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204578824415) (lf 8191291207615796346916) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 11208532131) (lf 125357748158536) (lf 11208532131) (lf 11208532131)) (node (lf 4228243487) (lf 1112485875721568288) (lf 4228243487) (lf 4228243487)) (node (lf 13208400242012120989734) (lf 7231844330904412749838) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3359031) (lf 999913472794427462) (lf 3359031) (lf 3359031)))) (node (node (node (lf 927828394254614662) (lf 3449251) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 130304812884109) (lf 9371900838335818137628) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925327) (lf 630578719320277000) (lf 1925327) (lf 1925327)) (node (lf 62129856716849) (lf 936830091722801172) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12416393353) (lf 107212853674012) (lf 12416393353) (lf 12416393353)) (node (lf 93091568025198314593337364) (lf 9298239979323086733370) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 8191237149027105013768) (lf 134704470204565) (lf 134704470204565)) (node (lf 974935) (lf 10737991712) (lf 974935) (lf 974935))) (node (node (lf 52228882915343) (lf 123155772080156) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311931) (lf 1071955127001006092) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338081) (lf 96766418878476) (lf 6510338081) (lf 6510338081)) (node (lf 139654889996480) (lf 129754989428796) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 810742502202319010) (lf 131956697071716) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 11806208975238779568160) (lf 16577331248) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1080990369708572840) (lf 7231916388498450808846) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3211591)))) (node (node (node (node (lf 172041) (lf 3424599) (lf 172041) (lf 172041)) (node (lf 26940786647049) (lf 6346436651858344083484) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728707) (lf 135801497763888) (lf 1728707) (lf 1728707)) (node (lf 68727060930661) (lf 6493947549655459119124) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117110136316053) (lf 13087473688) (lf 117110136316053) (lf 117110136316053)) (node (lf 131404458745999) (lf 9372026939125384740892) (lf 131404458745999) (lf 131404458745999)) (node (lf 6375989319) (lf 8191020976244990836744) (lf 6375989319) (lf 6375989319)) (node (lf 132507057660081) (lf 7674584209669826576410) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 33537319477275) (lf 1008913530458210348) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564857) (lf 806225706286743560) (lf 1564857) (lf 1564857)) (node (lf 123159531028632) (lf 7674485122781442850828) (lf 123159531028632) (lf 123159531028632)) (node (lf 16846250171) (lf 8707800039481580060704) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191210140627843104918) (lf 117659287601196) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472891) (lf 1112485874916261908) (lf 139101174472891) (lf 139101174472891)) (node (lf 15772442787) (lf 8707745985290935238668) (lf 15772442787) (lf 15772442787)) (node (lf 3293461) (lf 882802288686039088) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168319113) (lf 774704905868115996) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 1062957276212330564) (lf 1646665) (lf 1646665)) (node (lf 8855504637150434525356) (lf 6493992585651732906004) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671546503) (lf 13423370312) (lf 10671546503) (lf 10671546503)) (node (lf 62126769446957) (lf 9298113868637915480104) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513271052884099144) (lf 7674566185375712411656) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2056439) (lf 8191147086930162090010) (lf 2056439) (lf 2056439))) (node (node (lf 4093878293) (lf 954873081494143048) (lf 4093878293) (lf 4093878293)) (node (lf 3825639465) (lf 999897532694511624) (lf 3825639465) (lf 3825639465)) (node (lf 8389402653) (lf 6051225687487578062860) (lf 8389402653) (lf 8389402653)) (node (lf 139104664527037) (lf 8191147092427720228900) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 106113677910173) (lf 138550545711156) (lf 106113677910173) (lf 106113677910173)) (node (lf 7084401006900703232156) (lf 1112496870435356698) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16443547845) (lf 6493920524759159963662) (lf 16443547845) (lf 16443547845)) (node (lf 3408169) (lf 936852081955356732) (lf 3408169) (lf 3408169)))) (node (node (node (lf 94568470126730) (lf 3285391) (lf 94568470126730) (lf 94568470126730)) (node (lf 59927477723173) (lf 9297996768450533867548) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646729) (lf 1062971569863491678) (lf 1646729) (lf 1646729)) (node (lf 132507192058031) (lf 7231916391796985692180) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 88520954929289) (lf 878287699444989976) (lf 88520954929289) (lf 88520954929289)) (node (lf 1080969475564880044) (lf 9297996778346138517550) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5704933445) (lf 122054918258696) (lf 5704933445) (lf 5704933445)) (node (lf 8389566517) (lf 8781587012478017601562) (lf 8389566517) (lf 8389566517))) (node (node (lf 846763051944411276) (lf 95667712540696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 94905178124558541550665754) (lf 1112492471449255948) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862871) (lf 7674566187574735667212) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114833137) (lf 8781713118765142343716) (lf 17114833137) (lf 17114833137))) (node (node (lf 29140078370853) (lf 138551887888456) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 1112503467907874848) (lf 12953575599) (lf 12953575599)) (node (lf 1108016365720846502) (lf 6493992582353198022670) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391803) (lf 1071978764487606342) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 1062952877965025420) (lf 9371909845535072895004) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925339) (lf 8781280757807751200776) (lf 1925339) (lf 1925339)) (node (lf 1657386792661942320) (lf 8191291198819703324692) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1270064574955225115) (lf 878296496611885096) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 101716973625493) (lf 9298185943824139583560) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 999873890375745544) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 206716307161204) (lf 130852622024736) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 105014166282395) (lf 10469965852) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064438813) (lf 806229005224329230) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101321425) (lf 114358605185036) (lf 15101321425) (lf 15101321425)) (node (lf 3547567) (lf 122058944790596) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682631073957) (lf 138554572243056) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 106115691421873) (lf 16577495108) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925227) (lf 8707655914397899292686) (lf 1925227) (lf 1925227)) (lf 3162443)))) (node (node (node (node (lf 303117) (lf 3178845) (lf 303117) (lf 303117)) (node (lf 10920724715757726105608) (lf 8412471988117571960860) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 6778691653) (lf 1112519961656279088) (lf 6778691653) (lf 6778691653)) (node (lf 13429788193594314408036) (lf 7674539170375017906196) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 954862087250813074) (lf 13087522846) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1071961176731410574) (lf 9297942726354516951070) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6375989263) (lf 84671522357256) (lf 6375989263) (lf 6375989263)) (node (lf 16174948529) (lf 96767358402586) (lf 16174948529) (lf 16174948529))) (node (node (lf 1946378261) (lf 107213927415852) (lf 1946378261) (lf 1946378261)) (node (lf 1564851) (lf 1112479277041090568) (lf 1564851) (lf 1564851)) (node (lf 1007707) (lf 5903624713299868942348) (lf 1007707) (lf 1007707)) (node (lf 8389615725) (lf 96768029491236) (lf 8389615725) (lf 8389615725))) (node (node (lf 35736342749213) (lf 11543707692) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100906021037) (lf 936847138716516372) (lf 139100906021037) (lf 139100906021037)) (node (lf 64328745918533) (lf 1062926485121712140) (lf 64328745918533) (lf 64328745918533)) (node (lf 3490073) (lf 8781532981377116962864) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261243017) (lf 3457381) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416589993) (lf 7822203199355556839452) (lf 12416589993) (lf 12416589993)) (node (lf 44535120437257) (lf 1071964471440556100) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 8191093040436098662420) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 15033524320) (lf 1253401) (lf 1253401)) (node (lf 11216124835161333678124) (lf 7379481350381815316524) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1008921229322191048) (lf 6493992579054663139336) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056371) (lf 846761397039104026) (lf 2056371) (lf 2056371))) (node (node (lf 103914654638235) (lf 1135023667417153620) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362543129) (lf 806225706555179020) (lf 4362543129) (lf 4362543129)) (node (lf 1567320846489042972) (lf 7231817308207136849932) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 14093884496544902398014) (lf 846766894597242916) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 123708011454621) (lf 123157785346106) (lf 123708011454621) (lf 123708011454621)) (node (lf 1564735) (lf 999897533902471194) (lf 1564735) (lf 1564735)) (node (lf 130307497435301) (lf 8707529813608332689422) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440943) (lf 936856480001867844) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 97318390243469) (lf 8265042150715703230492) (lf 97318390243469) (lf 97318390243469)) (node (lf 181426532859982) (lf 5460866824533992112136) (lf 181426532859982) (lf 181426532859982)) (node (lf 9372026984762366017710) (lf 7231970434992514236436) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 101715631349909) (lf 783712106397941788) (lf 101715631349909) (lf 101715631349909)) (node (lf 483379) (lf 1135002771931463726) (lf 483379) (lf 483379)) (node (lf 7852433429) (lf 7231916385199915925512) (lf 7852433429) (lf 7852433429)) (node (lf 16980549845) (lf 6936714450018637217824) (lf 16980549845) (lf 16980549845))) (node (node (lf 18144022454287) (lf 92369446043676) (lf 18144022454287) (lf 18144022454287)) (node (lf 138001528610971) (lf 135799081844748) (lf 138001528610971) (lf 138001528610971)) (node (lf 9371954918371161194702) (lf 6493992581253686394892) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17114734785) (lf 114361021104176) (lf 17114734785) (lf 17114734785))) (node (node (lf 95119098552483) (lf 131955623329876) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819325087) (lf 16577232932) (lf 12819325087) (lf 12819325087)) (node (lf 16175128745) (lf 8707601871202370748430) (lf 16175128745) (lf 16175128745)) (node (lf 3350935) (lf 8781713142954398154832) (lf 3350935) (lf 3350935)))) (node (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 26941189316623) (lf 1008892086491807772) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432133) (lf 6493893499862860808200) (lf 14027432133) (lf 14027432133)) (node (lf 132507192107217) (lf 8781713109969049321492) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 102815008792731) (lf 1026927928699289640) (lf 102815008792731) (lf 102815008792731)) (node (lf 6936804533563976614036) (lf 9298239993616737894484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150857) (lf 8707800026287440527368) (lf 14430150857) (lf 14430150857)) (node (lf 2056315) (lf 7674638256163890004000) (lf 2056315) (lf 2056315))) (node (node (lf 105014166282383) (lf 94569274638376) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221977629) (lf 882803942785318926) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025113761) (lf 7231916387398939181068) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195149) (lf 14898937926) (lf 3195149) (lf 3195149))) (node (node (lf 6912598055) (lf 8855220865286147522584) (lf 6912598055) (lf 6912598055)) (node (lf 12953575601) (lf 13960110160) (lf 12953575601) (lf 12953575601)) (node (lf 8255299691) (lf 7674728318260832927758) (lf 8255299691) (lf 8255299691)) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p31279 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ef2855c45b1faa42ac7dc50ad88b63c4478290ab84a2188a854c84f08b6188c67c80151b3d429e37a86f10ad14296232846121471bd4378855ea1431a1c330509f9e2241e46aa47a790ae1e9a84ec68b0cc5426e3a48564a12f1cb439986c6a12b213443b87a301ed4246275809ca0f31c9c83c508b8d061dd283cc25b02723ade3118eaf9ffa014a6fac62311a7159c41348cf8802103c19848cb88c611a4459c2e705ca004a32cc7750cb21dba457c8310f8922ae12180e3008d228e0bd817f066122762b984ba8acf20c44294563890e01721b0c56708da158a180c2e307320c0c180836103c601e40094895889a10aa400c7010dd6192439e47e185c2024c1a5830283470b8c0d1479f8d12130a3bdc5870ee91bf62ea82128df3200422f41bb8f0a1f7c40641a387be0d820ccc451097d03d6433877a801306642048861119e22bc0d180f5036e22744658009037503d645f88cf0a6e2262004c6cb0dd2102443088af0012013c02580f5113206f444a80a5068a1be443988370f3e032404181568377233c23d8469009e012c757837506f222ac451827104ee07b4347863283472184457804f037e06ec44c889d06f603d4757419f8532083c32e41999dd200260d188cf033e00240ce875b033237d20cfc1a3119e1d9c004c8b3001206740cf87e1009e013423c819508e2157c05c819307be0efc2a288d3115e232c375870706821cfc37e8887a0f2221a6e1c789118f21e442747e1809e06740269091033f22cc84581a3033a013c025889d033e233c1e2815102aa0e84041809501260da445788cb117222ac1a086cf1fca1f841774009834600243ac88ce80130024459419988f2013c238804d0aca157c27d81988347370c38e819d08f611e4234804f08e2013445f8eb7212e37d484d88950346227484a83d90826064c1d484fb1146157c3af88c70c72186c7b1509b9bea3adc6e188bf20b6140429988b8a0b711e4238905b07b6157a6fac19d009e01340ca8df4a12f425c44c4eb79b861c7445980090edd370e75b8dc3116537d66fa889ca12f013c0258119025e34ea6e1c7690ec2425c0ce804f0096227446988c71196370c37583d30e021b2c39f88871116222443f887b0fae426c0aa8861113222bc1bd835785be03d41ab509b86d21ca430d88a307520e4c44c88af0232426616f8356a12f0674027804d21214256027804d21270c6c18b81929d6f3adc0ce804f009a2274848c5790329423e44488869d6f0fa40ce804f0096056c1e2908b033e05540a883690106024c04a88ab11720cd436d82ef0fc20fb26fac04f009a370c75b815f1be9370e027804d02c605ac6e1508d8a4605bc07b47eb90f21faa811c6850979002e3f888670f1500260ce804f001600240008471009a42340ca855d07ce064c81188bf03562252846c89d034a22fa845c89d03422252844c0e50085421e04382ee8fab22243ea50858dd21bf20cfc899033e2272832c5a70d8d414683282ee853f414414f508381d6010a833c2dd0da2419a840c0eb038d419e374833b20cd41fe070809a90270f9433047cd8dd21b3c7fc86fb20f2204a3bbc7770f990bbe16e82ee833f067c459507d90fe204283dc2e1074e0d1c3708302a0f32224434507186861ba48385077a0de08823ddc85f0f7541d66a681191a7141ce3f1886d90de21b2183c2e1060d218602782e310c141c611086fb20df1eec42f8870a0db0b841a38302a0d718b413b506986861ba416e86d103ae419e37d82ed20cb1f24435419987b2064a0cac195064e0662831c11f1a69418643c87ae9c33048c70c47e58eee1f92430c3d506c1211e40c885f108d1e7643f879c8ef31de443086aa8fc31f843e4c87f0f911f3e3bc87cf06251ee643787b890832224420485d90be2172708c12f1c21417e35f8330a0bb1c24363505b88f211c4027804d001600240008561204606e40c950598dca0c1282bc439165d415617186f10e2a1b1a829cf2504b23e02828d0511eea10ec7be5051887e10f47b9504f85c20c02182c2e1060941360728046a0973c7c7b182591add412612d8f58a08f0f24822c70506ab0b7c1aa504388ae0112820c88910250a7e025903f053e32f281fcc7118da10e4637429f84b2336214ec29d064a0a7a81ec1cf042540ee17183630d6e0cc217fc2e105fd40e61718360a06f1b7c39c503580f20422819c147205d40c604a902f80960162816c40d07fe0cc2815c04b04da122402d50298096121c02d5027869a0d440e5502584be016a811c0ad0156158423c8012a04301340384ffb80963fea80fc781203b215c412501b8416082433050198c0611f280bc0dd0135405626e8540a0270a0c03350118a5211f2807c4a50d0a1302806c2410089205627b86ab102a21fc43147ed90ee1fb2805c66d0c4140261eb82a2a00f030c0d750058476011233fc4810cfe129426050038efa1e1e43b878681af035c198500190ee1e8a7ffc7a510f21e227fec85310621e0a7fdc48300b5131e2538070898b131423084c686230c3418883ee9ff3132c27b408d811a004a7fbc4a90cc93fd6379820706613fce25680749fe3121c2144fef878a06941f94fed8de2196c7f5c20f0bad3fa627e80b10a2d3f9e2c685a2847f08fc11683309fcb0cd41b583ec9fc716342e541df83be004a37bc6e90ded) (ReplayFast.packedGroup 6 0x3f5c73a86230afe04dc42884bf10ae20942a084dd088a3f0a766c4832066123422d84591c0e36f4311885110ae209409b853f0a8215ac26e84bf088a37f275bc7bf1ef93a262c0909a99f301643df8cf91d12128475b4ebf8ea6159275bc2a504ee26743448f829d13116c70390791a2939863a486629c3b1d243b94cf988b63f4483c8d9a80c301840988eee90a71c3c1b147c588321b1a030d0bf0f8a3bbc1f580590f7e123422d88531f023df43118483109e21e43d78de7094201847c190950361214e1f5845b1d6d1f163e28dd108b63e04311885310621e0c0298d7496630d3c209419985ee027a094c8cf0395016602c81290f7e06647be47d188b203da0ccc4830b1212340cc412980b21efc0948d8d1f6e00546738021003a00a47d88e6108920ba606e8042825301643df812916620ba40ba81251a8200540998ca50042387401480dd0086112476042e980b21efc6e88129166204443e882e8966312346cd86a1024242e40ba8eca8fa33744026848d030242a485c88790f861a842bf8073039209f41f482be8d43366c263c01519e904a66e8805908b604a40ad81750d42214c3e888311a821e0c029412982521efc6e88b3105d30a9424690b9098e127417482770d122672263cd9d002a33da094c0590f7e3744598804d091a06042bf90a900e621e413e87c3057e0fa40e581c902520662174d0c919f504a6026818100de000c039857f08ca15941f280e102ae043c171871506c5016602687bf08b604a417484c71f723eec7db84832182188c4288857104a33e4088805899f312747de848d08b23b32263c2e90f7e131c0888131009a3fec78744c78f7e0ba47448129091a116c22c8eef07d633e40ad8ebf0906427c2638879109e20848558623093a3f64766d0950a7d131e241804d0f5e1f0c0d681b1057e09f4263802900b215bc67b8ecd01860504738509f85d21efc0948eef19f2056c75f848307d63a24246845b08b21f448558623093a3f6484a81b10f5e21e4410853ea12b15ac3cf4ebf87d63a2422d8fcf1fa2188c75f884e99f33bbc1f587bf05d23a2467c4eb7857e1f0c43c884f0d410ba67b482e90f8b04c484f42e99ba204a422d87c507d60ba40ad8eb72156188c6cf80530efe3afe43c87af0ade06c275bc3eb109e21e43d781b110a620c43c180530ade3672598c45b1fa23adc6cd42e99ba20134246845b215221e43e182bf058209f403a800500522cc410a8dd1054a2144429885710621f743c1805318de085c1748d649663188c85b4129809a1efc0948ebf02222cc47db8ffb89060162598cebf022204a43df8b3103163fec81ac483205d3fee78781171d953afe7b481290f7e123422d8e891662056c0c58eef07d63afc7678ecb0c46120c42788790f5e06c42b581989d7f1efc744845b0fa21a82757c4d50a812cc63df81291d122cc41f58cf89d13091c1288d559ff63f4267cc48d08b61a84026884f10f21f0c8584b3182521efc2468f0f09061a642be84c2825333e40948f05025e3632094c04d0252062c5988e8902423552094c1110272355459881290a5240d46954cf988b633e47dd8d8d04a63ada67cc45b08b2374467c815b03163abc6a08d9f212a188a757cdd108b6116402987830efa20c443b88530f46188c07b8ece99f333e46e8c251049e367a67cc04d091a116c85488790f861f141f582bf04fa01d401490cb18de3adc67c47c5a15a3abc6aa47858fbe1e123dfc7bf092a379a3dfc7c509221efc0c08f7e8f7f1f14860849108b61efc7dc8fbb1e0a062c3118ebf10a2215c412811908b215cc29f4c4f8d061d0c33147b190ae1ec2598c12d022e35023e8c45921291efe77790c108b61efc35047cb90f220823dfc85110ae209459846a18c463e02144c6a110de1efc14446a18fa21f2c18986a105e11f1624a849321821244246845b0f8a38247038e051bf61d24311884f10a221e442b87c3104a2cc46e885810aca11dc24690c3057e0fa4612c6830ee52cc622c90cc8f8b124c8608491091a116c02687c51f723eec7de8c25184642bc311885110ae20945988f050b024342598c4911f7211642b9853f022204640958ebf104e39823e2c04d0926124424687c52172313c67b8cfb165e2cc42c0874921a315941b0852700de01cc018802f052e233c8684c4f8922313c7bf50d3908a21bc4464c4f89261f14026848d0b02432c0378073006200bc6278749052e15941b085270dea43445fc88cea1a31bd40e580ed0ede0cc435a8738989f313c62688cf0392051c00b8e74a19700546ba50c9802a36823e2c49108b23bbc3e290c921551f16777845b21820fac3e28623219612342bc87490aca11dc86847c58ae61f12868c3eb091a213c43c87c3219f0afc861c27d218543362b990bc8f8b43043e250cb8926116c22c8fd90c4643262b98131218f214480e853ea18b15e42b250c38d06198a84fc45b213d43067b490bf84a23e0285ac04b216942f6098853ea177105424385bb085142e602690b4a16f01342468d9f215221e43e182bf04fa01d4014801519f10ba61c782e904ee07ba854c04d091a42a485ac02900dd42ce09680528f8b1254703804d1f7612447ea87c50222049409b8ecf1ce6209e03c852902111f1624a8e07009a123422c853f104e20c43e290b1857e09f403950af8e92)) (q (ReplayFast.packedGroup 6 0x44f62258428a0271284809513b8f4e117a89cc6030cf618da89bc4ab0ac944ae89591358c0e1814899c4e309d21b1a898c51b0a79035e07480d6a25f1a4c2da8636a25b13ac88c512b890a1a4c2d98636a253097c02b510784760102433c68310ce1d2488351278e92157a892c5870a2d448e08f80f6a2430cc405980b70025447e3c38064a23b1e9c3c68064a237000c02150118952404288cc44d084d445e23b8866a22b027437281ed0696413a889c461205d44460758048a21f437c020510d853a258a3ccc79910a9442e34d825f046a0b6a884c487205d441e23b865ca20b1d543b645ab83a216aa881c5870a2944063a98330a1ff0a2442150fd82763fe287dc57b0ac143e62e284f3086943de28d86f8a1eb09f403a50f38a4203e2878c4e70d8d43be208868b05b11f6e3ed8892a1db188c875c45d0a7d313e09d8c4e8b5f16bc2e086c6a1c314a443340fb8a4203ea86dc44f0091409611980409ff301e40844fe987fa43827f2c29320413f8e11f82d89d7f034406f83308b5716ac2e885989d130a4c6e8c4ad1aa9313e03c809c92231c541f0836291130a0c7f9487f801a026a43ec5f90506195243cc6f51fd121de24790da90df182c627486789523a22432c4ad1ba1217e2548ebe90a7012c812484b8dda3f8a2e6c6ed0b99173e37685ce8b971bb42e5435985be0d6227bc6ef09ed20de3778ff88df71ba437d473f8dd61cfa3a0c6eb0e811cf6375873c85db0b7417642f185ba0bc23f3c3c11fc91e7617188528d131a243ce47df89562442344c48f0d111f6e3f387da8f431f9c3d046ab90de1aaa3d4c7df0f511e663ef87988f231f7c3c847f990f21fe240dc83710351fd641b87f4907f217c41f47f390be1fca144c87f051120f643f887c905721fc41e47d790fe1f5a3dec8890f791fc643387f08fef21dc3fb47fd90ee20aa355c8650d551806425860088bf1ff422f47fb8ff6117a3fcc7f908bd1ffe3ff845e8fef1fdc22f50e9827a40bc23281089fe7126c0334895882a22522b1c04b0ac520061e888008217013c0854107809e041a086c04f0219043e027810e80db01340364ff1809a3fca03ac04d00e90d9e17183668eab1bc43aa4109809e0422269c41709a50176025805c80af012c02b4427882a109a040c2e701010c0e17083029fd71bcc7f545d78de6175a2ccc4190b31109620a8424885b1054216442b882a10aa0e9c2e503a501be026806e80b7012c02d44fd8dea13f2038c4ad00e1215e20a8ff0905f215c41750e785ee026a872c69b0ee521661458330906320c442c50e38b5216dc36350e18816437a86cc45721b1437e015802d066143762fc8654a1b710f425b50d981d6435e1208048a1ab1c9c29f50d189f6233a867c5790ee508e611c833080e30134018829500e1433636e8738869f104c1a3834f013543261a4809aa18f0614198479d8f3a125c24c8fdca18b115c02150b191a61892745c24306610486090812d216104866ab81211d151f4e43486f686270c4c3f387d28f4b21e43d250c3824a04c474550bf911a42be43686f6a0c3139427686c69043418441050ad8bea17cc2c885d6a137105423f842692230134294818b12213a167428d51023234f2742c12f02463a1269ac2531ae11dfe43c877e984b15dc25e4429882a10a2413c04f104d2446084800300dd1e7e2c1879e90c700a4020436585c60f7c1b2484f826204e40928d34908b23dc48882ad12150cde22d84590e4e0cda3e8c2e306c91f0e1278d7a8f47105423f8449084d01ce1f582be80b3016424780731ed50e3e2dd81f280e7016403990ae8183051c07081c480e7030402c8497091e1f4402c8497091e3e1402c848f09323e243d18059091e0e3c026848d00e609f422d82bf0f8621e44278f87104b1c9c31147dd90de21123e8c1811f091f1e3ef87c68f470fa406085810e9230921c7c2511f0d0e36341876c866f431c31140c180b2123c0608f6a8513218c35540c180b2125c2478f8500b242b402c90bf018242ba0d6c14100f20282060c1312136062c0ad825108b611643938623109a213c428887710f2215c3d187af0f861f74412854107d60e3c1c684990936123c24682bf058206b413e80871f8203043e88ca681830cdc1e481fb05ba030410b8288a13704c424682510932123c22d84591f12430c24784991f1215e438e909aa187188c427885110f2215c3e188250a7e15ac1f587490aca11dc86750c1800a07c285fc059091e3bc285bc769146942c608b8d42a15f123c24d8de8a15b123c7c3509b8d06426a02cc0591ed142ae29e90a98f9620127ddc84f10f2201202ccfbb00b11e4e43c8792a13f1144262509b8e921daa3cac8670f2920d64368834902f21bc40b509584060a6a1b1c2e306c53fee3a485791f871a0c3b54fc1805240827ddc7271f013ede3a490c49d9b00a402247b38fbe1eca75bc60b0c121b1a6e8c1811d113556026807299f30fac0d84811882a113421447bf8d0626723cec6891fa612747e74689892612447eb40618f3a204202ccf690f7e016412382511aaa374202cc06100b2123422c8cf91d6e120c8198ecd093e1a248558e7110a204dc42b88250a7e15042b584dd097e11147e0468980c23adc67c8483091a15fc261806119f23adc02c8ecd090640cc250849f0d12123422d84591fb2) (ReplayFast.packedGroup 6 0x4ad62bb92b4a597148408c80f6a233121c88c52c9826215bc28d90d4a58f3eec31052c580523f0493ad1dd24e943fe2c685fd21fe212a93dc7ed0f0e10c403284f324f920de03781cb005e00c446746958b0613122bec5b50c6912f6240857d0d2a12f2186d27b00a5033e0548836818f033c18680c6a587121c21352c181ca145a95fc23503ed4af610d9253a0de1bea178c2f10f9221ac92952bb901212d295cc82b10d54ade21f84b4a56b128c25f52b3892619bc25b4ff182b63fc2958c49b086125ae4b5896d083a25c2957c4a700dd4ab636786fa8123024400952ab933212c44c945af8b5e10b2954c24f20923d8a953cf411b0d4a9624a8066a5471a0c2fa52a1900612da800d00121191e9e3d38808a53f1dfc40284b6a47719f491d529d816a004a7c9c47708da1bcc37886669e5f096c12c8f2e9e833d047c982551e713d06127824b1e814a6e1248d6aa533094c12682511ac1475e23b84650cfa18ca442c6d123ad1dde3bb888490b721b442d52978faa21ea94ac4570a294a4e24784b6a52311dc236928f8de61bc432e5177a2ee4a367ff908ca517437c0235023894a408a944c5f909261fda943c67109714a1630787f6a50712ec31084370b3610aa84ec74921394a061cc810ca4ff094c3368622a4fb056c2b0527ba03e14f293cc51b09221fe293bc11504a6014a93ac043008a080c8da52738a5205e42b052718e4e1502891c521224549be2c3926d88120732935c7a9105149a6244902ea4cf10e4903526581c6498e17a809aa4c31e3c0325113a2263f028e7c489239d497e2568fc08c7b1b3437b46358c6a119c31e525d806e41c2066c0cd0aea496e3d08838a4b314a4085470d802622cc10483308e171c2c386847ca4af0f4439e417f852e05fc6aa5255887212d2929c6d10df5494638390988fa30f543e8524f8e021cf2926c6d5067e0e04843524b8dbe40dc24284f087df0f1c1f7524988fe10a2923c3b30fc10d9607f8364a48b0d0437d9243a0e60fba920c5870a2148fe3388876a47b125425b920b00cd48ee3018638a47315b42594ff78e923fda91bd20110ed484e909801b199d48d612f805ca4670f9c3aa523189a645ba917c5f70e3a18e2916c807240d48ae2699170a4531fdc426862293cb27947fc52278302072a0bdc68702f5489623b86368f6f20ac3db5223805e40b2910c6fb20e60fb2878c4ef21e1487e294921d82823fe206cc0ed01b20cc2893c4a9224d117e22f901d0a75486e09d81791ff145be31e86370e1645ba90cc23504c20b6a90bc5b322714856255818100dd484e2258f66a42310440e6520f88220b6a906c57302be125488f84b4a4171e4440652098fee200a88fd11f1005481e2b984b4a40b200c25952038e920d826fdc4951bf548063f888069f7312ac2b04f918a421fe26fdc48f0922124c7828fbd1f2237ec7dc81811d1144de0c091368f831e1c3e051ff893e05ac03451fd8f0e47928fdc003008d47e6294819aa3ef16cc13948278316209a8f0c6e523c147d61b1871708f947ce07290c4a3e31c3c3e851eb849a47aa8f7c44b232147b6275809ea3d717e43ff91bc831f063c03751e9890e463a3ffc5670ffd479e293847ca3cb126c03247fb8fe21fea8f1c4570091445603c81ad222a158a8f0c1ed209d477e2279150a31f112c8c751dda16a0f8c7e041918956064485a51db850601a28bec10d22fa04228ecc23b03e5475e19d86faa3ab0cac14d49e587be04324f1c9cd13c610bc4f251d38956062c85a51d1907a1ca28e7c26700b547360b5856f230d472e3049132a34b121c20a804b031614a40378d5508fa000c14791a5021d16f62d685bd0d8d472680e845ea38f231c80551c5a262470e8c191c18f2220a28dfc15f00c946f62d0900aa37714643fb51b982b63fe28dbc33101c6218a805c5f920153a2e1178e8aa36b03bc06d8330a36712743fb485980de216481051b186960c0a8d7c295052e0cc28d6c18f03220cc242cc3e310b146ae26a91318ade44c28d4c0790219469e23e810d234b1c5c1b151a3884e10a42d49132a34302fc0d741e583ca004a8cfc5bb0855467618b8196a337039c198519982c6148c07b419981ce06628cbc4ad00dd465601780310661431e0c490c6a32712148965191890a463e2758426a31b14840af911d01ed462e07190de903b00140f945d99d6e4042189c6630bb2199a06ac0e701aa0cc2062c0c5062620728c4c15b00c9461e8c181af230b1ec43c65183893e05ac032518189f2134a8bfc6032023013c808517d87be1e728bdc48904da01728bcc48904ce01728a8c48522a145de24f816f00d145d604d86e7013942e60c084ab217145ce2568071114642e27f2c4ad1fc945c6303916f8c0a1b1a8b6c09b013a1b9c827516b8dca0c1a08dc11b211945a6219827d0b8a19828b3c415090a11f28b1c48522c5456e24f915aa2cb00340f851638b7e10a2005c43300163fca8b0c0ed0399457e29586c682f73a24149807102fe05ec451823f08160b628aec3dd0f39456e0b78064a2b312b485a5003a0063fca8abc44d00854556014844f2105454e39886c6a2a316cc214514f8f121dfc029514d8b66452e2258856a293099c81451478b7e10b28a2c7750ee61c243aa514387c21c543aa50658b6241928a0c27d057944fe037802f0661))) (q (q (ReplayFast.packedGroup 6 0x1e9e7be843b19a9148e9ba843727e23b3493a92c50476123423084ab095a016c01491f327e6148c0138f508a473a5c2918eff1f4e3eac72d87a71d69148e7c28ea71f12148c8f54e979ea63d3c74b8ee30f4e38f29f8d3751aed4fb611785d50be54dd621f84390226334a789c52125f64a244014efd84d24b7211cc22904713b3e21c843f19a5044e21c8437022612ac9628d74822710e421f811319a539d626a80bf0a25044e9f88437258a118402d84ad091a49d4766823b005210e48f993f302263e8c7d28efd1f42396475987a78bf24fb2089c4391cea3c447ea8fd91ce63b3c2b8866f0f4e044a73ac4390ce23c4c73a4fd7a7a2200a789c4391e2617e48de884d1efe4f447524f1388723c9273ace751e263f5c768937525a54fce0a28272a7e310e46ba503d8baa40f29f7c2f703dd4fb6291913b022537d696487271be94f9e09593e6a7d701e40a0809ca7d301e40a1809aa7cf137489853b38a524eca2dcc5b90d8d4f960cb80fd00254f8e1ec8412820b0f7c0828196a7c305049aa4821826215bc964882119f14f7e1478d5507b20b5a708c135024638429eec2e105ca07d29edc159276605520c7c02f031d4f6623284770c7121660188858a7af05d40854e2b827204d47154cfb8926123c67d53d581ba218a9e9c493091e3c4a9cdc46127354f4629187f6a79f148428d8ed281f3148c0b180f8a79b0b9c171810ca79710e425b53c988724a4a34bc4a70d2d4f1e255818b00dd4f1626a830ca787000c03753c1846e01028dcc14323714efe03c814305f202828afc52d22bd4ef601482e8a5a715c496953bb88ca11dc31d53b9900a4b529dbc4ab030235529dac4ab00e94ece03c810e88df1184237863aa7630f543ce53af8dca413a89fc8a3227d4eb637a80b906614eae37985ec8d2f114434b53a9a05a0b4a9d3c0d310c526e620382da93674d8440149a39366268c32889b8a74b0be40fb51a38896468a8c6c11923194cde15c9336a4cf123c9335115a22a4e72433c4a910cd469625591a490fb19b443e535389064d4a974c58125d14e8e36686faa5530da49544f2f84a63cba824c253209148663499218a25f0984897538189124e02997c33b265d4e861e39322a73f126c219531d879a4c7225ec4a3097949461e6925082ff12b40bf51818a4a4602870c17921c103ee08f80faa0db0e94836532d874e4cb29cec4870859491e37092468b5718242d5539b88de18e23d3c7a709714e662da939788ae17d29cac59b0be94e4e1eb82a0a72319b4329538f84760122327c64f0aa5498e324855281cf039c931538d81ba313a9c5c2df01f5204e409865ca713121c4295249889249229c3c48710214e16247843d086546f612691bc82ef04fc1ad8177020d4e0e0bc8529027e04229c0c26f00b54dfe0a6902e8d2f120434b84c0a6fb46d4023537b84a64de697d81bb2619420e0149082a01b113c8065275805240bc889846124e94dde9ae93758f4e044a9b9c27320514b3e22892cea6e319942a9536f811e004a9b6c4910ada12d29aec49126b9466628d853e8f8b105c3e24113822646629b5c26d0c754da622590baa6cf050441352c7a58e21da9b2c7cb118e14f422e8620a6c7124c33584b6a6c3146c24b87f6a43714a490d52bb8a7a124480e92baa6bf16cc2125147890a451a88fc495223e481a9aec571096915460b5849f0ade146c2a8535b892a481a9acc585098946ce28d91b2a30f05ac8c3457f894615fa8aec39f22b919961e6870706aa1f6c39e465f8cca11bc32f5357891201729aac079020d4d4e2c484c2a6a313ec2b0534f8da61c1430b8728a6871b4c9a14e85809e012c427c84f1d094d362a480cea6971b9c04b91b0a62b024c98a534983fe191c42553478d9a4d161a186faa687187438283790e514d061a292aca67f0d0c842533d8e0e0d5298cc341210942be1e6931888e342bc440419f88f611c4026819f05394cee05380c8a6731b5c3828729252e0d5299bc33d266b1b4491053338d961bea998c6d705dd4cbe36882eca65b0d1c995c6e1209d053e049814ea65309647935327846607c2992d08f249d4c8e380873ea6430f74331531f907a21aa32ac4a10ca949163659244a63b1c1c39f531b86921b940f58304a6331c1c2a5873ea2d3126c8b4506d8dce026483653178f72086a3dad08f0f694c56027804b02ad4c4e46088bf00254c460ba813d21d240bc001846100dd4ba63a681830ac91546974855090671e44419530f86a20cc2986c12f00a54c2e15e833d057d3ece7d9824f1b2d4c261248072a60f0bac4d75305808617a4020530386b60a6a980c141205d4bfe80982830f831f0415e52fd890640ca97dc57309714be6134805aa5ef09a402e50078256401a97ac031053515fe2bf84bea5e70d2c17f46558caa019a978d0a90a7d4bbe23a8012a413482425952ed82ca0192975c0e5009119563c788310ca94ba6419879100c94b9e17589b6a5cb201425c52e38296098c02b417380fa05cc08452e186920bfa96fc14b00ad4b7617c81eea5b7050c41352d9844e073c0f7501fa03e014a96bc4ab00dd4b562b692d3892212e2912c465244917362c685cca14312b414990a0a5a3124c33584b8a4f7126c93d52cf8d22120426051398b6a12241369138a2d31e1c3f6916900cd4b36244826f00b9) (ReplayFast.packedGroup 6 0x427aa21c46b08c6130aa20c4ed0a2d50fe34c8694a87b1a642fa543b8b06145a9f4c2f927d150e61fd94378e9a1dca8a0c215228146662b79198a86b060443340e9805203a48b9543388ae4012a18c0e5220d50be2c38772a85b137428d9270872f0e5c3ce542b88320744009542989fa144aa13c2e1013d50962bc84fb2529480e2bc9202a50b4a1429f5423910e1cf2a10c4cd09f9507e34190cea83b092c7a5541b868e0cc2a0cc01b19b1505e00e8e44a82308ec2fa40ab804202aa174c24b1e5502ae05582e900365042a0ac0e12827051c04d54118d76335296fc4ed05fa027a174c0ab28220ba2935d2df24d6448aa08c43f087210dca0848d391a6189aa08d08319a50ba600d82e8a813051c0e653c180de000c04d834703854b7e29084dd023e14f2094c5870251184e06b8e8b00810ba605582e90c26333435d80aa8c27184c35d8cd2992309a496f4613a7821aec3098671091e4c446488cd71682200c66d8f3b193d32460c0857b242a4edc018829b07ca0f5c1b081cb039213cc070814b08621fbc46380251921184e9e086bb091e01c40bf84ad0ce24c44a08856d168220144018025164a2c8c64f8c8d227e03649e881472812184aa08c07102fe12b466b8b25164606042bd818f01b204a2a06c6f50de20d82a04c4d5004e028c17b8cbca80309443938626a783336435dc45721050ba605582e90d7548e674580d700910ba621f8439083610dc81f802905d2009469546bb9ade006c35d4b41892248e2564c2f304ed1aee35d8c6681d303a49e046bb805247cca04940116821aec5644b41804e2d2a35dc41b0d5a1ae435d8b41169a13c42e184dd0b42115c57a4ac9a80202aca0490b9282209ec94c8457281a161c2b68ac8a823500405580eb281219c485c84570092090c11791731146503424884090396070c2b5813f0966200c0128d1d1e7634caa07d3ad0a2950360138d68a81300a401291f31a61500605580fd805203ac88340ab81fa02ac7d3c01b19a921fe0a682f910fe3bf240ac5f909321fda26dc5f909321fe226bc4db09ae20525f9c2f9029a028c05080bf001a00e410a8efc822709443938fa680f7139403d40ab81fa044c0558bf2a7f315b425993e5a4f22012055c01b015633321b3c71706cd43b60138edc99f70944775407b80f646022ccc1d10b3102ae00d80aa99d313e48934117822e06ca055cb25195e02ac413c027197902ae66c86710156209c67d84b6904f33ec4028025104e43b433888c719221fe428c92790a424fe41288ce927ca32829fcc6230e4e333a648cc911936466e12887270bf2188a413c805191a43b40a68826a1db17e466d40ab99b219c444e8cd90156123c66940ab900a231c3e58671004a32342b980ab199e3fc61288727052f04c487640ab8ae62c8c3d2814d05f2209c30984d5014602847f880ab052e0a548cd461388ba1fac3e584210c2614ea7f8c2f9277e028464f80031fe24b2a413c7f924f2148466b8827193d4f960c5921ca35305048d4537787d62642962c0271ab92fce07e89398036319a41dcfe71096210441d40fd9272300c49c8113258a2fbc6058bf30d720cb4194832f01fa00a4026829b03a6444c7e0806d08d612ac9f240fd853600a402691131f8201b4230846b0956016c0cb80fd03be27625f9cbcd17e6009c5ef4bf3a4be09f45f9848f17f52fce33884b7101622bc0398bf304d2015c012814d17294dd639c876ca58b2d4449cc93924ea4a260138f26a3ab00a48f950e781c6439a4e8c4ad281524e608993f91272274279dc52125110c9e19391d4927324e479d80e51e2149d622b8fd784763b3279dc02921893c460128e2697c30e0483349cf85c20b940f949398052013422b8ecd008608ec06d89cf12723a2c96292750322123423084ad00b64fcc5f0866b004e3cea5f0c0271e6e3cec74893750bf23f5a49cc41b0d6a1b0c4598be10b86168449c49cf9d9a00a40268671280222dc24684611166016c7458247139d2f6e134940493a34fe408989d11e22123c7808bdb0052115c7668043258a08bc8da8461095a016c78e82470cde273a4e8c9d1005247cc0128e5c93b3115c76649d182264fe4a048029009a115c8f98ecd0086500445b822f0476123423084ad116646d4817805b048e4fcc4e7866f1fc23b6c9bb8e7e939f085425b89d3101617942ef88af139e27544e882bd0c7a163413e81ff10d201b442083e70b9619444ec540b88ae4b12a04c4ab08ae5002a03c66f1191433e3a490cea80b053402b540383ba419aa00c029009a4b1445b88b280ef034c03b809ca7ff17142f84237846e089c19853fd88ae41329fcc02727f235729fdc14302194fe611d802908ae41349fbc0251a454fd6056833080e70944039537d88ae4df29f8c0d300ee02f2082c0b302091e9e0b187a6a7df1cec86e53c389aa10829bac4910ae212ca767c3dd053515762ae876e966708dc9f747a7822e33e2291c3e507ae1dba089c113180610e45fd41138226148c59987a6904b09444124e978956062c9e1810e8a47044c5ff85228227044c7674b2f8a423a5a089cb2f02252cce599843b18852cbe21b843f08722cbc36186b5083601340148c491d9a22cc11d8be50b86168446147a7a6ea148c3d352298ad2140c2b24fa78bf219b49144eff84d2015a74bc1190a79)) (q (ReplayFast.packedGroup 6 0x366c4ec84c69dcb01e41ae93fa9dbf04c4a674e818966276476f8e8119253b7e25990ca901f1de440784e09d0300746374df5804235d25a0d02d228912ce4ec8499195e514c6fa91e928a6473c24c8ef5096610f4a298df5280a1264a158b411d021c9ca2782571db93a0678180271dbd2d06335884d0ace3cec4058b411dca4d9c74080271d0d3b9677280271e1550ae25994531bea501424c863f2252214c12f814108c250ac2cd946100363c0aa30c66b0bf21c9c30f94611d0550ae11a804d22ca4304a1594f2a8a7276424c9453195d515ea278567101621daa29c499234b00546a64ca19a9a008477644b39de212666fa89d929aa515ca0294cd205253241238cd5234a13ac96184370ae619ac24c945309663284a69cf3b10055336a2b8df529aa534c8e789d919b212644ec95030cd650144ec85730966201440187cb1e76333c9648cd726ce327aa2bd4d51bea53fca8794cd28ae54142d994dca8af2764a2b930d0f06159ca26859b2a09543e4ec8c7113b254142dd801f19891e163c28052a8af096465e85bb046a515aa7fd4d513b2334401094cca9fb166c9e146058b6a18140f881cf2949534ea6994d5a9aa37d48f494d51bea006ca7e94ff00323c8aa7fd1cf225205047bc84990cd63c4c75154d5802a53fc6fa91ef1bea5364a7f94d51bea53fc96380191ab9535621e8499240e201446395092a0a166ca6a80191ad553562fc866b29aa187aa84c5bb2a0b13aca80c44b085553fe00d80151ae54b7612e823505f24b72a7ec01b1ee9537e21b9190a5bb028400692dca58f08d42dd9454a25708d4a444df593b237d46578df529fe006476e4df5a9be37d4a7e912b13b24b1c4ec9508a257005c5ca8e511c922e4c133912aa9fb006c6fa94df234b27648e78cd89beb537ca7f94fd13b254346fa843d086e469413192c7a05233428d2c9d919a2442481492c310ae04440a9824709aa166c8d2944d10a240748988cd69beb2764a6f94fd29fe37d4646950d0cd617e47249029048e4b1c902c59b229537d64ec950d002e54143358017093227646fa8263028a40a4a808573240937d633580170bf227640a98cd1205246941238ccf1bea335aa29c66b0ae61c9ca2984b2aa1b00940138e34aa1710e421e8cd0aa13099c66c5507881a1dd2a82d10919a153fe4ec94ff191a53fca6f938900363922a81c43919a153fea6f801729fd540679d8ca2a9ff4e244ec802519a153f672689d9002e3352a7dc4d5258553e626a94f588964b0aa79d0211fd651eaa6fd4f327ee537a7dcc52903163ee2a79c02129bd460603f9180a9bf53d4a6f94f913b253cc63654f9a9ea53de00b8d22a9eb00544ec9478a9e708d4a78c69b29d953be00e8e26a9db16ec22585f4a9d700546b354e793b232baa6fd4df13b2539c63294e9803a322aa73c01529cb005c690512ba2564d7aa71c86d0c79537e00c94dea9c31c742a154df93b2007c63354dd93b23362132c4850b661a4c9af84e304c94d7e242844b26bd48b607a922ca9b7009c7ba54d9802a35daa6bc07927f553563938d70a9a7276466a469d88a21a74260513ba276448a9cac69b272953461a1821aa99f1c9c2a154cd93b2319aa65c84d289953260a09108a98f05147da54c5882a22ca844c44d2111530e22691b50085530648681db123152fe00f801d1c7152f67dd944ca80b098ca024ba5974e2e94198418f8956063a4ecc24113b152ee5a88b4f066152e612091e2a96f4bcc02453a786a60c1c35786e12209386609c8e18a36f4e9c8db54b5a75e4cac31a54b3821e042409f8362873f0e7c08654b1a5562672a34c6f30d5a1ae4a34505f8d6e417a856d483215952be0878156978f04bc5e354ada3f204328d8d1b103dd08961188225066152ae0af92caa4ab123c92a54a98e1a0834198516f863245baa53c123200145be18b82a284cb099431a873722dd12f622884bca94b175c2f654a3a51e524a918c0790276026a912d2252461528607293e8a93f0be496e800d01ca026aa4ec5b5218250c2a4dc72b0d8d52660b591e4a31701148c58048a92f522481682da8bdf115c2f75495831a217a423d39f256247947f981ff1096211c9a6549386620a3416c949187b6198aa3fc24125d7115c975428d851a51faa13c2e7284d523e33482d8a90f0974a43548d82863fe2a45c407283d522617082e503dd521e20392bca90b1a7c34a54838de617caa40d2dd000a50c2a3fc291066150f6228943ca87f08fc16a457788a250fa262c4510aee1312a0dc2e1283551f62bc912685a71a6c169547b8d3617b2a3cc01d191940f6018903ca8ef1a6c2fa42d3880e0b4aa3ac4fb224d51ce34d82d4a8af096ca2b53758d5a1adc3789374a8e30ed43ba452f8a5e11f2a37c01519794af611a869b05b5102e9db828f0af60604a069215006212ac205522786864af2205c0d9227e102c913546d893e1fdaa35d0d919b551a62e185f0a8cf0bac4c65465800a010a8d8c6e52361518e86c8cbca8c33cec426545f8de2197aa2ec00d0141516e22e853aa8b3037486b5457999e515612e93a4a8a72014463944ea88f1014a2354518de21dcaa27c5f90cd6188aa26c5f90cd61882a25c59b0c49457e8af810ea89314b4363544784ba0b6aa22c5910dba17d22c8c5f50be616442e1509f8b4218922c4c69b0b12) (q (ReplayFast.packedGroup 6 0xa644d7878b0f0e1fc4401939f27964d7495985c50cd230147fb8c0e935f0b8c17389ae96d326245fa8039054a12bc0558b7b179600e45fc849505c60b9c60486712796200c3c389afa30601944d78b68934f0fac45a499193122e921dec2e305c21cd41de42a9934e0aa44c882b113390aa615582a91389269e4c589a7056e26a25ccc0ab17e9262617282e11732262413485bb03e926264c48ba8973b05145f34989931200a45da8be717392ed64c48029173205145ce4ba997ba00645914b9d975a2dec24a918d17952e665f8914d00722f2c152831f062a104c35f86b507d61ce45bac2e305c226ac4dd837513912da6032815f17592cee59d821717d52ca622e854082d3166c408403997da00e45e58b7502d126fe24792fa9313012ca62416982d22dea0d6c4eb258505a624a918d02d206b44c48015163227a459c4989835a05a424a89bf0efa1e1c4c48064937f26fc029811117cd26260b481ad02b605ac4c489e9137e2efc3bf880517821afc35a857325a22f14a0f8ffb15c7101c39c49e9892a0b8c1738be70222014c3be87810efe1e1c80e880500ca056c4f4810e835b05a400a8c09048e096459181ad17b927a628c8573250a4bea4dfc01f175206b412e824721662eca4c4c2e305ce2f048a28c5682d305a424a89890f0e0b8c1738065230626be0ad810f0a5230124c4d057175905a65b490570f5a200c40f816913122f9c58c89af26b526269ad8989163226be21e8bb893134d6c21b857302220c7c19182e305ce05040a289892586135429e85430a32043c0ad819b035e06c44d7857915c526be59480c3173126262b98495131226bc5cd92b7162d26be2b989af184e401c59549af8ae6006c26e8edf1651262661b801b167105a64018b6920ae1afc35a8bb517ce04440a081450e7205a44d789891892499c61b49af973a499c5cd49898ae6207c3d682e1004a309c61081af0e4e3b7c04389b682d3113496184d50482012405f8509103e200c3d6849505c60b842b992fb035e150c4c481b3135e26fc4f4816906de4cda5dacbb924ce2ed48fcc48720524424896912b84c6054a5b4d057168a48b45f3811116d215cc8fc878d0f0e1ec40d883e9100615cc9688b6f2256146ca0f8b64a25715cc36283230f5a200c40f81af26b64b4429e853f017e10dc5b784d50e3a3feca145057892a46325c7c25f22552dd65e5803917da0c8418f83150646415c5ba94bb16f604540af92f127f6091c029877d0f0e2e3a9fdc1ad003e2f72978c01516452dd682b8bed179600e45ba522d82b60b8c1738b3d168a05ac087852916c92dd65ba9190a3f347945ae5191863e0c54191832129752dd600e8b7497cf0c7c19182e305ce041c8fc93cc971f47945fc4b75971e2dd45c98be72322537c4ac519197ce10dc916919116b148b6a6f8c27245a30ac8fed1fd0ef948b621b930d048e007c0d6919117c52f9e21c8bf896eb2dd4a6f92f116fd2e3e9168b7b27f612549ad812f100a200c3bf878700a6007c123918300ca056c613942b17ce2e3aa15c2e505c216fc0fa4be785c62ea49d98be6a7f712541718b45167e4d6c4018787230601945b2815b276548b691692f180422cf2916c2e30042447c5a28b3f02b605ac9d98b64a0af473c5f64c2785c60b9c0ad815f02d62ed48a28c3092b71c9c973438f85ca0b841c741ad8466522201ccbcb17da06b44ad803928c210f4a294039a8c2309ca29801505ca0b8417384eb013e02fc82b8039003208541c78b4aa0af123c9164c27984e0054a6a4c2793b22c4c00e8b1697472e8c595843d18552e8e21f905692b706b45f689d90d022566595801516b11a06190831f062a0c8c01094ba835b1a045f686bf0d6a0b8c17082e7239e25644ad92f11d2e315c5d19405028206b42b98c270e72026c284872713d54bc65c991cf280a2fc46048bf517f22eb42b981190a421c9c978926692b72564340895b17da40a413184871847463c61151ed85c20b9c8f64c2382a644224adc2e31d2e53245d1495997da276418a8323010603c49fd93892052098c1708b23018625644ad82eb17b9256e6119213087a256a9fdc9d9174b2c8c00d8bf48d032fb434084af063e0c8c2a281971d122fe424c8c0e8d032fb44ec93fb26da20143e58681285653345d294d5802e2cfa5d2c7cb13b250aca6691cf0f96533c5d28bf4a99f00945c94ba586420c7c18a83232212051400b8ba525922e62a66c9d9162e2c4c012812b165653e4898468197da27645918bed27f64db440187ed100a1f2c190831f062a0c8c00a801b0d024b24a5d94c9280a3082340c681028253249348c368d0312bc5ae8b6909324e145b785c5052612b430186810cc14fee9fd9461087a10fc1708c2b09d606b4a29c01516b94fee4ec8315064603c49fd945328c32764591545385c210f421f8b9d1856030c9c4902912b22f9413182eb18454fee4ec93fb13b250ae00e8015162d509e21b86c5064650a29fdcb13087a2d7274bc5291d2d4f9601494c4a28b14a40874f0b81ca509a4b4c2e305c2259c4b2836b12d12b8e17182e106de0e045714e81964e19bc59d4ca5813a0d2c05044c789663a042638f0b1aea19ac24985f913b2005483c92fb19ce200c96d8f3b1949432e7fe944c9e17131c2598d750cd617e44ec801519ee4f9496944c78966) (ReplayFast.packedGroup 6 0x13545944ffd8506400a7fbc43b22d13fc622390229f6f12848ed4f4188aa1a649ac4f2f84a65072174c25305d13c2e06e814903853b961298f5c9d9f000c0224e819e5e3d02730c005008934f659d829a98af0f5c1f181ca989b0f8c9d647c18f82019a624c48912ad30c62228c30988f04ac8e64c3782de448c7ff91e4986313ac84d4c2b825e4712613c52d1dc920a60b5856d0a3614f440f8829203a1e1c3d9880900d206c415892d4980b166c9ce4bf9826e50b25f5c29321dd2f9629484d097a74f6c92c4bc78cde1e1c40192fa978b1e94a554bc1a26a459a5dfc1450fbd2ee69e3818b1d2e00c47678d54976b17e43368824975b221c4424ba9831615925d2c5730ce24bec40287cb118e3fc2137c26f0e6a48ea5c3cffd26192e06337849309712dee0a292f696f300a49da4b7782be47925bac0530f061e042b3901d21d6189212ac2551eb12dbe17c81f4815f02b4057806e96bb349c08f8d3c967740841f1806e9673207402344d189523eda05ac4d1016a020259bc6031ef52cae91b9384871f00845fa8235071d2c6e2258516914f229c01c4b198f4a03da340c487206519f633e868117e92c4e17082e720fd18c629482e305ce18c24f4c4a91cc1272617082e72825271e01c89c185c20b9ca0a49bf891240ca4d7c14b259926ae95989a9a416404a4d3c4d5131303ac22b91248d0330243408039091240cca67498593b202aa1dbc2e305c2098c1db498185c60b9c09e810692d3121c4abc13d205d229e06e91ec834306844b4489d8896458a33ecc09080b12142d9913c876f10141db463182f2043a246c485242d068639a82708073068433e848d00720a9425780ab186e18a459c80150c6119f601c82a5034212bc24680ab114e00e43188253054a0684257848d01560b84173867d100a1dfc029801d002a044458b8b2b09d6028233ec0390ce219f4949889d17a519f621b80390cfa18c41298671091a0b8c4ab898117a62f949698c471d2e16ec5dc842b022a15cc29093c4930300e4338848f247e12e42b98b1a92af00e415281a1095e12340558ba3252630aa453c62917e919f600f86308c5301349f2448d93120c8418f8315064652ec0d08039091a2de45c382530c5220143bf805324ee04445f38b768c5300e40d0848d170e19c45bc89bf1701123624a8bcb091a1df43c389ae891b00e45e581a11812094c93b89e917590ef6401878725490dce607828316f506861de837303422f2c3bf880525f6124c2478c4c86e718341b983690c52068439a867d05c60b844e089b5135227dc1e4933885531d543b541a186e61cd401c866f0cd218c43148bcb054a0c8418a81a1025e008461e899123be16cc59d82450c6a26044af82b1075226120d0c6690c52180c0d0848d0922123c3318749188d068630183bd0efe20143c087b106e61cd433486291796183435a831f0d8a0c8c5898573240e2c640d0804d095a3744331815b0e9206bc0cb80bf0202050c8b384f1284d068601c82a50c1a2f2c1b986290e6a2c6421b8669134e0c8418f831506462cdc154826b13560ac415c88a9114e260412289c712ae06847fd819b12f9271e17282e7137700ec00949ab86e618a44d384370c1a2f2c39a8b19166e0da417182e1036626ec4d589c906721b5c3828729110221b437d89c6966f180c39a866907524aac9cd87610cc52c661b482e305c225e44b389650dae1c143948977110221b44424b138c6204bc5e543bd8c620dcc4d383bc8c6326248c843bd80a6007c0888bc704d60ef2314c3730e6a0c8401c82a5063e0a6c33d8bcb0ae60c8401c82a5063e0a6c30189690c62269c4c4862916b24c34615877f091e4b92314cbcb064200e4152831f0536180c14c898900422d743149267004a201459f87eb162527167f685f28c6300e4334832106e60a9418f829b0c060a644d38bcb1312271431888050efe1fac986873512d218a45ac8025167e2c4e58c84d51e16006c5894b198842006c2cd8b130c6600a446549c580720a941b98491091e1cd4190831f05363fec6234631979615cc25a80390cd20c841b982a5063e0a6c4d389890e6a18a49868783115e18c2314c60312d218a45ae4631979615cc25a83730e6a19a41908039054a0c7c14d8603179626244b4863116b2499c5ae4969890a16cc31946319796269c9868781203a1ec40978039054a0c841b9831f053610dc39a85730cd209f4362832317f210e47fd863109fa0fa415d81b3042a02fc95185130b6613548988c308c631b0c3b68fed0bd616cc5fa462988722d621b9cbf900722f2c5f883eb13120a945d28271063e0c5420982e505c20dcc5d48b7486e700e45e58bf107d626241528ba504e20c7c18a841305c60b8445a8b75135626ec314862d0c62271459b837312d22c640798154963300e4337871d091e2f2c4c48b19168a2dbc8088b65233242a49034b19934e014c3bf880516312cde21b916317452c6601c8bcb054a4d7400a8b191d02404459b4ba98c5e47625d2c0391796269c152831f062a104c9bb8bf096d30bac5c949a7931200e44d39191049e2fc24d3c98906420c7c18a8323297600e41258bdd132200845fa499184d650aa4c4c9911312012c01c82a5063e0c545b48bf517962fe45d28b7b005222cc9c08413134e2fc25d2c439091e0a94190831f00be))))) (q (q (q (ReplayFast.packedGroup 6 0x504c82782e1205a50540f69476a82b073c16a81f1041a226c86d54138696413c170902d07fe0c0c04787e1020a5022a07c28b0be55026894884f021a21849fdc46d10b148ae31c93d924554fc61ec906ea61f0d845048f6ca4a71bc41ed941a84330d0c9298218a46f0f5c379820f283541be430819287fb0f641fe9355109d417e0de809301e140ee35680e10605373644a80f094ef024c0ac4a7184b63d9a099c133026e049468e413382663862482c3030d660202430d4ad020d1e765458a5106f228c2145c20b051504161a583d5020a48dc827428b84224dba082c3d510c20d2c53b84131b9a29c43ce891106c6417c1458007020a15e4482493b8a7214dc4ed49058d361daa481d4d10d96240a47dc65110750a2e145886106960f541b1905f14ee104c6e686af060607e435b89110f3a40ec9b7869b0696104c1708225054a07549a588fb127e24144a789078d9e489a481d06f0ded23ee47d893b11dd23ee36586f710d221c484787bb29a223ec4818801120d24ee29c893aa55f14342fa526386864f12145c34b07aa0d8c82f8a77082624443ce8dcd14e20b24145819b0af21daa6e6d2370fc12f4612d872716e92d5e5e88b4902622d5a5e8c12f02722f4253bc1b9037a29c693183d514e23fe481c4a7188da11cc6e64a1587aa0d8a504ca09142a29c42a78a82942b152c2a48a769413282c5048547142949f601892ae8fa31c3c3e8526386960f5418192378d5e0d8a8f6d1e312de14cc4b651e392f2278429a89eaa24f449c7cf866b1f31449e338866d1f8d44460548fb386861f326c5cfb304a2094c6c5410587aa40ec0dc819b020a00c4009503b839e40ea86dc1e5275d08061028200a19310dca7d4f9581d6436a7c7c0eb23c53c1e02590989e0b3ceca654f03a3be09ca77cc0492236432491b4eaf88ae3aba54fc487153d3abe74590ee905b05ac28d84950ae61e24402882d00d2498c97d4e639d164a2a72ac12b2389183e9b0860f233137ee13985629b9b11948d34ceb8f0e1fdc032851924f9337624d92b1247613cc23b91268017126c0054cb382d63eda057c4ad005201c40218045167602bc98740598ae6048c02c8053002a39541298f9508ae337202cc05908ae112c659802119c932ce3bf880500b210dc9b1844b0ada3db42b98cb300423c0c7da8ce78822507a659c77f100a01642258f69247e006c7c74059802a1df43c3860d0ada3db42b9852100b23abc34d8cb321b227646fd8f051b9a20547f987f71e0e09f42fb89e899671df42908cb30822507c675881519cd016666782530ce21dfc4028781203a1e0c2b3877d0c1a15cc2b584af0246148402c8e63096e150431384d50b36107428b842b01d63c0a757c77f100a1e0480e877d0ae6048c2908cdd1df203ac6fd91251cc63aba72ac5730ad6048c0298021002a00741298f951f1e33749608e549f2b3bac86c91ec9cc715b47b6856b1ede3e5479d84b7002a008421b871d1ff633ac7da92c1003a398a7cacf6f0cd619c438e857322223e548758f06a22315b488850d18d06507c88193ed21a14f968f292b10a9212d29edc1e712354f1e1b487288403080400953c58c920f4437d88870e814ed611d92eaa7371a3c9cb52c189d64b029aec07b0b4f1a3c2d3535b84060a8280cc04d095a4062223c44708fe403a8e8d1330ba217aa888cffb1ed9432e86580529fd303ac888823d04563fa40c1940e9fd303aca0681cb1fd2010a818c74d07c61592554c6d1110a474443545a78b4e45c439885b10c69169e31b86390b62169ca4d4a9fa0624b0a2c9c59303a51b0635786bd0b85165e5538a9f0c922aa2297c01103a61b0435e85970a5d4d663f98442a67b18fc7f5488f90ba223a99cc14d2599469e81c836300f214b48d35333864a0c5c12251f58a5248748d4818d16f647d2978d1e5241649527ffc7d5256d046e08d8fff22b54ad623f84452569426682884870952426294bd4bd25a1479e241857ea1df0124022802d2369426620a91e72345414623390ee8a5714b429590e2a08b0a548634c4d8e0a1ca494b9098924b076c5f0491b86924caa484c20318992406170834906610fc61e5904486130fd418483f091f31b44828888491eb23d448488f905562402484c2b5054e249247ac91b11ea0abc48452a9a6ba482c8c151dba306482c96951618b0e458281ed2a923b5095612582548933067424c4229845240f2972c451287544560a0911490fb128443e43b782960eda4f2c07913c94ade1e6933c84df122413752ab804252fa7ebc4551fad4a9601593f0a1ff0d0c9994bd580722f52628c67d18a1167e2cf90fea34f013c8d35177823e45da949c5bb047610ac0fb934b008d2f1e2478bc711114a162dd8894a50703842758c4ea4ff0384a0448478f0e1fb4423527780f20504294815b021148ee3a484a90017198c32e827d0b8a002a2b0c4650ac148de024911b22da079c04d522d895a01c40bf913ea2c3103c8b052238942463284ec4a92139485e18687830efe13542b38805250547b600a8ccea3b741247b751d981d6459e22b938ea28b113c85d513da05626125e2cbc5100944d622585f2a1df182c8d150eb8e3a104434d877aa167051c894509b9fca00bc149868727be50fa811cfe500e2488a803c455201d400e2fc927e965310a42cd84270c4a) (ReplayFast.packedGroup 6 0x4d5418186e5007e40bc13b898a8abf0b3408282c907b2042c236834b26aa0c0c37286b120f6494c331876b0a1a22e2296c2c907b20b3492981050696044429687690abe4d54085830308da11dc35886e50a1a198c45cc5d70bd5157e29681c10222157c23389bc8abf0d2c29681c10ed21d9c427855f1172478447088e5891218ca2afc52d0382213c2af88b98222015a2afc06b0abe0d2c8f0852d0ed2079c957455f8c1a09ca296c11105920f64082852d0abe4d5445c884e91c33dbc09881251d1923769ce91e10ac5236e0e886c691734d2c45c83fc91b31a3c3b548b98eca0b241ec855f059a04441a5932b009640bc02b846108c647849ed81e31aaa17d49b7803d0065157e83d934b07f914b620082c887fb044449d91e286ef3dac09b81251c3d0b3e23084650ac90b261a5806b05910b36035834b07ae0b26209903b2835083614c9197053501ae1a5852d00d611a423182fd041a436c164806b0a5a0bf423184690696083486d82cd059e4bcc145820128f50b3e166806b0a5a0bf4106846308d2073c00942cd80d622e42828983020a3a1429682fd0abe0794106846308d20ff4152934b24a64c3c46c82cd059e236c0ea837691b70d2c979904f26de1ac40e948d99306494c46c8235265a1daa46cd25300d6119c23086630a5a0bf423184690696083486d80130b2a17b22afc06b041a1184810806b08c611a41a5852d05fa083486d82c985920b1c91b85ec841b22e4282898300d611942308e850a5a0ff4106803124a6157c4488d551412301c377489183721a961ec8196841b01ac23384610d4a0f5c164820d0dde4a3c15146a59d0a22440ea86a507fa0a949a5942c91231a941a582e1275e413c356902d042251ea377c3d7041a506a352c8b900d63a141a582cf0596015c11a94b50896114424542fd8696023c48241e583724fc2035c69b00d507861bc8a2e80d701ac99688b90a1a1dac282834b209e1ab4170902d07fe1abc9d789a51d0a40bc1fe82a5269608fca3d85d50eaa416c145847511d223bc37788db0c66076413c88dc80d7075474283fd054a4d2c352806b046a1bba035c1e5134a0384082808f1d0a4fc4026806b06960b849b790db03c2073c816869b2755079603589a501ca22e4282850d0d4a0bf40ea808f1d0a40bc1fe82a526960d2c17082350dde484c0f288d926de436c0f181cf1122494c50483611af2096c6038f8b0d2648920f2c2c9246e17b444c81e480d708d40ea8e8507fa0a949a5806b16ae4302035c9a501c222e4282850d011e3a141fe81050696478447082c9041a525c92988e500d64fc2472d40d1412301a470d34b07fa3a140ea82a528591bbe46d88e70dde1b3c91b922703fa23aa448ca17145a241c51446ef91c2236c48388e68d4b2694742902f07fa22e4082934b069614342828a7f14e629ac52a88e524a62a6c2a386ef0d4a1b6436a8a89153247840f58a3714462244a0d87650de64c745498a8f111a19140fe87dd0b9522465448a7f14e62a6c2a383d9261e0d846bc85bb0b6a008453146ef9d0a0ff445c850d14fe141453988e524a62a6c2a3810514aa4d2c53586ef07b228449a6881b11224c72377c3fd020a3a1445c8a5511ca494c54d87070a1a29fc2828a730a8e0b7c9a58a6b09961bbc47788ed01c2023c1a5941b0de64c74547888b111a0a2440b858d269a14cc5448a111532478486d81eb27e201ac3b282d491cb0ff40828e851172295447788ed269629ac2828a730a1a29fc070808f039e4dbc01893f114224d342a4881b11224c7454d875b11bf14cc54c48d991ca23b446c890711bd3a1629681bd1c33024c0a94b5d8696417a296c04f117204141a582e1134a023c0499355021a06e41ec93f108e6119423b852d0a1a2d74816823f00620a2c86d947a96bb1a6c35686f1209e1dac8978738934b22e41a5841113492d5e162942c87fb1a6c1fe498ba6aa041c8b292f2917f073c0f843fd87fa0d2c4c586e5275e16d445f86b70de2260c39c876a917f0d2c1fe898b0dca0c0c45f93ae938704c40928e82917f023c45f8111020a0d2c17082d507ae506c070940887fb22fc088810506960b8411a92f3209e1ab402b83fd047d262e2f688bf246e0b522cac5950bad22fe20888be8267038409981351c3104ce0998b5c917f044445c810526960d2c4c58465117e043404792f301e244a40f6826108a6225424548bf9316119c2318461059a0b2c45f811106960b84427912925e64ebc82793ab0d6217b414594930bad262e088898b137b40bc427498b91720d2c4c589a588ae03c24c5c111020a0d2c170808f205e0ff45ab93fb2835260e28688b8917f013c0258411109d22e6a09934b262a226445c89830a6a22fa4c1d413262a22640e08e8486ef50b44c1898b134a241c4ca8377137926964cf83771385262e4d283771315260e4bf8377130550ee0fd9226a85b257c4b6896312ee241e0fd8906a8571bcc2f854298bae17c2a09c69b28254fee9aa810d03724fec9f854278c3a25e2a0eca2d149a0de4536412182423daaa09d4130dca1ab417085f507fe08faa09c34b06060384a0947cd8de21daa2a7c0a90a9e1f32a0ad41d06f2295451e94151431507650b8a29146e50560fd890294c7096c7bc4a5d94ba298c2998a5ea8270d2c827823529060d2c181808f0fc2)) (q (ReplayFast.packedGroup 6 0xd661fe91ec86af11a423d863a85930c9419682c8859b354c0958d28859301343869020829f00f41d383a311b101ae018806e80ab11a42318200807b0d2c035803d064a104c02a80e120f5041e46488a9055e228202ac10700aa14e40a741e187960d5a0a7c34b00d600f41928413038227ac02a8535020f4d2c4f0834b00d600f4192841303824d2c4ed853700a904162a583d3264501561a5806b007a0c9420981bd269625b41a5806b007a0c9420981bd03820154299896e80ab01ac01e810506960c9420981b9037a07049a589790eb6041c3ce403f906a15d201ec03f007a053c296934b00aa041e4b686cf12ed015602a8767007e00f40a7852d05920f649298105020e0782036c02900d9078e3249256820f041c375896683c314b401f803d029e25da02ac03f007a053c29682c907b2494c082934b069601548f081e103c629445068a8d14ce2a2453c854b0e4a23aa0f1d34b0a5a00fc01e814f03c61b3436c8a6a83c74d2c082806b24a60b241df83d90a5a00fc01e814f00aa0784166834b23c2078c31a876b06b2079c347827a86b34d2c2af86b306b222e45084359a6962374526835914d9237646f88b98dee23ac4348a57211e4c8a359ca6f0a662a722afd34b0abe1acc2a5853314dd1ace9a586b28f3b259c08389770dd723ac4bd463594ca29fc5278a8115061b6437b8869211e20049278a7d0ca229ec2ef863486b329ac1ac8a1a8c6b282c53f8a1d06b22a0a0f1ca3f140628f45258a4314821b642a588eb148d078602a803f007a053c29682c9059a494c082876912c60d2c9a583bf23c207840f18a8d14ce2a1c54488010e4a42fa0f1c1e312e90d6638282df0dd207ec1a1934510d21f5484787cf264605b41ac41e386960efc8f081e112f62004446886d0c7a25da0f0ca57153a29245458a9515321c1c32488dd0e79015601f803d029e14b416483d9059a494c035810503c2166c3ce88b903c601543b486350dd628e454a86191ec51bae375861d111f40f46c346eb947628d432488010c2e223c33a4055a696507436c80550a66295c54e855f11d62a620f1c105059a14b401f803d029e01ac92981e10f3a22e49a5941d03c60aac375876900aa14cc4bc46eb952a0de452941e383c24d2c082852d007e00f40a7806b24a60b343ce941d0db222e416483d9077e28e45008a3b0dd6078c5178769146a200446ed4e31119078e51d854b03c51e762cd934b0f3a28e45168a3b14563ffc43d8533269e23723cec79d11b31a3c31a479d9eb234d47b742a7854e257a0f0c03f007a053c29682cd24a601ac08281e11eb24d2c1a5879d14a2290c5468a3105560a9c3328a87143e19442ef8a848f3b4ebc0f5879d1a6a16d47b7479d947228b451d8a2b146e285c36a8fff10d24d120f0c03f007a053c29681050f3a0d2c9d781eb03aa4d2c082852d007e00f40a7941d05920f641df82cd24a61c940f046eb94aa2a641bc8a3683c322e437588d9153228940f08a3891b3505446c8a011476285c2a582af11bb42dc51748d986f20a9c50c48b9947a29241bc8a288dd7078c3758a3d06f22922392c6cf0daa2a62375c1e30dd629541bc8a988dd71bdc0f088691432289c847931c83c728e451d8a37217e4c8a0a7c1bd029d0786153943a82cf0d0c956403d8a5a0b241ec83bf059a494c082934b069600f43709247265607548bd87390ece1d9437f81e30dd607840b38a07147e29bc5358a69143642bc0fd8343055e4c5c44646eb950629045328a7f14fa2874367864928464d120f1d24727b6015a0b3c03d0eca1d9c164852d07b20b34929816683c3281452c8a550a961cfc446886d0c7a4cfc52881eb1431059e923805727b625dc367896312f6041c4ba926312bd00f601e80e5069600fc17082c90652233c70c806b02ce09140f3805682cf0b841648329119e00fc70c852d07b20efc1669253020a07840f181671c320b3c81742fd9ed6339421e8fb082cf0d2c9a58e1911ba2364a1e82fd141214142af816714de14cc54141678dd61c9453f8a4f14ca282c53c8a4114be287431e834305be10740fd88690f9e059c0b68e868e4b152c359c533140d157e5408a130a962a7217ecf6d05fa157c54c8a57153a2a2c358c8870c79157e52e87271a063de421f8fda85fb141417e87270e4a3f6c78d857311d90bf654c8a13144a29d48888a6c83c71da495741e18696478402b4055949e0784540403d869600fc17082c90652233c70c82fd25e603c4817846300aa012c01e801303c6015a02ad2f306960c0c37286b100ae079c9519428807f0b241ec8105007e119c23b810b021e06f40498b5d25e629dc45c84571d9d00fe16483d9020a00fc232810b021e06f43f0809316ba1b94979815900aa08ec8b2403f85920f64082934b007e06f43f0809316ba1acc97988fb14ee22e422b855e91f700fc04981bd25e61f8437287690a1a29dc2fa88b983ce016a2afc50f1d9e043c2948878807f157c3b4803e820f25bc4ae854b12f500fe01f810505920f64083807f24b213f445c48ed94fe293c54188eb8dee221e443931c91734d2c287403f859a041416483d902160d2c9aa83030dca1ac436492f303aa41ec2969253007e183431d81e723ae175c4b8896312f6257c4b981fb11f500fe08282c907b20d2c9aa806b007e1004078403f8696) (ReplayFast.packedGroup 6 0x74e15a82ab15722ac455692370cca191455a408f95562b445678ac521fe0d0c38086cb079a21a4438886b211e1eec41e873d044219b43944009807a0feca0d83a707461da43b0840700aa00240e08509029e1b941a582e101e21434281808f05f20d64a07405582da00ec29c8769007a101c284814f0dca0e8c1d3834b05c207ac98d850d011e074c12285030b060cb402a83592456109c1008913053e24da0e9c14f01ca4c6a0b3c3cd0c8a49443ed924e807700f41fd84070a12053c1d3834b02ce24f449f81e1156e07ac98d808f0402506c12286b90076074a0f0c03d06d20e9c284816d02ce0e4457587610db1059e0798761007a0e8c1c883a702ce2b1c5788af303c20a1c55941e1807a0e9c1c88167126224bc203814f069607ac98d808f04020b7a0b3c0f30ec21da401e83fb080e07041d3834b02ce2c4436781e128361bcc585821905f20a2c16fc0e504890a2e2869482843300f41d38b1107462b540a7834b20b24c6c07881d5157600d415a81fd0431078601e83a716220e8c56a814f069607e40f0931b01e22aec01a82b520e10786196803d074e25444a983a315aa0d2c047828b04020ff45858abb0cbe2b8432382b51ec9059e079816d0ec21da401e83fb0382053c1d183a506d20f3438381e110d2059c39e888b0fae494408c8123023e0b7c238941b07924c6c101808f0cbe015402e8d5a88e31b9435c8b8d16920be423d43c98ed214b216fc16d023e04643b08769007a0fec20381c106960b843798ff52836084423c80f11c6614349f64167807a0e9c324864505be059c56f923716110b7e01e83a7069627cc17092371fea2aba0f0c7d5211e165a079c16d0ec21da4284803d07220e9c1b483c905be21a43ea908f01e614e4587859715dd03ce5808ae70e0e494498e81e101e615144488aa087932c3429c8afc85bf00f428483a70ed21bdc36786cb15fd05b601e8369074a101c1fd8769074e0e441d185090ec211c42e78a93152e2a54382816d10d21baa0b6c3cd0dd20b7c3ea908f0792494498e873d148a03cc2a2863f11220a6c50781f9040605b451083430f9d173e01e8369074e0e441d283a30a121da43b084710b9e28dc51c8a3b0d961c141e6870d10d2423c39e88010c8a28a491b8a328e1b1bdc51b45cf8b9e00f41b483a707220e941d185090ed21d84238870d153229b454e87250fa61c1c1e687d5211e0f2439e8a490c8a48dc548470d8e0a186c39487250d9629aa2e7c03d06d20e9c1c883a5074614243b4876108e2220443d888310da1f5442e85cf0e1a1ef438290ff0792291c91b879c8f7b00f428483a5074e2a640b38a6c8f3b0ad487f861b151e2a6c32286748e1b28dc87f8a388b9f21ec84782e1069600f41b483a707220e941d1850907f61da43b084710b9e289454e8ff5079a1c1c39e86451521173e43d87d5007a0da41d38391074a0e8c28487690ec211c42e7887b211e0b841a5803d06d20e9c1c883a5074614241fd87690ec211c47fa870d151e2a6c1e68645249d1c36440886d0dd71b2c37b44719456294c52b8a59149a295430d87010e4a11c439445cfa56e289a1e4c3c906a90a1e15a834302ce21a443888410f7a1eec42e828715ae48dc57681fd0c8a173c1108677087a14345724287856a19240fd83d1050d165e01e83a706d20f3438381e124a24c7439e80f30a8a22442cb8aa7246e191455246d9960e2c0c36c8869267d1b6638387d5211e0784928931d154603cc2a288908c6b1b3c37b452d8a1a17ca23dd3390ac6170a1fec3d70dde1c321acc4150832118c91585c2859b384446f42c9895601aa0a7c14f012e00f41a5852d007a0e8c0a786e70a161e720a7c6eb059a10ac01e82f9011e0ff40a783a3074a0e441d3834b05c2015c1ac86d908f60b2442c88b90c6a25ac30e81191a8d216669f8d970232509c45c46d9807a0e941d3897113ba14e44f8435990b20d64166803d07460e9402b86eb08560be41fe814f074e354c36c8d5701ca318c21f8a6115ea14e457b46d99ab2354c2d08d4a86b300f41d283a70b060d6223dcb6b169a16845ad42c9a6aa535c0f290c708da11cc16442cd807a0e941d183a711721bac1a58859007a0e941d180571b9a1b641fe83a708f623b431a82cd12f123b630e861b0ed22be429c8a8691bf237c8318d1e91bf04ac08c8d1c90b3216401e48dd823e34ea46cd04b049a357236cc03d0db221660e0847a8db30ff40a7803d07460e941c883a70696373402b8d591b2e34c436c8d591b2e34c426e812b14591b6626e812b10b2299a1fec6eb029e00f41d183a5074e0d2c36c81c111720ff407882f9085623640978ef504b2008477048d992f225c44b5861d003e3d1a1fec03d07461bac21580e507fa4aaa45cc9a112c214e44ca406d87b20f5c036485994da29345359343263e18f241ac23307a51e761a580e507fa0c12375c50d0db311ec01e46b3881200f223dc3a5033f0e9c1ac40098012067c47a4479807a0bec04783a307220e9c17086f3246e506c105847908f61c6c3e2828b11ea002223dc47b25dd11e623c8473002518d64f089f1083a275a2afcac3083a2b0229ac2e9209514b620480f0844f089c45f41d385f2074c9b744cf82de49aa05ac0b50102133c28743fd84760f4e860900487970cb442c43bf825e38ba164c0310591))) (q (q (ReplayFast.packedGroup 6 0xf7c238497b87624f6a0d1c39d034525de0f392e092e706f45984971869a0b2c209496d87860fb24b5c3470746104a4afc3d707560b14209479b86820fcc83993a28d4f4a7c02940a7868a029c99d879b0f42410443a84f70d4e1bea03ad19500e9257619c933081a31bb40ff803c8013034400449598de6083c1984953a1264f8a419c65d041e198a416c12b0262349a321c485084d190628d84950ae620b493c86430c8201a4419855292a312545e284b8927f1a1c3a4941f0af2427432f83ff081a11dc2ea9475066124f6301867b0cb924ee243937e91f71a3c395863291b70a0c7bd453591b614d46bd48db8a6a236239bc6f50a2912fe2368465097d11ee101847a8e5f1cbc39b91470b7e139c46d88fa854f038427582a6926f17e43fb492f88121cd43bd491386360c5c0cd4905829a4bda47dc26b16dd23d619d88f891db1cac39887c491bf117430f48cb8dc20c0a45cc4892601229e247843d240d22460a282630ac50abe0fd82af29a1222e0ff86511095024e04992f2910702c427e48818f961fe4917853e90f7146ca3648618a52042242cc44d0af63fa241ac56d0a364aea3f0c233106a398402481ef0dca1f823edc4a91ed91f4e129828720151ef61268f588f3b14ac90e46b3849a085c35947258ad64a5a386c34d0406091237cd28d22b51bae2dd95008db342ac943435796321e22125c2531dea0d5c12585b51db90d5e127824b048e3b74775873506ad11be222916286af0d5c9dd846f179a2f2c0108eed1782451a361cb3b032d1afe7eb80aa8d73115c2f841d38cde074a359c66d25fd1a4622a8483201d07de86081f71c324092324c4ad2135064e27d81928b9f40a489591088b2f4db4779455fa04200bc16a93df0449069e0d392448a5b0d040d4924325590f8e1f1912088f70f8c9fa44798dae0e04176432f85c200241d1832b065e4bcc75f8b30834703fc0d140bb81764a72065c0a7019511c61d091f088931c9ca2743fd89aa301206bc0d7005a00ac91c40d78086011411780d6871f0a7c1508bf4853f0e3c33e829e879f10ec219438f871e0f2602c84510d2903c604a80f0876f17e425086f8871f2ffc0108b4f05421b0c35a860d17da00e45c785c313820edc1708bdd17e22e4c2d082eb13610dce1b990d917d90dce01c829e85cf135461542a197da0a841738c3106b30b9c4538bfe85cf0a2c17390d9007200745cf42e780b2112434a42e589aa4b9216fc4a318490a861508bec8557161c84542a185160e3c15042a788964492150c015003e2c72145c28b053f15dc5ff428b80722d3c24383b7171e40cc35f86b50cfa183439c8bf10cfa0b843938bdd25ce2e4a0f2c2331f29067e22589d280b3016434d8bec80b307940cf8059181209345ee41e58c1a19f43488bfe833f016412382e505c2067c2f281f4833f0164123948880b31a6c02c414f85364eda02cc69917fe016410a86830cd20c8418a80390cfa17942f4814f048a0a2c0cf829f03ca541458b429f8c1a02ac5cd89c112b1079685d9505002a2cfa0cfcb230036067c21481e51195067e6098c3d16fe124c0cf428b8cd21a0c02c85e50bd2053c1458321062a091433e860d06460a7c9ee8ba305422e6401942a180960b9c45b81de853f00944ac428b8642016418a86690d0617942f4814f048a42ec14541e586420c8c019414f829e07949c3828b803a46420f2c23b03ca00945f1801f16b1079601c828b0d760792145c0251825079635a80830d8a00e4278823b0cfa18340f2814b06420c7c15082e106e609cc55f8abd0abe3c8c5b48c2083cb1ad404186c5007213c402582e505ce40bc23189bb2249053e33e823b181e17e4306803903ca0a2c0a789c11725053e33e814f16a62cf45ac8b4b050e46f2145c0ab277a2e6a0f2c23b0c1a0b9417082e7082a4e1c4088469137609d48c88955131a267c19c907911f101665ff81e500b10a1e4268787202507967c7803880b3016400b8b2283774e1c3c4859b238d01665ff8bed0d0619a45c9867d007207944e382870222052409d8c2916aa2ecc02c805303762e02143cb130071088617082e7202d07e617182e108120eea0f2cc0f0cfa17e401c8825109a41e4589867d0072051c09d8f3b1689074e24d819f85061f020b6c67d17fd053e00f802117c503ce4c28629185d025e0a59108807b0f3c05287ce801300f41d280f306961acc07880970012067a079c0eb029e50cc079414f869600f407982f9029e07ac0e983fb080e00241d183a507220e9c1708003005a00a486f925303ca218437a940d059a282460d8fc3054205b20f0c415083211d42e1868f0075074e01e83a3074a015a0b6c963054e25820b3c417082a13c2079c14f0696039482c408f8e361f1202ac52929ad00ee20a84630c72170a004c1c10a1200f41d18391080e1da43b0816d01e600ec29c805500121bcc0478aab15a22b3c5628acd21fe0f34322932510d1023e29c83a307220e9c1b4861b03a62f3c60e81e102564f645d894d7172d002602a816d007614e40798761007a0fec20381c10a120e8c1c88369283607e40048035011e186c0e981e102ce2ac45748219a1fe0d0c83b416784321b2c582816724a22bec3eb92371116200456d42198e0a1ca46268881079a21b458290ff1571078608c8123023e353c78093391c51) (ReplayFast.packedGroup 6 0x157604988d10d06168c1ea85e50bbe00f4380855d26b6231446188a91116194486992568abb00f42ae45a381260d342f285df00b21da43af88d50b46252c4a789491262250c31e88691082423c445931d215e249c2a388f3121225022d1c5e501260d343b4875f11aa1c042ef80590022001c00788c5119a230c4589313079a18f44348841211e222c39f81051152151c44f890911791576003846b20422cec3419094812700f4231868f0b46024c02d85038a6a22920ffcd3d0539024e341803d000e11ac049902116764252049c8b50b461a0c34785e50bd2177c01e8011000e003c28188d1118a22dc46688c3128e0d0437d886910820a7445481ff0786222c42585cd11aa0a0c217875d117a4c4c2ae889f034a49146e583690702072404981ca8a0717a445b861d0d1e179401e85030cf2230a281c8b50bbe231401e85a30d061a3c2f2842f11a2233446188bd128e0d04281855d0df64ccc44f886910ea4d6c42087e51152222c7f788d50eba230233cc4151f2e16847d1455d882e02e427e85790ab9140e37a8059082e001c982822f0a06220a30ec61d1169140e8da85030e9a1dba30ec8d10b461a3c01e88cd128e17942f485df08c60d045f086fb10e220fc46288c3115a16341a485a5146a1b9c182904f26fe09d22d1c5a303ce22d446888ad03aa2f8446645a383aa17942ef88d1118a233446188b5114a1b2c1a0861d0b1a1bec95c85a28caf0dbc9104335866a24844a6891c866b195c30d8619129108b61c39066807b00f41528419082a234434d88c9046a08b446686cb0dee21c443a885d0fca23fc50986790c1a186c2e188a50dca0b2c16188ad116a22a419a838112d919e601e82a511a21a6c11688cd0d961bdc438885d11fe284c2ee88c5116e08d44648475083219e433a84b10c7e191432388c1115215e416183e50eaa1abc01d4a139192106446185eb0c2e175c31f867491ff00f446888cd0d961bdc435883d10e2217443488410d36232415285e70bc2230c4628617269219d4454863f0c8a0b0c16388a50eea4d0c2bc914311611a7620c830f03f607f452888a9118a23547f5863f249d00f646888a1054a106434d88c9119a43fc4348871211e217401e869d0eda235440088a9058a229430d86750c7e3fac32241d983aa075c0ec88ad275e230a34ec8a10d36232446690ff10ea1f9443587c90832105c3b088b505b2260c7f688b10be617b482a850d0a0e1b9444b88bb249a22b201ec8d111421a6c46686cb054a0044003800f26261dd43b58407081a1a7444b88ff116e294491381d5007a176c46181db115a413c3738a52807b234434d87750ed6233436582a5114229449138a13115211ac003902103aa1a7444b86f107fe104420688c921fe21c442e886906861ba420a838f08ea004446285ed0cc2084c323902d181a19d401e860d113e1b0452781870ea9284e0ea869b114211d42318419082a0b147f688a50c7217b40eb8a130b85294620c81fb03fa22a47f688c491ff233445082a5086e497447f81fb11511a76468869b0eea101c008800f000e4c4c45088c9119a118c235869d14aa22dc25890ff10e221741528a5094ab142c529c533117529467b587270cf1251e20c84150d921b4c36585c3128d293e3b586f10832105c9d681950a223fec3a285d70d8e1b8c2f64a4d800e410a4c1c33d07820dbc4c14a4b87820dbc1f648fb8b06510a047c3db011d181e30388fa8d7f276435f4a458672421a521c48926d528fe22692c08b2b2764667437986f2411a14ac20b0b2908a614a8228947b0a7c6094a3b86e62c9a51cc317274d28de24d923a81bf037c9e04a238cd63c4a2cfc5f90b3d27162279292898f0674263495d821a0b3247fc419138902161b488ad114a25741d48085113523f651188ff11fa077447b4a35918622dc20e88ba946705bc7414a3182fa4d420dfc1ff1151034606881bf113503460088007001e4c4a047c47508e60ca41ea808e81970cfc06580d103f623142ef88a0945b0e744884a2b882a105c37384f094531b942e14a1780221b7450b4a2788ea11ac1eb9490944b114416f494d8c2e24624a2d02f04ed195e4a2861d1299088e20c86571fd50876111830b0439288ea6081d703b224a2510c3452745236e6f288db1eb51f1637887090f8911e619a8478836b11cc00781b5295d287e070809e8c1f04bc3074a1d8dc622ea50dc47308d648a250cc2070bad1916462864511a9285e37081f294271b944564a1186da0dac4864093812622b2507c46300b60ea48174a0d8ae62542505cbc525f52826456836b1161281e8b48802940b22d446883811159280e33793ca940303641a949f381d64312020c215017e01024f8c2511ebd27ae0a0805693c3350c08f8d2c818f496c06349dd8e861c6a032c49702d601948c28cf89383222490592b2934b270409889a493b70b2c02449d785224272469d2c310ae13542cd88d30a8108f6336825325fd08ae4e3823d0456437ca6149c7889a43ba23dc35108f5237609a88dc87e70f640db841284370ae410d830f07e5270671589a5026e347a4dec70f0e7126c6599800d21cd26964d2882d825e20b24d2ce2b1aa1262e29484ab17511f3e05880ad0ad1032e05283c50f9d018626580cb00c21382386c2c70e19260e15c83ec88e318bc86640ff81fe)) (q (ReplayFast.packedGroup 6 0x289c37294a4820f02141a3820d020e034401e846300b623440f3888f1149041e01d808503e60d1c10680d1007a041c13d88a111a222a40ea81fb12062332083c08503e60d1c068846320660bfc181810703aa1b24454943b119907ce0428347007a0f5c0f98412841b11d4231863323c218e20f9c0d1010a00ec20c88a111a2161c3b588cd14a23fb448185ed03aa4eba083c03b1141034601d88a111a2021401d8093068e00f423a84631192041c15a83d7114a25ac1d191e10c660f340f98f6f11620dec44d80d120da294a0f9c4632072255c13b4085810a00ec0498473001e228446488cd115a0ad445281f311ea020c1068a0f08120ea41c9895d1135083601d88a1119a0d0c04288d10b4622b49a2886b0f9207cc17681d511920ad44528093007a08344588705155219b433883791ed623543b09442841b244446a82730e02183455441f3810a00ec45088c9056a2294049810707ae22b4468803d08ea001c2358369045a0dd44588911034601bc10688330539021601d803d03e60e240ea88a111a2232446688ad0b46075c042889704320da41168a0506ea25cc1ea88b0843307cc1c481d51192233446885a30076228445681d7010a225c87f88750fca22941a1803d08323d6447a82190be60ee43b688b51fda25b445443b988e6003c50783a90726226c08688dc843323440088007001e143452a9312810b00ec45088d121fe21a4847869d043221d43f2886b0f9221c442e88a5068622b401e925d116e176c1dc8f5911ea021406183f511690ee645688d1007a106420b836906ea22c4139860d0b6219d482a8644871300ec45088d1119a22b44428869211e1a7448143358cd6362215cc6d105e108b646888ad0712226a0f9c03b002207cc23a84630c6600f411681c11e7108b601d81db914222b40ed88c283830f34468416d8a96227a049c8a111920ae445a403b812623440b6803b038205b4468809303cd07fe4869067123d07060f483cc832f001c23581fe807700ec0b6860d11a2024c01e819704f6079a0cbc03b02da183401e846304e6016a01dc16d0c1a23440498419082a00ec35a85c3079900ee01d81c10e1a00f41eb8093000e065c2f3847b0085065e4688093079a05b201dc16d0c1a07041018093007a106420a876d1fda00ec18a86b5048a170c22b85ea807708b418d833500760ee40e080930eda0f943ba816d0c1a080c01e800708d60a640378559032d0cd604988d102da183401e839d03cf079c464422d8382080c01e86730489079e30d88a48077024c0b6803b045a0ebc30681e7007a118c30b432f88321054514403b88ea106419a81eb0dca00ea116c3490382080c01e800703ce25dc8f9824482db0704049832f08ea118c11686330eda0f9433c8657007a42543a1841702da4192116c32f045a07041018093007a118c003855d0eaa0c6c18b83490eda1dd41068559032e016c3ea4197807a0e7413a83bb028a052c0cb47d581260cbc01e88b5082a232445282b71f3a00846c347558382080c01e822d048a195c628832f0ce7024c33c81c1040600f43b683e50532425422b80ae873b118c1ce8617a05e09d22aec22d007a09cc231805b06162292197c1c1007a08b438683d711a2024c23a8463000e185c31986390bce2334021832f115a15741b4839315521c14458455d87ae001c021855d04e1185e1a6870d07ae001c30b8a0f13e6104a30bc2750a050c2e7b78e8125364a9a116c8d103aa0c2c0f481eb119a229411688ac861723440e080930832185c18586731fda1db233cc6f10ed90f0e33783c28ce7075444b88b51186231419f86d31fce20ac43593a311990c2e23a809308c618cc32b81c1040600f420a830b272602ac7ce8fcd280e3f12185c1c107ae0d3430b81d511a2024c01e8419112e230c369830b1fda1dac46688d50e0228842c3886b082620f49e346178cae11d404984630c6631440e0803d0c2e0f5c23d430b8da618fc4628fe7119a20ec415830b10d6421223dc20308ea001c235820d212a4a3c23d46178cae11d404984630c6631440e08203007a001c3b686f107ca185a32bc09311f5185e23d820c879b230c30b88c8878702ac8938f9c86f30f34103c70703c3508c44241c1812611ac23a82070cc6187401e88d111aa22a446488c5100222343ee886d2692230c3b6876b119a1b2c37d8885068a22b444b82e103d61b940e081e1011e25aa103c09306f20f6c3a688d1040e22d21bcc09311a20f0c3b083788c8f3d7c1418de886f3510c37880070022003c45488c92626233436586570c3a0de446287450c8e1bdc43488412692230c33984b10bce22da339c419082e314c36385331439195e36588c908ea11ac31f86610bc2177437b88b7118621c4258861710ba19ca1bcc6cb083210543aa91430d5e22c430e88c50c8e1bdc434887110821f5442e934911860de445281e90b86179c30688b7096219ca30ec41914310f0e4688093116a1874103c8a911920ac41e1847508d6233436583410cae198410385e10bba1bec42d8a128caf0d0436591430cae22c230ec57901261dd22f4d2f902a5177e1fd827685e30cec17840b9882e02e427e45cd88e611ac0bc85648b471b5c365892c8abb118c8178a0f12e50e561ca889a83570044003800f116a4c4c0d588968127024c2ae875f11a9) (q (ReplayFast.packedGroup 6 0x353c7ac88ed04b63c02068c24b1692354447680b184a23bd2053c009007a00ec0d58095248e230445a80090682069445d88ad255a227c367886b01fe1f24458836b05de4cbc04181d502b20ed439a8502810f00f4043809d80121b84456408780121ccc0ac88cd0106002439887330dba1b2401d888505e20cec43581d50f9209ec177808712320df449a408783ba229201ec03b00121054007803d0356073404e86c90dbe1ccc36e86e122ea1cc44d288d711ce23a447788e3010e38b471885a105e1027601d803d03560734047800908e611ac3e288c11136235404e808521462f6204ec419082e425c05886c6811f0164a218bd4807f00ec45a403d807a00ec0048473082a0044003800f116a226c98981a90e6a00fc02c8a3d279a2324a218bd518a22c4c33889e1026a2e7a01fc011001e001c989803f007622d444d81a906d200242398419082e11ac84b87c52146235446683c7010a14b45ec88bb01c228ac047403f8e66002201ec00908e6003c8be803d0266226a01ec84f113500ee01e80090022001c00788bb00760674068809d269641ec3ad88970106235446687650ece0d144649313010a029c45e84ff116e12c401f9084813b002401e88bb013a1b7c047803a81a300ec004803d11761b7c04e83a7011f105420b800f20fe13c201dc009007a22ec36f809d1136118c817808f00760e9c4568369082a105c46684f10676020c47c403b8832105c05880d10d8e0c5401d40d1863a0ca4209408f88c60274817803d001211d423984190022105c003846b001e0a943b2875b0ece1044203838f11764c4c46a889b11921b7c04280b10d8e1bcc94790a3011d02c6239800f0e1e0434427409d813a00243b388c0813b02c404e8009020a41b436f816701a223340418897115a22c4452834506e223e2068c009075a4ec2058c009007a02c204ec009007a0274058c8bb012b0254068409d80121d940cb803d013a0b1445d88971192021446688a920da0d149e286d11159027600483ad016203c40d381970832105c0d1841312d60c7418a88ed04f6285c363870f0139069e1d682cb12e2068e194831f11da177a0cbc0090eb62352078c009075a118c0789301020a41b43ad87d102db235404ec8ad010a22c4443809c820b00f445d40f1807a002445d80d18dbe059a064c43b19f902c60db81bd033a002401e88bb112e227c83686df02ce02944568083067203243d08875013b2214466403d807a00240088007001e1d943ad87671192235498988cd06861b3c04293c511d622a445883d7072d023e3228c58810b02740b6403d89aa00240088007001e22841a6803d0eb6187404288c90c8a1d9ca219313119a1b3c37b886910e22104847885d011e230c36e85e70012004400780070ece4c4c3ad86450832105420b88b70962315462986771f8e143c28b909711da1b1c1528883143602c4055870f07b206e41f9906e811f187446280090eb62354003846b1116212c454830f058e0f5c9ad8741013a01ba042c765001100f6004876511420d3426a800908ea11cc23184150022105c003846b001e2324513803d0cba17742f084c1146a22dc3b39313096230bc7fa850f0a2e1f3c43c403d8eb6002201dc31f0825002601d8a4d010a23440478011000e003c4668105116a002444d803d0a6e4c4a01ec3850eba23541e38539034e22ec2848896801300ec4508009011e021446881e71152041445a82b3114a233436583430df621a4847803d000e11ac07888c10eba235438083c70e7a18fc068836f1162068c037829c81a323043ae88d503ce22a411188c50d960d0c37d8869211e1c041e3873d0c964e8415988a510ea1f94435883d0cd20fbc39491b3109a200c80592d3124a22b41d780d081e300ec4508009011e021446881e71152041445a82b3114a00f42b586590ede075c516856b116a233445883c10a6649140cb8327117606740d5831901e1075e1b4836f122222c2082c8cd11a21b2c01d88a106861bec434908f010a00f40088007001e1d7c3b488d52626041444f809d263a22c40eb88a503e60e2c1b4838711360fcc1a388ac83e741a42998537115a22ec836889a83af118c0eb41e78022001c00782ad116a1d7c3b488d5262623341e883430d961bec434908f020a4c8c04e889e83af0e4c0d18944838314c43fc40d18d323daa047c68f01090026468803b114202140088007001e1a3c4668343210a21a443a908f0fca1a74481808f262603443af88d5020a227c00488b1263a02762a28547017222f2004c8d1007a00247ac8537072900260ea803b007a10541b4800903b608b4360836480130f640078347209e0bfc20983f30dce002404e40d18022003c003931303aa00ec45088cd0686234401e88b50ede3fbc44f8a4b11620704502838301a222920e0c1d51eb20c240d4889b073a0e6c45281d711590346231871507320d94817827a811f07544688085007a1da43ae88b511aa0f1c1f68369070609cc45240858076106420b808501a2023c45088d1119222d419e876d0eea23342bc908510e221d442e87e5130622c482a91430dca18fc0e08674820f07b4197408f88c611d4042808f074618e41c8800f08e60e940868a0f01a200f420488d103ce226c7808d87022a3ae2047c107010a0d1c170803b007a10642098325011e) (ReplayFast.packedGroup 6 0x12bc6578eed227a43b20ffc4e9060d07ee379945e83eb12b4343864900b6119c94741f3a046507a0f8c01d1c49076601c81d883bb097c14984ad0abd05c611a81dc815302a40b887ab102e13da0f6c48904ce1a4c8978235227218120f3c6711de907868d2801903c24da476e41e38ce219bc78e41e180363bb20eec1f1052a17b20edc13921a907660039051090e012c14984ad08fa121c22591a310ae1c4c18941d789d644520e5c5250e92072c2e8893c83973fec3959152837f12cc77741bd92221dca0dcc6e706920c120dac3b1265506ae1d891e0816f129c96740ad800e01e48d4810913ca066c48980ad016e45d4180809a834f01e40a090351e4e069c0d4c15b02d6218479441a78ae6447c9788437035a3c8a0d2c49b2319068e13885a6832f0d240f593ae8027001c1058211002505b600383e52951059e08a8133a29e2dda083c399269500ee1c0803a820b0284285809a81ff094479e40f184ae1ef2068c12d04b6014a065c8db1fe503265e38de4817317e41438620814f10f481f409d891e49ec95040998e8a1daa04ac29310dd024e8ed816b0c81023e2b692f0810f123c92a9201086502162598f80807f32a465c920d190d00f601e8439087e33da01ec0c91f9d00ee36b84790eee1ca2008c1452599003e74585f48013084c8da4007800e00ec00484750832105c23587630eb200fc00785c50cba23341a0803d05c21b8400888c911aa19141e3808507da0da404388ed0d8e1bfc387873d116222341b6886d114a4e8c04a4087863a307c9958235257a07b42f640858fc621b401f93191199004601e803f0012001c3b1803b002100f600380090eb22354466800f0b8a00fc00380090eb21d8c1e3803d014e027438388c9115a19140f0403d919a00f44568bad007e0f1c4668341001e171400380090eb21d8c464864511621cf444293350d5221a41be8841114a172c8ae81be807b00fc1e388cd115a0d041b59334801f23340078009000e1d8c464400f918a1bcc007803d007e001c00487590832105c46a88ad11420f1c442933710e20df450487bb114a0b8c387915d0d8e22a436e81db055d00f6007803d0de600fc00380090eb21d8c23a8419082e11ac30e85dd0cc60e3c84b8085115a230c452837d2805021601f800922ba0b0c5048f58807b00fc00380090eb21d8c01d8093014e187404e88d5115a18fc1e082068023024c4bd80a6801f001c0048759007e1bcc3708419082e0b84363870f020a1bfc0078869211e23540f1873d267a22a2007d319007d001e0048463007a016c81783b5007611cc0088417000e11ac00788b52626021431688cd0eae1ba404388ad02660b74442870f01fe45744349037113e1594454904111764d3406588bd112e141443c4087807a02140048463205e016c3ab88d5007622d41da88cd0c5a0044007800726261b8492380990e72225c45d86ff01a24d02042c011001e001c989803b0012510ca288085115a0b8437087c50ee5021601d88b511920214004846300b640bc1da809d06d6021c7b5403d811e00f204ac1071185023e008800f000e4c4c01d82a50012021445682e10dc21f148724085807622d446683410012221443a87e51fde1f9c44f88b101fe226c0d4837f061100f601d88b500760254a289443007a002404783b5010a3d647b588c9010f19c47b7867d11d9021601e808f012a021c0ce8085013a00241da88b10e1e03fc238889f11860f143cd88cc813b002445888c922ba0ac4454408580760254a28800906d6027404288ed05c222b2042c095001200f404783b50e721c244648009007a023c1da827b03aa0dac043819d0022001c007931311aa0214456931d248e25ec4468893112e22843dc87e5067e086a047c03b012a51440048419082a105c0538a3d212e23b405c86e1137a023a05cc095010e067401e80a7082e00eca2880090832105451e90971eb2284447680110ee61f1436e81f50172059c48c80f1078a1e6a0b3c37d061624ac30c892881e3243c07f88f0817324b41be891e812b021c01e80090eae00fc05c80f100760024239841708d604cc07f81cb0aca025444188cd11aa227c45d81ab117904ce0088007001e05b498940f1807600241d992471236072c0f580ff01e104161e383c1126503c60088007001e4c4c46688d51162021435888c2817303c401f8009010e00f400880b90dc20ecc9238099020a07c42f19124820b0024370875700b2106420b904f032e0c7447686c70a6a1bfc48f88f71246245c48c80d1268d02e607880090832105400881ef017223f436e8132817300f404380f1020a059c00881ef00121d5c01d81a502ae068c2e686af0e62069c05c41ab8682153a0d3c3630a6a0f7448f88f7122a2114483890a834b00440f783690e6a14d40ff41a3807a021c078810502ce00243ab81570b9a02e434789bc817300f40ab808708e6003c0da810f017214420b3c087001e287a082c00900761b7c0b38095010605241a98104832f106420a81338c56170a082c8cd114a22b445081d9057103c6004803d076a41aa04cc09902cd03461e38869211e021439f4087810e2332053c8a5056e2322047cf59114a0db445840878012029c04780870832105c5e69096810f029c047800901a2229404380a7011e00ec00487c520d61dca068c0d1179e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x463c00b8d24850b0a1421b843d22a231b2142c34b003231b463b844b05090d2e6328d63090a463ca724349a29a0d0e791801919a10cee058833b04364b140138342868f12b494780ae8687499c401802508ae19ec301843900720d0c5c880af1b664aa48b484a91c7d0d0e93388030fda10e4247843109e620143f587cb0ae6115c33d860301ca4ce48ea83431bb24aa43ed9168868704c41a1842109aa144a1a1c59b083e53844724341804e006c632433d8952072c181433b8436009c012845708720cec71b8e43050b19bc142433ba3aa3c7c79682071ba90a1634789d28437006c4134219a18227120ffc59b0fa507c6226833a816302c477741e185220b5416c83f704f1041e22782410d0e17d2058c107043609040ff94f10162007c76e40a98bf219ac247936303c648f49fc880510060a1426d87870fda14748f280a90861041e08381ff03c208640f8433b89d6039444a8049223607ac04f433984d61cbc31d4219807216ec657844f05e208eca1541f18162041c0ff81e104320bbc0f842ff82b61342177c44b231e13aca8280e521124bac2308467223600ac01685e50bba027c94788131201086600f8cac842316ec95141f1803e07c2105c44d005212b4026912d01ca13aca8288ab209a119c11785e50bba4a3c40985130662164c05d41079dd202c410582111dee07fc0f082ff003e113401c830105de4e3c11d85bb0dd6430440e800301ca14242f888112696041c1d783b10de611944e3810d0a46384400e8963050636c2108c1ff03c2084410c8cb0842302c410581ff03c20844657824b23be374c0e9821525d600747184211842232ea003c007295102ee00380ba865f001c4dd4327800e47d2100c00704010c7600391a6861f001c459430b800e1c2a184c0070bb10c1600390108607001c23e408d800e02320efc00703bd082e1058ee88123001c227823b008e16ec2158091039e0744a14420b83c207fc058820b05fe00a4181943129dd0c0e77b801f0603092c00e8e252a0a28fc2cd872485ff007c65685bb2a0a0074644420b841607fa178c44f0b7616ac11d82ef271e204421583d3103a1194233934b020e0d2c1d890df22661d4438d42ef889e4012176c215045e090c15e90c721e90b8e22691628587115c2f942b9846650cca3f94b9000a46c486042b3a35e056c6e842b18466276413086930b6a486416a822720110a560149430841b4b84a5b40b1816235320ffc0b1194107de88481112052091c2438241089e4b0c02484d5017e022c3cb87950ace208c59441698482113c54f8048820308cc0fb40b1843604040588169041a47e4a64902904c64e2488481111dd63b74713872705d60904227868700924b0c05f92f309aa022c4d689b50f2a12c4411854283cf07fc4d6416984360404058848704824034408802d0b52175c34d913482033bbc05882b9043604040f38168820304040589029052a086a080c2e301633bbc77680b102020ac412f82c2856327ac7884101857202c40808e83055a10e477980271dba214c3458467146d08368e78ef48203086c0588eef1dda04040138edd225200940a08e26820310e48e78e8302023bdc0f1d4d326c50406012947f1c6102c67778ee90162083408082b903c6086a058ceef1dd2083408082b91dd60ac47418eed08723bd433880b0856318fc1598eec82d305a477441019dde083415c810105610b8e8ef821a840f125410342e1a8aa53f496e42dd8b8a1ae20f3c48703ce3a0c5e6803910220b1e295822da0a2468c1ae872d13b9079e2438039225a0b1c61b8e2683c7078c0f386711e1a00940138e3129423b9a0f3c1451dda4f2401388031dba1e1c97b802523ca11948dc8e2683c7079c74182b90a42125401c8eed179a10e415693c9247a009c7798805100609f476e84a90ff21e1c3f68269004a17dc8f2939f2562389c0ad85c509e6053417c92a50cce26c496c910082d30b741068eef0572121c1168e83028a158c123816903c508b615c8521045a3bda16ed1df04de0832163c04b179a426477940b18162125425b88051006231c3c387ed23ca3fcc9cf92b102b609fc3768eed1dea2f240128727104a389c313814100f2167c43084f51de50b0e8768eec83c7078c77b80b91de904060808eef058610e477642c5828201e407293e1122645b2161c007091245fc301867b0b2e200c3c3916923ca11b4776815b004a487471341018202373c0128db1028245ec0138dc8857304046e542b78d0628da15ad00110050ace21c85211dd63bd467d81250ce21c9c9e4880510061f2c46385410a7e211c31342b19d063bb421c82ad1de60abe301867b146d0ab60b7808e845b22243c484db1de90836080820c84474474879420da7a6372c77b8eed1dde3ba4103c8892416280a080c1e129ce081c10d84ad23ba0404014807100722f34a614101895e04049c082228203081c10d84af041a088c003915909124064080902e841b081c10d84af041a44f4776420d895e00e4106848904450836003925f095a47748ac80710096016c817827302a6180c33d928f236e090c8d6852f07c5081e103820d04364424814860d1dee08b40a28295a28a09ca116c247090e3a0c0b48f04844702ac776421b83c232ba10cd1df1e0108468ef8f1c841b081c105c1e1195e477c77a420783c2) (ReplayFast.packedGroup 6 0x200c5d2867100720d1c19d812b0082118425694c7205d0d1e28d881486773dec7248bf71ece456492f814100f2499482242c79eee474c6f242bd81f2009c15e80c91d450af6013824d0ae6123c943880d0f66202c45788050f4a1f2c4018ba50ce20af409582c71e7614848918f91165e03ec9c5853f0bf617f426c84df07e21c743ec86ab187e3fec61942c79d8a37142558040857b009c1268573091e4a1c40687b3101622bc40287a510062e943388ea302323cec7c885f7058e11846f2804180523f0485a827d02b60af402081ae858f3794163902f1eda053473442c7809600a425592d70606056c2aa855b21e619944f640f9895e37544c28f228193123c2b99287100a146c40187fd0f4a2e9408c8f3b02c64dc407c4099835202c41c1834707020b1c058844f2586135404c91c50222442204cc0b106520e6c22792c309aa121c2b9848f00720e9419d812b1f160e9c3c487870f961e4c401854325f61c7433480990482224402480c91edd026660e91a30af202621d3c0830c7e121c40885b70b52113c8f28ff302b609f47b18241201a2244767802d18163dbc183915f0bae0bac48889a28677106c19d81691ca10e96194839b089e121c2b98039074e04ac7c68f8b0a520e940ad91e50f1a1ec40d780bf21ae012c60e9098874f121c0258039076639fc0b48fae874b00e418284a90c16429c8d1439ba3f23ae2163c039058e0e6a196c12b22610ca62b9920d21920e9a163c669178e0a94243805f0ae6123c01c844f10224b0c26a83a50772146c0b5949910521e340958131105e0eb47b785530e760b1c3798329065a0a6432f43b98072113c1d28bc70046121c408844f25860a9402583ad076744b473e8ba721310eb662d8e7f02820e246fd43a58ae64b0c26a83a7178e123c1d28829025606b471043a796ee470459743a580963b6c5e190991db10e6e5e38573091e4bec4a888030f0e47947f9815b04fa121c4088eab00460e6c1ce921d1ca10e767c9852a8737316c3ce8e7e87030d1c1c180b10ae606a4025848f00722fa422792c309aa0e6c79c8241201a05a48848049005a173c7208111028a02fc8e28f211eaa0e0497d8669213242b21c0c805101a1f2c3c987b30a86022c1c081b28737113c96184d5090e2fa4025848f178e3d5c8968e41025620a484c8f54868f02c41a38382872f098c1cac14500ad0cf6906911f02b60cf21c9c1b3017e52e21a3c347004e3de21c5c5731f9a10e401292f12552483473f815b1fc2487c76d43478ae63d1c21c802525e24aa4906815b068d0e0e0d48383016215cc6f58285889e4b0c243881100523b3402185dd05090e262738c2721c50e0e1c181a8870f37dc1c2d47f1b7d0e0e2578f79130a37aa1bfcddf130a3d1a1b7d4831e0d0db634189e883b30ffca1b41a98162086c2b981d9035232f466c8cd106de0dec1b692d1100a231c1bc8cce86db0dec0588039199e04c41b6437d8e4e121c961842909aa166c8588ede86db336c592804b08964264961836d19ad0dee0a2910886df415c64f4349a932470496441a98ae610f4453911f241a4aa4402815b0f96231c00b8019068e0d241b78bc70cd617e474781a91c6e224479087271dbe0ff430f436f803210f400b911f25524834025803906de06a47218b91213238fa0d4c14100f206a21b7c04b00723a745d590991d310d2671c8e93243e3d121a3ce411d36487c7aa433d9cd63b1c90f8fc883b302c42b9821b091e0cf41a38cd103b2288c9688805118e32f41a4836f18fe31e44488c8106f3095c224436f895e12cc6664349816215cc9688805118e0934902944c83b30d240ec4365852607ea0ecc1d919b50d2e39390bc83b3333463e8b2503b10d2624780b10ae64a1c4028cdb0f9600e48f48c8d02562c94025844b21324b0c8d58cd6868f086c66c833d8032005c19e8f2286831354597433d890e463c71a433b9cba47a47ce431d89524a44851411787d6045a137c4b31a0d031606280ce84cb02fc137406580ca099418e91df239e35ca18ec027239e3572132c065239e02c418e803906762c546328c6d04ca12148c7935f18d605644168c5f09d20bac1838964867700641a5431d80ca473c1a040c9817e032218bcc6b00323582137c4d527d50326175808a80cb0cec06480b1069201948ef8d7280cb115c8ef867b0c06123c01c834700ca37bc1378f59259a05148c68eb084df00e4098826f1f360b162a891cd062e4712137cc1506790196137803923be115c33d8603068e0b142b98489063a04c46f280651eee19ec301803909524a3c19e431d891e37e472f812b231a3af41828f6d0aa2311c414831789e639d2162c5730072115c33d8603068e122402591df01ca4ce41b7813106f201941b2837b060a050403c82c526ae45b4056831708da0c721bdc0391d8a2edc19e43798072477c22b867b0c060d1c6f2433d8912012c301833c86df4ce47b3436d89aa47121b2c48f23190d261a4840506c90dae30391d086cb31b41a9c0191ac50a16284850113c5032e2908f91165e14fc2ff86d50996203a064c33b050a477c6b991df016203247ad857323be2e047bd40c9a3be200c40687b31eb615cc3c3845723be0d4c06480ca86a71224014902f2702010c08880bf03660fac7b340cb8196380a142c33b06920a146bf8c69090a)) (q (ReplayFast.packedGroup 6 0x13545978ea283db123c75e8a231f69032e06280cb0161058639388df0695032e9b48853095e183406581ed02c2087481791d30bd108762478cf319be288c5d28ca316f633920f6c853002e12bc30680cb091e05847368e5714462e9470d8b7b1cbd0586257860d0196123c4829367022e288c75e8ba51d61045e7cf8ba51f69032e42980aa818b08740588573018a12ac9b48039205630eca058cf0818b123c05884af087a03142448487096a30d461c8fcd100a200c25983c30f961fb45958431002e171c73593671d8e046406540c5a6d210f42a2848f016212bc0f68c3518723f3425992071f3a0f0c4028803101a2cac3e587ed0f66172421880171cd624149b388e11ede3b1c67c8117165e05740b080c483db10f4247826d03da16d413786690c6e17dc903880510063e443f6843109e60b34176c5791f710b36764866f1d6109be2da843d0956013424784bb100a005c1168ea3064e3922116c7cb22f604447c8852104590876257821d0912006c05e421d816215cc257913d0956013492a88050f96006c05e85b504de08741938291804a3232137d17b02221174116c5f714861c7429f421d891e3e4464f41f784ea2b4a0d3d1df1b3105464ec8dd4820f12cc05540bd930a09bc0554099a29a3d6a032c0b102a2019404c80bd043a357416682ed045a006401c81070896319c6bc8551069213cc6b881f702d204ac691410780321a1c5a88c670482041c0d38291138d0bb682b8d38859b09d446c8d6f0ce21efa10ec0b100ca02640a880bd043a08b416682ed062735f40498d7885db0064633824120ae34e42b98d7d0cd64b444028803118e1e1c1bc8ff31ae209f40b48d2302561a6c2bc82d3080e51c453e42cd8ae609d446c89990566476c2bc8d78856719c419a421d80ca02646ae41a7a0a2112c1828423034d07de8e28e752399069e2548661062617543a991b50a26155c28b416981ca01e40a1909082a3019404c8d0f034e019404c815113b235ba0a8c1a703ee02f40328099016200e40a8821d041608742568573091e4a1c40687b3101622bc338802913b2113c01c88d916a2348c0b4812b008e02fc06d80ef056606ba10ec48f0ce215cc9438805101620c410e87cb13b2236422785731afa35e494b91d50b360a26691842b025646aa10ec18b16f209f46be90dd0af21cec4c54151816215cc05e848f250e20143e581a703ee019404c803902a2082c1668d390a42032429f871d1ff635e20a8c573091e4a1c40288c70f9619c40a88a231af905462278d49168e34dc5a185f9049a188c310871f0e46166c2ce842b2a0a13541668151226214f46a2851d0af20a2453f886b0c7907de032809903ee34340138d1283ef12bc0328099034e26146b941a780ca02640d38c5d003234320d3c0b1017a019404c81a7043a0bb40fb8c67114e200c3f69385002e17148508467231e348a176cc670ce210f422582c78d06274a10ec21d18ca009c636421d843a08b60138d72843b006c6b141a7895e069c2598d7c834f069c0fbcc69035300646af41a7891e2e9418b8573091e4a1c40181a70032319a0d3c48f18ca35b400b8a230bf2348469b91b325b635a20b4c02905d902f603280991af501f69be91b51d1613ec03e80bc81f31ec44049206813302c40d4809901f2069c10e82c7090e204422792c30652166c2b9803902d222440a28bef0ac614ac1239297045a3d920b4c4871022113c96184d50b6e166c2b9803926e609040b49109205201241838111048e471494b81f70d0e0dbc7b68e4f0a124c1a0fbc1691ee207dc729432989aa166c02f8573091e00e41528bc70ce24a1c12691db100a200c46393650f0e1884088812b1fe617dc13e8563090e012c1398329060a0e740568e4e865330441c48e52858f121c408859b065247e474f83290ae6123c5e38671250e09348ed88051006231c3c386211fe617dc13e8ead06da3aa210ec32900723a3c16384871022166c2b98f1f112240a4790824706924a5c10e42c7978e19c48ed821d80962f7c79690991e51069e07c8099035208740d34285890e276488493f300b5087624380b10ae6123c2278811050a4b0c10e82c71bc222440b48de31b6a07de39382eb03ed0b1e26a859b0ae600e43388ba5250e09344029365025636d46f18b7d0711087622792c309aa123c10e91f91bc108762b99287100a1f2c5978dc0834f02c42b982851ba903e604c80b1035200e407c81a7043a009c163838107363d9a1a3c34708ca4c021cdc349091e095c14b866b1eb609045fb8f771ef6115c1c1c93f052243ba14bc7270ae64bec40287cb118e0a5a1c0c3971eb50b1e05882c701f1087679190570ae600d421c802524ce4bc495488051006056c3e587ed25620e041c18241072e3c8476f80cf1032115c3dd821d130d0e0e71b921f1e6d0e06748947f1c25069e0588573091e00e45e38671174a4a1c8ed88030f0e47947f9815b04fa069c01383811eee3d9c0a2925910c22fdc7bd835b0006003403e8e8b0dfa4df21c0c0b1058f415c75142bd89f64a920d3cf2320ae009474781a71c6903e607c82c705790d1e0a0807922fa25e2163c027058e0cee0138de4858f27647ad42bd895e0af44c280251b6651fc6eb42bd9bb6276479840f981f2093401382bd058e37942b9848f250e20343d9880b115e) (ReplayFast.packedGroup 6 0x21e11d9267101a1ecc40187ed100a1f2c0128dbf08722e2c5c48b850ae6123c0988cf907d6056c0d980bf014a115ca1891fb005600b4043843102c2371c7c88521165e058c2c7853f0e42135a0b0c14127c2439c52d83d5066104069b480392272024c05ec25f03e9024e25780ab1ef100ee03280b1007200ec04980bd0202343c2b98d7d178e4b4440288030f961e1c7f9827d02c235bc11985bb089e10ac26a8edf1ae209741694161978e35bc2b992d110061e1c8f2815b1fe619ac82b8c67062634e459580170ca2348c96393b31ae2244439389ed13f21d8c4fd41019a1e04042b992d110061e1c8f2815b100a136c28c90571a720584a4693f71ae505862b992d10cd6201446387cb1ae635c476f841f02c1040682b857316da2dcc5b88d991a9210e4012926725e24aa469988051006056c0b28dab00f21f2c3f693b30a524ac4a4684f30036363c63b8edf069608ec26a851f09a6135c22b80e50332162c96f928b06be1b1a069c16107fa3b7a05ec0b126d202f42b9905703a24b444028803101a136c3c387b30a323fcc8f2827d02b6034c08081ed0476236c12f912905a204441f4839283db334400b8e488203487475140d38ae64b44401878723ca056c7f9827d100a136c28c8bc720ae009400d81ed047604040698e44820308ec90e8e9f04be040489441ed993e487414841d1817a3dec0128e5324ce200c3c38ff304fa15cc978815b08724aa482b81d1047607b4113825f225227ac080cbdb05aa1f842f18100844f3aec90f8fac83db415c0e8848f174a3dc40e78eac83a307446798ec9087a447c954815b1f9614a400b921d1cd907462b98439004a4bc4954815b003632ac64d921f1a09034e12f9472817b123c01c8ded144602f411d80d304be07440f6822d1b8907b612f8025045a36ba0e8c25f13d63702069cde5004a36d40698de0839f0504134949e81a7123c5118ba51bc609a40a6890510fe3bf44d88b7d1b82119406981cf034f279419840bd891e288c05e8de5091e15cc968880d0f6620143f587cb144600946da84390ae6006c63c8141246a119490e815b022e32040988edf04ca06ba08bc23505c102f624780bd174a37bc00d8c7e817b02f46418df9002e2f6c6dd40bd804a02f46d78db901eb051477f40bd97b6006c640409380760194049811700ca00ec0498d7b00ca00ec04980b10b6a03d40d3823b1afa07441308693017907465e38d6e834f16d40d38bc703a20984349823524320b541eb88bf05450746634801b1afd069e0f68d9881eb344c0128d0900364ed462e40bda64e089c0e885d70bdd024e9b480bd016240ac07a81a71f92024c70041a7891e10e4012926710061e1c3f68deb241a447c9548ff3273e3b640ad8e7d0c9a46ec90e40bd817a02c4247902b01ea00fc0d38e01178e3e7412f918d1d8e08b61cb82b8834f10e401281a704be0e149068eab13d639420d3c025087215cc6f58bc725e2483475c92771cb900fe2b98c8719e24bc421c802502b600fc90f8c9881eb0e2c70740bd8a8a02c421e801b002e40ac048c33d1c0100ee032848f016200ec05e857301ea0b340d3822d25a220143e58d790b76319c2278091051108b62b98dab18ee16ec28d844f13b202442158d891a66135409586d8834f0b34247843d002e0c5c33585f927f2542469740f580ca00ec05e80f5022f22746bd41079b5a069c63b40f580ca00ec05e810701ea35ca083c0650076032c05ec0b1017a4da430684af045a045c083927519a1045e25782c904de183424784af01563e7c08b80c904d20e5476442c99f9644f4682422d8c1a12bc4538805018a17e408392791eed031600d8f7a817b4da4062822d095e40ac05e927519e108b6257822d020e3de2116c48f0162229c00b88050f9615cc136917b0b6a044411682c923321c74347857c8593006c76281411cd1031625780c5205602f47e640c5803640ac7e6403b816215cc01d8065018a123c1668d7d14464b444058831059202c425784c70cd616ec25582ed089e2044014823b0856011c23285011a72062c5bc856904fa4fba176c4ab05d90246026802901210b262478a23095e131c2558017064e349468e8ba503163a5c6938d5505924c0a193c4af098e35bc5d28d7125b634e218bc5bb002e541469942cd8c1a12bc16681071ae50b366cc86bf03db006c63b403b80ca03140f682cd016215cc02681d5095e16ec18b8dad18ea12cc22780290476361c215804701222e0426a80bf1a622014406812b0f961e4c3d981b30a7a150c045851f00750c5e2b984ab091e12bc8ef9163228e31dc21b84d50966481c40287cb165e0bb65dc8c60859b07b403280c5002e16ec44e95051a6107b603280c5019635cc03280c501eb0094691829518cd032e00d8d72818b02c406280cb090e03d40f684af096609be4ec8cda83db123c30684af015612ac0f68a23043a474c668421d8072328c5db940a83db12ac01c8cf31882502a07ac0cb090e0314306848f016212bc2b988a7100a1f2c00b80f5174a0d2c29081ed0966006c73693671d9107b60558e5726ce3ac207ac48701ea005c25784b3003639b4a028fb481eb10f424788a710061fb421884f3002e121c30684af015603d47368a2305da386a07ac60d095e02ac453880701ea20143e58573087a121c9b381ed17e6))) (q (q (ReplayFast.packedGroup 6 0x219c7bb915b1d46038403c8c4f1ff245d42729448807747a401d860d095e3d6c0558de080770144004814723d22c4c02080df087210f401d8b2d22c248b206fd1e90c1a12bc06f810198fa02ac66840dfa3d2006400d8f2300a2002402086710036123c25b8805028e47a458988c70f9619c43068147095e2fdc6f280df045248b40bf8f771d7e324417b856d03a2028c26a80c081bf12a40a38bf71bca48b40c080de818b26cc9b640c18e4e516c41240a589520292020c05100120304020903309123e32020c0c1018a01440048147008245e4049d0d919b1010606080510012051c8f480412066037402b8489048e024c21b8439277a01247ce80f91c01024e0288009206612248f480c10126040408982071ec5044e81984891bd504067ce89c11c01024e2448092808347a406080c5095e01046788ce30156081c64340c18202014400480c1018a51aa080c0c10c1a03140288009028e123c25791e91626044c080843919e6449c7cf8e0300ae3e3c123821511b61f02089c0ab206633cc620846127aa4774121822f227d04060608ded1eca01440048147018203142478671096e202c40188af0f0e47940ad8cdb01ba015c0e1824707d20b0410a8f8e818303140288009028e19ac8f481012166501402b8247022621342b38f3b10164f249b192d125aa10dc2b594590182328c0bc8cee822717e4335944d0c461c9c79085a11ecd040606291e900a200240a3848f095e040421b84390366058498893bd1946337c29080e1022649bc17e41b3828e3d6c2fc848f11121e243c388c710064a1c0e0944f048e015a0b0c4391bc904068f4866b0c1a01440048147095e4d8c0f1880b115e057408093110156328c02b8eb127aa444c123914082bb06740544101a3d20404084cde5004e3752080cde126c6201446381e30cd6466c63e823b039d03e610a81d2818b0144004814701f247a40808057048e031402880090cd643aca2b4101808203e48f480c5087a01440048147095e19ac08093110156015c123945703c61c9c75e801919223c8a080c43d00a200240ce80e10152040400d8dee820310f40f19363100a231c2fc866b0032209400d8ddb1b8a4fa46fc40f98082014400481470cfa47a407c81012622024ca028f6f08163aac7c581250ada161c4b7410180a20024080810921660064795410980363e72080c43d2566200c3c388890036380207ccf8d008301444df8008807710e421e8c828013019401d8041001200e411d85bb089e50ac178403fa3be09dc4e24009808202c4032803b001200fa065c26b274900fe01f92671ae5032621c8d72807f00fc401878723ca056ca4c8bc5019210e469f8be51b29032601f88030f0e123c97694990fda08ec2b992b108ae01244e689870a1227547d989ca807f032401f89d91a1d00fe01f8d0e819302f468d86bf1b2d02f633d823b27310106032803b0012010463380650076002400b8d232a12019203fc01b1a2501060658c66807f183425780ab1ae5002624780b1001203249b480090d0e02c4020803f246a01fc0a081ed00360a4203fd0571d46006c64f403f88c2119c01f8cd1087a281c453403f88ce118421c8a0724cd0026058803f0082002405e407da4b221841ae807e8013451482b800900fa1e1c40192671eb501f6a4c91e502b63d6c7b08e9f004a14a490e8e44801308ec8a290570ae6123c01c8671174a4a1c8ed88030f0e1fb47f991e504fa056c00484391d462fdc7bb8f670a520514085810906b6000c00686fd00f900268ed823b228a16ac01c92b1273e13cc2e280f9001200947518bf71eee3d9c254852904d205142b4810b02121c5403fc07f0b724592004c23b00722e547238e151c9e2dec0a284a908ce4964430866708ae0f84001800d001247ea07cd2a502023a845d78ea904d20be40a6890509524b644d884672202199a05ed369091e089c5d280bd19a2333c5ed8290817b005c00d8e4917b63d9a020c48f016200e402080bd0193214c233846122520444119825f0ae61a1c0b082db251e0fa40649025200a02fc21b80f903650326002802b0dde07ba05ed369017a379400d8c7c80834da4058803f019210dc21c950b0ae6123c11d8ecd1bde19c40209286819302c401f81f5019219c47ad84af227a3782064c23b091e481c06480419eb620143e585730c1a123c5d2815d023214847c8853f0c2a379440687b3101622bc256804082bb379401a84af095a087407a81d0819312bc89e8de1004a12bc89e848f174a03240e78db48193123c90388030fda20143d287cb0ae604649c58f91165e03242fd85fd086610c496586ed02ba135a0e7cde3039e37020fac0b1007e08b40fa860d095e07b401280ab1b6908b62478ba5044f333400d8f5a83eb18342578bdb03a33d9c0558de282cb115c87740878cd2002a01fd369227202c4043803f02ca10e489c8f78833314a4a3e4165847644e42479207223e4834401815b0f0e1fb47f9939f04fa1714755810102c739440128f7882c308ec12f868705a9040690e81cf27c211b423b89110ccd00fe01f8091887210f4678403f80be4aa4048803f1a05024600d801701210296293860b0605021e9b48101016200e42b991391c0200949338dbf100a1f2c00d8c87047602947b78087070d02960a682f9039e3bf4a2e83411b8d) (ReplayFast.packedGroup 6 0x17143c3915b23ca35a40ad88668083005c00a800d0032348201dc13d225100360288009001a4764020808f0075024e0128f5a811f00940b0403b8076392400d8c8c8083003485d8437019d0036028800d001210e421e843700760104080914910ae4b0c04980970dc645244b490d9060e32340478cbd02f6256c39c84110d361c24a17408f997a333c39382eb136e327c39c809b08221a6c3a2942e8083023c0208051001a002421c84372a16420c6f2408f8082014400680090872023ca8580d701323e7206bc67d087210dc01d8f7901be122402d82471f1e08540e980ff186e03ac7bb8b3717ee3dec2bd84a901ae19ec62b87530cc503fe6248ea2811f0104028800d001210e421e8437011e03fc51d8c1513e63e3c06b80eb040a00ac08ed1250252440c0c1942081ff01440068009011e010421c843701fe052c01d80eb13e63e3c88d82050056090c7248bf517ee0cc40bb83f91d46073461b857b1eed03fe01d800d087201440048041011e392407f860d1f1e4b84791827328ce3d9a07fc0f101fd023e0478041801a10dc42b80510012025c8fb9028801b033c006811d00820144004931106750476020805100124c44067800d0076376c0128db2819f01040288969001100360288009001a033c00c8027008204f48848101a1b23342067c041027a003488480cf0202009409e910921b2330a080c03b21b2322a067c01b1e45003600680190076005c71a400d808200344b480cf007638dc0128f30819f009c7ad400d801a25a4020400d819e123c33884b710061fb49cf85c50f0e47940ad923d04fa010401d800d1e46009471a400d9302183409e802719a22fdc4ab805708ca43a413981730216000c006835b1d16084c30940cf808225a406784890076058a067c9570081026e6678cd7023a1be2020c0510012010406792e3271205fc04d803b1c2a3a3c0808ea08137436404d81c282f71654640409b80764b8c9c4809b002e32f40808cce8137078c884811100a20a2c01d804b1ca62e540bd8db50136426472741c3a5c64e247b7803b1ca20404795404180a200240208ea3019e05fc02081c303a20a941c78f7917ee37940f1817b1ef5074661b8f791eee078c6738f7a82ff473c067c0cf02fe0104028800923b207420f3d029089a3e540f4885683a34da40b041cf81b220da0b0c01719a103ee2b980b0819f01040288009019e03ec0a98f5a82030bac08040fb819e010404c40cf819e0144004804102c2054c07d41018896079c96140fb81f63c8c2578019020105860678041229a0144004808f01f71aec6f240cf80a2002402080cf01f6054c75140fb819e01040b091df1d45033e0bf80cf01f506ce81480971e05033e8a68c37135606cc08f8c370a4226ac24780ce8367012c33e8f8d1f16302c84c41098f0e1fb47f9939f04fe163c2e587dd0c0103ee0bf804101f630dc4d58b371ef619ec08440fb823e30dc29089ab091e3de4067c671096e48f4402880304fe0a043e587a51f221fb489180fb0bfa17ec9cf92b10b96210c42487d710360d54067927082ff06cc0bf41c3807639220d9c03b00824da4724417f80a20024020817f036600ec0a98e48836700ec8ef8e4882ff00ec64680191c6905868a6808e82a7025c9b940dfa29a392204dc2b526d90106028804100110246244938102a640ba020c0250036010401d91d91919023e1a18041aa1a00ee028800900761a048198489008210e47bc404180a2002481984890d0200ec7bc80510012023c819846708c200ec0208147012240cc24484af0d023e3c11d802706fd024606e867d01be200c9e492550cd215ac947800b039a0f6c22b80d6811f00ec0288009028e026c8bc868101220144004803b01361a040a391792166023c67880191e8d023e00d8051001200ec33e809b00821a1c819846708c24a3c0bd814722f2321c0478a371a05026e0b0809a811f051c93482ad011e32a40ad807921d1058601d8439087a05fc21e84390912463c668409b813601040288009028e05840d986030cf6006c0e1880326da0abc66b41c38f0e45a48f2846d0952056c7fc8cd7055a327a0d9c161007650620b0c04102c244e41a191ef02c105fe8f48cf082c300ec8f48f78813700ec0288009028e12bc04d92690156006c643409b807601440048681137e3de201dc051001200ec86c809a81bf03740b0409b81be014400481470076015c819804102fe037424784371df2446c04d83b107463c2c0e6815b0ad647943c38803097219a43bd417f88ce118406e848f02fe06cc40181618f0e1fb48b491e51fe64e7c982815b04fa1714001802b005a070c33392530135037e06f80510012058401d41b3896a15ac936417f81ba115c77c41618c1a12bc055802723b2375206fc051001200ec0208681028e08846f28bf722e6090c9ea403b80820144004803b0d0e42cc819868108c2119c06f950b2066119c2308681216645a4401936d0436042651b8f7681bf0a941c78687251e05ec084403ba3d2542c01d80510012051c8f48b130082037c11341138812507a06fc671247a09fc06f8cd1091e12dc40187ed273e1bb42e292b10f0e47940ad88050fd62c844338cd7055a4fe427a8c9f0b3e03849e18c4e81bf19c400d8019091e12dc40187ed273e17143c391e502b6051c7918bf70b56)) (q (ReplayFast.packedGroup 6 0x57415985f9013640fc6898d7f0476222407580b9033e1e248fd8d8b1b2a3e449c18d3e813704f421e8437013601042dd823b2856273c215842908ca118400680eb09c6441c59c802b2182440c27e92e91592437a0aec00d008219f45b58d871a36365c63a866f111216ec11d88110f0e1184232880325aa36a497489c6827b0034085813d02e205746884171a6c6200c3c3800d1112343a09ec00d1b0e26ac68d410b801a042c21b843d2106319a085c00d095e02ac6b99155008216ec083936310061fb42fc800d0566123c21884f30216078c69d8175089610a40cf8461027a3612085c10726c6200c3f6848f008210c427985bb021612ac0c0813c8217003408382b30bf2042c0cf8b648217003408382b30082319c59585c50b76112c375842908ca119c2cc9363100a231c2fc82b303c6466c0cf8b671a8a3db48998175027e0d74085413d889615ec2b08428820f00346bd40c9819204f207ec01b020d03260648693008209842da8170819303f4064843d001a07b40f7800d00fd03260f6804101920ac404d40c9801a032400681c303df26ac6b741ed913a01020f4d21b1a1103f607e801b0082227408340fd8162026c07e804083a7121440841d1891e1e243f7880527c906a62c3921081130d5c8f24041801a01040448d5c82a310f42478b2b10ee200c3c387ed1fe64794218864d0a921534904404180320102032c2a5071e102a020c0410112019400690d918cd022601080150082007c0e88f2302a202240d4844b0276074c00e81e9039715e451f4089803e01040e880891e4505460f68089033a00e40978573034a054458f8c9d003a322ca82807b0b3616dc2d486c7184e2f446604151834a090400e815101a209042258e3501ca47ec8488f2102863a3a0a8c19d0072123c3be877f0f0e1fb440291e525f6056c33481ca811307b40ce8039095e00740a88b1f18f6322c24c84ab231e541403d8ccb08ce16dc2d486c70d0e0a4c04441ed83da3ca49548437027507b60a88cbc83d3322c8ef8e4083a7331c8ef8f5483a3010400f80b1002a518a0e5d13521f2112ca4193970af216a41b0850f0e8a44ca07fc93f0af20c72044c74f0cc50106020808901fd010601380408387003468741c18156346a044c021008301040448108833f49e49dc40898082007c78f40418112007c791808900823cb40e0866f091e067c05881a923be0ba49bc419f802a067c8ef801d054e39020e0c2530cde123c0d081c122aa005415394e88383058400a82530cde123c63d9379060200741538db282c3094c247888905061e241de877f118e4a1c0298537289d02e62fc866f001a123c689888901720a0c0e9878f0b36085441882dd0ca502260448107801a35ca044c08901fe0064032800d01f34554633408981fe01040b080ff00820034044800d01f2006462e40f9889619f40068107135610f463a8b1526be12142d984e30b4e1a3c12380f90be9041e0068019020d05860068d0f091e0934338813d0bf2404c3c48787118e200c31181c1170104f60068d7c80830584020813c82ff0054668408f895a180c33d928f03962192020c04102c2023c0bf801f23be19f46ef820b003a3902047c04102c205fc00f867d08961a0c00a808f199106a600a819f803a33248f78c8a82ff05fc0cf8bed0352082c00e801f1c6d06a60cf801d05de36da0cfc01f002a32fa0bfc17f003e19c4129848f033e06869bc80b0833f4554177801d1b6505fe00f946e82f70604a0f943524060314207840109f625620b0c065008200340b08d131ac62d645ad817b003231b20bdd17304863e3a0b9d1df22aa346a0b0c065001a03fc00c809b22aa343a07fc00d1ab9031634180fe8083058406280411eb6007400f82ef1c6d058602080c5027a05848ef801d003e0bbc7204163a22e27a20b0c48f04a619c49bc80b1003a007c1538e34827b007c791413b825e0b12062c0c5021104a607590d0821300346b74101a7fe10d2062c041020200346b98089a3be35ea033c56d0a36123c25a80c5100a200c3e587870fda019c9cf92b104fe04242c784f50d461c0c2e5853b0a7e210c83e808909c1040603281010ce20034247812908ce182c6b98b4f16a2468a094cd5d049a04a413e80670f821e3c10a88af057e0fa409d941f1b2904ee34191350cb650ba094c68313d235e2080c671001a357412686830ada1834006858703ed035e232852521c62042047cb1f198612142d9836b26bd010604780990081033e13d94b08133007c65e4041811e01040068c75001a31b4301867b0131023e00a8041001a00646b1808f0cd200346b5860301330684246408f887a003400c8d6b1ac619ec0cf40418132010404780cf01ad03fe268847713d1033e04c8041011e0444306848f04a619c4029877f100a4a1c2b980b1001a1a0c4ce827b07520ed43bd408f801a01946348671011e033c0a48c5e819f003409f8c61186e044c639408f98d23194126860d04f61efa020c015001a06a4032808f0276010204cc09919a200540068352813318340068099019e02c400480ff197e04bc12c827512c103fe24780df84a619c49bc40cf854e026c06780d7803e32fa067c671003e322c09a868312e9026e0068c66813302640ce80150011026602082a70161023e0068671247e006459588031a6e) (q (ReplayFast.packedGroup 6 0x40e2051c4ed0145070e41982990cc503260648f6a83831b7c82e4137827204dc69640c9827203220cfc71906c505c60618c4682df05c48a6816e82e3011c0b88cd3008e006c7b9417782824d5a0bad1df1f2d05ce361806e82e3011c792804723be009c7b9416f808e3c9400f80471ae9058624a8a0b1d650576095882882a315b428d90ab25a904f600e8e58826711342718642825b03ac937412982de448a092c17d0579042e092908c82131334278400d89360032062c01f003a38f2023c04722720312064c1251a85011e02391ef0012536c79340c581920312083c16b146504065d08b9f0d8d032602391ef0042032207ec18310bd03460048f5e819300247ba4047808e007406440cb893600248c68ea6818b00246bb4047808e032c00480c481970094064c0091c99011e02380091ace009c2028d92818b45347ba4047801244e469680470173005c6384047801244e469691df004a364a006c15f0445002600480150019010611a85f4801b01040239509001a51e4004404780120054023800d19a1019e07093e8801b010405c9509018a019c004812f018a0104119845728ee123c0208009001a031401082a506e602e406494310466276422b80cb005600b4072859b14e2014c865877d0f0e3fcca4c827d0ae62dd4068872713b63ed4a0f8f6c81a34de433494832751032e6fc825b0ae61c9c9ca8b74819302e4062804104660974a4040b98082031405c823329e102e606280670012007406480b9001200340628021008208cc72f825b025a0344099877d1c361e1c8f2949902b639a429484d10d364e5c0658e6c81930104062823329e2032205cc041018a097411980b901f3113c2dd83d281d3007472440c9818a002401089d91bc9031602093b5018902a622684eb212202a444a81eb23f5031600480c9026a010411d80c5089e16eca1580e917da03240048123027204bc70b8f59016208ec075809b23f605da074c0c9001204d406280e90082002400681610b7608ec22792a31ca503a602080c5019200242dd881108ca08ec227811101d24554075910723f62ce40918139218236bc9408db881d304bc05840c98192505c00440df81d61452064c0c501be123c004800d0192094c029877d0efe201402085bb086e08ec943856b0fda03ac94a84f30201037e2478009001a094c029877f100a03ec94340138026175a065c59b2195031602380c5001204d472440c580120084065800d0012037c0b080211ef6037c006800904a6014c3be8787091e1dfc40292870ae602c48f2815b1fe609f40748437008203ac883802b22064494062942081bf002407c84370872037c841801d1b75037e07c8439001a002424780b101be032a07cc00d01d3123c00480c90042032e00e8e56819319c412986a6814f16ec10c4067a1b202c2006c04100ce16eca828009001a00747284067801a011c7bc400d808200341308233293a0322006c0a70192019c0048041047616d406580e90872003421c8f5b087200240208f67049e0a540298ffd1bc903a6020800901d2011c00640e9808216d411d80cb0012123c0238f5b0cde021c353400d825e048c09c80b11d4600347b340c980820b8c05cc0b9003a002205cc0471c91019e03380a701723e3205ec23b29d902e603380410476113c10840a989d6039405140a785c6010204ed14709de139c8b884850b7e0ce204dc23b08ae03ac883928b005a100c1798a0080cf011c7bc804700ce3dea043c24f1ecd01fe2da823b2735019e05e8040808f0084004400d81ba4fa2004c00d033a0022006c04700ce026c058800d19ce35e2023c00d008e01fc68740478136019c3458047087a0744058800d26da49e440185f70f0e45a48f2915b08da056c69c90fd29ed01fe03382a5071e010404d80b100e23a2434584110b0e51445f582311145019e03380fd008d019e03f80470082106c44e85bb08961bac21484e309d20424233846508c2026c02085ab087a019c33882c680cf026c31f80b1001a19f40338b6b0d8e36a43a7857b010e0272023c09b008202c40068b4f18ce2d4411d80eb08ae011c015808f88ae03ac4c481292842440a03fc00d1a1e01fc306800d095e02ac6b980a7008216eca82800d29ed01fe0538041001a023c68d889d00fd023e053843d013602c4020800d095e02a405c809b008212b4114843d0162003400b80c926da19f40478d788193026c33d8603251e19f421e80410b5602c4006848f10061fb421984310b8a13cc49e881301b2006c69492410e86418205cc1c11b2d02a633e85ab113a16ec22586eb08522daca8284d52266119469880b91b5220d4088811f026e351c7b7835d27ad029e0068d0f01360104058800d095e02a430680f9014d02e62bd874f226d02a604d84ad0162010400684af0cfa02a405386030cf64a3c0748c66815322740b98c74814f02ac5ac8b5b01d231b204dc00d1afa02c4064809b054a0e3c09e81070cd602c400690d90172029c0ae810b02e202c400680a903c6344c685802503d1042e006815100fd02e605890d9008208d4006810b008216ec225866b017205720b8c00d015234620aec00d0152317209ec107001a102c6bc85f90cd6067a085c43d18cd02e69ff8b2a8137032404d80b0814f12bc053409b82160104006848f095e04f421b843d0872) (ReplayFast.packedGroup 6 0x58c62b829906420c64101910e82c7058c0db8e1c818f28bc4fe80c70ae9028e17d80a2842700246d0400183b6477c0ed80470002161c0758457224a037c35786df02760aa205dcf99111237fa000c0bb000247ca102d1fd00a5077e8e192c883b70014068414b80123d72096c14b025907161098f5e837b00246c0419b84f64a644ce40779ff2279403b819a806728540de400d86460c84019830e800b003400280b8837304ec00740b381d6161c8b081c5039a100486f910f03be02cc11b400d9f0e001600681b9000a08620dcc00d0372002400d8cd28373003412181b90156476433880b10012476c6f341b9801a06d600480271e490036002800d1ee906ae1139012801b3e9c0028f75001a3df205ec78900d1003612180ab017a4a240068de882e7039443f400d892e146c06081731ed63bc42b7816b23061e243c687cb105e4f9c2a98665001a3934a508ea682e700dc778413b8eea0f6c3b540bd817a012c05dc58701d6115c4c4929528ca133405d40bd800a02f40b9813b0342002400a8cec82e702f40028243027605cc0d0c0091b2105ce338849104a600242b6851b25aa4de400e801f00da20140588e651e863ec43bf80dd05f248c402981231d8104ee05e802101e503061138888817b35dc01080051ee902a68a28152800b02a400280b980123e02054c0a9000a090c05c80b10ce24b4c40288c70f9615c401c80d3229653d40048f6925a620143e580090ae213540a88b2f02562fec75283891c9502e61218005015215b43388491250e201446387cb017200247b48491250e201446380090ce2052c2b182472296166c94b86271f061c7420482aa817350041fe80c081530014079800504a602a433880bd048502a61218005017202a407941098012392a054c00904a612448aa856d003e4a1c4028803003a1dfc3c38053022202a46ee8e3b22b613ac9c68e94815300240548e4a8173001405c80f3801235d205cc0050172090c1298671017b12440d040b9800a0a9c0048d750012005400e8c92800b00147c3406d8272407c0ed403782d62082002c03726d2001401b8cd5089606b400c80171c7900de01b82a7000a5364638801d192900de002841b0486112c01b81d50b761baca8284d500da02f42b780b90a36094c30d86111b36125c22f40b98a3615bc079801d017103ce69683bf061901b626a89d313de27d431e86cd10e220fc3f985a5088611042fd9361103e00546ab832d1a5900de2258005048601b427484e309d600dc0b9813b0bd617d437985d50ba206e41228315069a1b1c3a1838d0e5a1c3c7b5827b02b22694108403780da13ac27180050896106c01b8d57003a38ba01bc24302e604ec12e856f0d4203cc02680710b2609d405d89931332267c4cb8509085e25544cd83450bba42144bf8871006e4d62036c44b0856090c002825d0896106c03681090276463c233846908c2020c225841b048609d44c98995133e06ac80d8592835718d4367887110d61fcc83e844109c2132427a80bb132d04ee336826b1b4d0426041899d13be27d413d836911ea26d417a81b5075e04244fb406d80da02f665b80151aad01b60b9866d04ba090c03681ab017a04ec6bb41ab80e209d44c9899f132a18d4438886b0fe61f24221820512fe09140d5834d26ed081610b94ea83574c6c122898d06a208144aa417384ba08a2079c0bd027609fa05ecd17002a3212036cd01002a369a002c0bd00da113c961804b13e6138c075800504dd01b605e8243035619b422792c309aa06b40368de91de23954726406da28a03cc014915701b601b4256828502e501b662a806c835702f4121844f0a3606ac6f481ad1de2393409582c48357113c0d692c310ae4514243804b0052442402d8ecd22ae0444123822f01b6142446987271ed6051405ac0b50b260cba036c4872346113c96180291d9a455c11791b50a1201b413040bd817a06aa135c2530cda09ac9868f18835706ac6bb427f858a04ac69641ab83560394062426b8f0240743be8f190c1e3f4a0d5c26b035509be05d910284d709fc4c441ab8356541406241ab889e09ac02481ab0cda090c2ee826f04ff13ac062426f889e010c015800128ca109c289846108ce13cc37a80bb0d8a3abc4098f190aa23832135c02922ad06ae22781ab0b765042132d085110a18d41a2808a84c31d1c3b941ab84ba113c01a841b0356110c13a8aca83571fd4439825d133a27d431e90850dee221436589ef066626d40d589f684bb09341298d6684b304747574243845a3e1211ac59b049a4a5a116c0091efd08a613a899c844f1e441db421d8e7240dc2e0842c83a73d3400f8da0826704cc2de81d284370024669421980123dca109c0091f2d042629c897481bf145c08480de842325944b3837112c103460688f5c833f067c81c804f060507de2bc8ce883eb13e40fa404783ee011a0e8c36703a1003608c800c81af149c06b403fa28a00fa0fac4ab03e9070637881c081f308ec07c40a981ca02a2053c23b014d02764c8809c84171a3c497420781b650920b7c32102dd081636d8a4482df0cac1e5404782de44e40238df51ee507de44e816e83eb060487d41ef81623c3a0f6c57b226d07ae200840f01d64a2a0f4cf691eba093c6ba40bb817613f20f1c9a1131a0dd44c74137826e3daa0e8c9112642))))) (q (q (q (ReplayFast.packedGroup 6 0x4942578359007e11341208687201a52e4a41802d005603bc8da828d07fe0b6201fc12523be002401f84af024a029c4ec800101f602c47d28fd90ce202740218da0813b19c412981c2807f002409291df007d010e2438029089e20440228043258614242f289e6807f106c09280a713b203e404e8493095e0004058803f03d24de405a403f824a029c4ec809d005240a401f8272816b12bc0928001016236046c68ba51b3d027600480a7024a02d420d89d901f2071c00f801d0139071e24984af024a276400080b126f23b947c040a9895e049400080b126f2007405482531ce503e6337866b01f23e8a05ac0b51aea121c97c8f24816b02d49c08d74816b029c0ea8125005201342278d75050a3b3449d88572586010c28480db045e02d20bacf5d1ed20a0c98440f9824a19bc0ba40a7824a477c053409d9c963c945fd809c814f029c06fc0b1095e0494069d0d9000102e60048f6901be35d2053c0091f060024053857301723e8c70389a9170102e600480a70ae602e40698df1090e00240929145102208d46ee40f19ed22dec75240d38ae619ac9688805118e1f2c0698bc5090e19ac0048125228a20442cd9297048e158c07c814501e23cfa07cc161049a3a5205cc66b0926002405380b91be24dec68a40b9814e15cc96888030cd617e424981c710f6002409280f90172091c0e18d9c838f15cc968866b092600240e39379003e3cbc79941c7801226a46c040b9889e16ec8cf938f08521404230850919d5029e09180a70cd602e2053c0a7092615cc25c8805118e00240929029048e121c408859b289a3e02053c1c70b76124c004812501e600749bc8247257e029c17c8e4a838f124c00481cd038e35920e6d05326f1071e00f8d7483874c343bf88050ae612e422c845b261a04bc90b41bd84a22e94098833683731bac2d59132836f007c79241b3854a12bc3348004833f000c8c488608337011c7c141918d0e3f8a092c125043504ce2b98132815b012c0a0930100ae1194056418380123c920b6c6f102d905f60a380e10351049600d812481171e64045413b87ba04ea096d3830259058e22590e308490526257866903b50496092821a827b1e949654007a2de001a092c125043104ee1b18717033d04e67dd861e82674b448548ede825b14a474b891103d9049600a800900323c949b48d74824700247c1406d84b601b207fc6870af23feca0f80ff296210344af411d97f63c1a084c04718963c1c7ea40eb80123ec206fc5f90cd641e206ed1bd1b863eda067c4570d1e4e6c856862f06320c94209877480e719b45da828310aa1f1c03940cd8d06076a048c3d507b24eca046c4ab0052013424491d303223f048178091053642544318209011902ee2948bd2816706f46c140a9801204f2051c2871769026e10c8f7480b300246f34001800201644f9802b1f1e08bc22b80eb0b0e1cdc12c408f85063e0a007c4951a290006007800103ce06ca000c001001e023c24490330175023e000800f015202ea007c001011e026c306867d001e113424284290b5a190c2c080eb0e6e44cc3a2872b0ed5003e00080bb01d600042c0808f0136183433e812500f6115c39b81230e564194007874d080250ba04dc08f01e6023c04d801d0211026e153809b011e00246c080211f2d026e00081630166000406e8581029210240e3818302fa514411080a301363a2c22b85908167037404780cd01663dba066c0010b02037404780cd0012367c127845722ce033a066c08f01ba02ce3389167033502a62c080dd028e073420480b2811f023c00080a9091240cc8ef80ba8153023c054808f025a023c00080b3017703ac2c084571312081c39b80df0d6a1b7c09140b381d6160402589c92066051c8528057016609ca047cf5f000202ec04791df0b022d8c5b080eb019a049403d8457131213b4091872b20ca1b1c2f5800f0ba60472091c4570ef604ec74581ea819b03ac2c08b6316c2115c103813901bd02ee05d808f0002033408885810e6a10243e681f90ee21d1409980cd0b021024088812302f24202091c123038502ee05d820b011d02ee0478001017606dc17180c4836f03ac2c08457040e1cdc06f86b502731cc42d881b881773dac127808f232600040478047217200848a780ba826f1cec32a40cd8192486c09b40bb9f8e02ec7df408f811e00042bd80eb17fe03346c18c190272102422b8989040e4a54a17877b287213e439981c11d16003c04d85a90b2104e67b5813903a1033600090b9011e15ec0758545033a00d40db836908120a747c48647019a19b47c340cd95ba2b644ff8575067e20e406687e5062106de04780011aee3dac09c801d036d07467d58fa903a2007472d41d1a09242e46f9921b1d6a14843c283b6836f093c85c81b7049e3f7c73d87272436014c76b87810a4240744d385408387008476141b780a61df43c387830ace2ed470588891fa1023e0008113011d031e23b81f71d6d023e00090e1011e020c0ab808f000215ec254874921c2074413b8f6b010604dc70e840f0ed6232c108408f9c9a00042bd831d024a031c5f6808e82c715ec51f40c7800201ec2bd831d095203ac85c8749018e10240a490810442028c0c18eb70385031e000921b0af603ac2a2819d006a03247b5827702c6031c4f887c282c715ec18e80eb2172) (ReplayFast.packedGroup 6 0x41c0e1426b8042026a134c29d12f909860b5812284bb057c08740c98366005c084400980120322062c0090189096600493ce8203002408042518012191a127c009077d04860048120848b00241bb423780124ca211ac009218508b60048fde8453002459a422780122ef2110c0091ed5086e0048da484330024621421780123c62109c00917fd08460048c70841b00246ab42098012350a103c00918a907e60048bd683ef002467f41ed80123d420f5c0091fa107a60048f8683cf00247ed41d380123c5a0e8c0091cf107360048c18838f00246d141c380123c520dec00919f906de0048f08836b002473341b3801239320d0c0091ced067e0048e7a8337002464a4183801234b20bac0091c5d05ce0048e5a82cb00247e3416180123f720aec009180505460048ec28297002470f414980123a9a09cc0091da904ce0048ed6824b00245dd412380123b4a08ec009194d043e0048eca8213002466a40ff80122ff207dc0091ef903e60048ef081e700246f440f180123e22077c009180103ae0048fd281bf00247e740d7801239ba05fc00919e902e60048d9a8163002462240a9801232da053c00919c102760048f4e8127002479a408f80123312046c0091dc501fe0048f2680b3002471e40578012359a021c0091ea500fe34f9352801f35dc004c00f095e011c09180430042010c0048125007e007400f8e65276a3d0a021c4af024a003c07991cf0002122422b8047008619bc004805900fe40bc8ea808d270204440478e4b001200fc02b8f72811f00247388f4901623db2021c125001e03cc8e7804323aa391400780f3239e00fc0494043801e03cc8e780431bc10166021805880ff40ac0074043824a010c03f800e80af13740a8404380860024257819b001d010e021866f0296015c054404380860024257800f008e023c02881d2811f010c04e80df00121254257800f008e36847a68fa5141a4bec768880b002222bc7de808f2611010e02180b901be002424a800f01e6029c00880bf0972200c3c38fb702be3a9205fc57301bd029e06f8183013a002424a8573014e12e205cc0df013a060c0048495001e36040b092fb0022029a058c00f024a0da4175820d0d1e26d2053c80b115e05d204ec0a7013902a600791cf01e501f60a6921f00f214a44f2818724ca398a007c0091f02003c02bc0210139010e00481b6801f049403e823b095e015c000800f029203cc05480b1045a4b4c40287cb0012049404e804327ce3da40b98e4a80fb003c02b8149017202a404e8125095e00040588009130a01f49698805118e02fc0668e08817f04942578985237a3752054c0b900ae12bc09280a9130a378205cc00f00ae052403e91db095e03e4092407d801e08b202bc057024a276402c407b84c626e202bc00f024a03cc1528373048201ec11680d7016215c400484572972036c0778045017e00b48c391db022219a4817805708c2119c13194a303be3ef203dc66b045a035c8ed80b0807344a412f87e0801f12bc007809d015603cc0a58009036a00e46f340438ae619c40de4039824a08ec2578001016215cc0048671007212545068ba525f6200c40687870f66010c7528bfb1ed23e0c0a282690b5652840cf807d1c96441c0ad812b2341010e2578125000202c4338849525f6200c3c3880b10622e94506800910fa3edc39d815b01e215e4167400f824a003c03d8043014f0494a3f8027004a002471d4043824a003c021807b84be521c15c4043824a003c152837313b200fc120804300123d0c6168dfd21b2115c0b280b11d9e415c76083970a520634053810f04ae0f741ea948f052d010e01f848f092a37f2007c125054a0dcc4ec803f095e122c00480d70086003c11980b11a2a2d7c2b980b9004a34ac9fe807b01ca000c96f90571a824fa41848d8d04261c9c07585f90cd64b4420e813881d7049422b80b100122d7c152837302660e0c10940b9801204945af89d91a2a02c41528373004a48346958d4100f6039403c93e925be0c2405c8212801f010c06b8009024a276412080b1001e34546b285730b4203ac6c680fb10062f143c38d41004a34ac9fe8143033d03ee968948b042503ae09280b10ae6115c152837304ae4a5c07f821281af4364092400f891e003a054c03f1eb5029e01f80ea813b00fc10c4043834200fe257803f008e00247c084af024a029c00080b1013a12bc09280a7000202c407980d70ce202a42b98042815312bc09280a7000202c406b80090ce203cc0548039007e2e0c22681ad223236f426a812b02a23c1c70240d781e602a42578125014e000401c803f001237c460b89d0815303ec2578125014e000401c803f008e00247d18c4b015206cc06b941f040e13441ec8eae815312bc09280a701f6002401f80470212367c24a801f015207c47a5410981f612bc01f8047024a029c00080b100123e8c24a8039089a06b488c8e7309aa04ac414810881f7047407d809d813a00242578125014e000401c803f182e007c1788f32823b03ec09280f3038611340d6911909aa047400484951efe0574725411d824a002425780a7000200e408e803e8387002405384af007e011c092844d035a446472c84d50256070c0a481511f41070e09280a7182e12bc00080391e0e00fa07dc4af024a029c07cc001016102d61da839e814f)) (q (ReplayFast.packedGroup 6 0x112c01b800b002e4a0c062800b0d0e16ec020404f9e0e003a01bc017001625a4007401780c6005a016c15f011d005e07c80fb008e07a400b804f005a00dc02a825302cd015600a80a6802f03ec07c804703d200dc09780170a52015401680d0809f00dc00b800b009e15e400e8a3f01ad013e07c80cb002e013c0588219033215e427d80771d5d013e07c804703d200dc0978061009e00dc0168083803e024a027c04703d2013c01b812f00c3005c294805584a60282027c02d00160a840e682f0806f005c0058055002e002c01b80170016013c03080b104323c1a030c0b9009f0244027805f005a018402380170016003c243837b2052003418280a50c1209cc0419133230216ba030c0170016018410c80b901623c1a030c0610123003c24d80bf0122463409240bfa31a089a048c00b0096426400b4061801e005c005848702ba084c03040778a525252031c0170016015623f82ac806f07e45ea8f07041900b60058017012203e403b800b002e0244023805f005a00dc0f4805102aa024409088990442011c254825b0e4e25844bc827900aa038a01bc017005a002c048803704ba002c15282a1017e04f43c485790e921a2c203831d0ee21ccc063909d04fa018a05fc00b0122043a02ac46508ce275c0c9403780160244065402d8016005c048804703d2005c04180770016005c04880550442096c98687830ace1c9c0978051054a0a8405f8159006e17dca25802c817f02440278047054a0a84254896112f200dc13c846701c5028617f820480ab01dc00b80a10016024402a801504510156005809100aa015a050c00b02d2024402b40778016005c03b809188fe111434682de80ef002c03b800f090e308c00591f91276032203bc017001e01dc041c6f5033101de00582a505423c1a02ac07909d614a402782a5054201540a1948d07be329484880a1030e0a3406a8391073208041684037806e0662030c44d009e0c1421380a52395005e005844701f2005c0308077002a06f203bc061008e079c00b800b012204bc03b8123034a037a03bc4eb112a166c0b4822117a215ac51f4061802e018400a810880c3024400b805100ee020c08c80608107011c09c81a503d50186005803502d6020c20d856f185602fc3d6881f035e06c48cc833f0e46018205fc787294e078203bc00b012244b423284eb002e011c02f816900ee088408891830f121dfc029825b03d1024600b8057803a06ca00bc00b002e47a400b80470c7e08340e3821b093e05ac28d856f00ae082408c918304461e3441781df26e10186030855080af011c10d820d001613ac048821123061e243e592c904424efc00c80568123011c10d800b02d2088496487cb0561005e04880f9006a005c0b881b28123011c0058091042202a40fb81bd033602fc1a4822106f630dc08e4091801e002c88c84d501f206cc72a8242811f47943c487a5022a03da03ed199067e1b54030405d9e82000201bc4fb0545002e2bb809b00420a64005803725fa35cc14c800b006e4bf47a08938806f002c02e803701360a6490d8001021215ec0a480fb0a42126c21d8683056e33742fb87fa80bb033401bc2990016038400781470351002e2bb809b00160aa40058117006e006c155829900fa08ec02e8027011d017622b80e500be01742bc94410121017602f814d1ff6507c1d583fb00ba11940c9423b80be04240728457047647ec43f92df01233feca0f873912a6149c268407d853204240a0805f17ce039422b809102ba01f2048c091283d064ea3e819309a1045e00d82990aee51fc084403780160aac007400b84ee002c015c57701f1002e01b802b001615dc01ec2430aee07a42bb81df0441002e14c800b053e053401a857704c61a1c02e846108ce037c01e8ff70fd2009c08b809c80170a64005829f855e0332005c14d0aee098c343805d08c2119c8c1878d105e05ac24f851b0ade154c39d800b01f500de6a6802b006e15dc06640379af2003c34684a523061e34417878b0fe21e440b5849f0a3615bc87b85530bee1cec32e85c5079e35d2015c27705660abc159802b18ce35346bc8037053203942b78d3920ea400440f82e5165d00de6bd8d7905320a7c01b816b1eb24b2440f878723ca360214fc0e527d24b12015c2b318ce0a9414f802b05310ace066810928fe0a62158c16b0f12479405c4277808e114413b42a9897a011a14cc2990aee026a005c43b00150a6600d829919a2008415442ad8d0a2892154c2a9055a0abe24184a50f3d0ab614c8c6685571a1426242a985320422151c7490d1612a4419902d219d0a6614c809b08a61a1434a429980420a5c34893f6852f00940d94295804e01fa148d18d0291093e290815f2275041e127810685130a940008108843b11fc7f8409180f202440a0834e806f35e401b8d7082cf059c0a441e1a3ca043a00bc1bd002e0682071c30b043900b6233860b0c1243c4216402b83c21a3411984a508aa40149c79007005a00ac0718467294507863468455048251a40f0918a850f085497f4119823204bc1044261911209747db424f82be0982045c08b0c49049e093824e850b45ac18386e727390a067c88789237d0016334800484ff14840a4427b8bf24e42066c04701990016152800483eb14940fa416f863205ba13bc67f008d09be2508936820f) (ReplayFast.packedGroup 6 0x344141800900be00e407c80730256052403bc145221901ce02c80f5029501b622b802c80730344290808f0bf20a0c25080c1007201240ba4039811e17e4250824f03dd007600e80f900aa00b41108073071e04c439385f900420574068834703660094084803900fe009c12b809b06fa08ac2b5805d8d360762012c1310e4e17e406180250136215c96193690b36135403f82eb04ae022a016c5290042012c00e805f028a2e740ae805d036606b490f807913ca026c0c380e7005a006c100810901ca4a2a02ec0fb025600840a2805d1122014a02ec0ff01de01542fc84a10012017c14e80d104a219b406090130a3a147c3c4878f118e1e4c418857904f6290452385c70a62099430f88690d9a1de202ac1e900a3023c2508021003a03e402892cd028a0a42028c01d00a201fc047802100aa0064084405ba39e034202ac0fb044203e4244800900be473c068825100b609241f588890f1e22bc2bc82bb042a033a029c0250135014681580208093057c7c880bc805b01e40a180e7034d0076002801d001e005e016801d01a2005c2bd801d082249fc0d9403584ae427a00bc025002d00b600e82a500ba005c00d8108803b007400b801b0b1200140048f410af631a425e8c75000a31dc63780c1000a31dc33685f90506128c28c852118c205e409b8564802f005c95a8017004200b400484872066025c4b4902904420914123872701e217e42258857084e166c26a862510a2407413f8540805b00848a681e8804300140074017813600842bd8009000a12042418d971b3217e42c48d7f050619b400b86550a421cec69f8179059d008604d84510afe026a00ec45123cd005e00280c11b21002e6b992fd0135001601080050112002c95a800502fd002e00a8109000b002400580f10016001400f807e800b001486c8017001603ea00bc00b003a00b40d98017000a08cc250800b01ca05249f480350efa1e1c3f6809923ca090c0ad93b3122215e41b084f3086a171434d82c2806b0144010930d0136464c03b402d801603e200bc00b0a4203ec01680f900aa09aa005c0a1000b008400e8049000a30c47228005009249242cd8c31001600743e98e5123be00167ad80490016001401a90130f121e3c46388af1062014c00b84bd1ef1005e14184a1047a094c336801f200609ec0fe930b043e1ed400b4053800a3dda024c09b000a007402481a103e2007c04e40498002002c00e81cb02ea05cc09380d711121e243bf8053018a094c17181d08017002400e800b0002067c0b282172112039422684eb01d6000c0248895013e06940cb81690149002e0048f7b001200746188e52800b151400e800900160004036807d036e05d41258217225a1134072848500920014143407d80da002c004801d00fa067c0da8cb30f121dfc615930d09aa0314129914703a101f6005809b01ca1514896844d09d610ac24280490bca076a036c00b003a05cc0e281f10105002e0048035003a3d0400580b902d6029c6188f9f025e30ac2b780990f5a207c2a891cd00fa06c2005c5451e8201b400580871e8202fa043c01d1c5a477c718400b80160244074400b801632cc3c4877f261a007c6188087186203940b58f2327d204f4751406d893e022401a806d04a6031c0b592610ace22bc41880cb00160a0c336823d0fa6400c13d930b0da607f42c6801f043e1edc2d2400b9862002a065c01d1c92024404440c78012007405f8e2d1c6607fc92440bf98623bb2036c01d00da02e67148c311df501b600480a7186201b49118f9e814f007472b809185ce1e8a036cc311d62146c615856f003e13540368f31277e3d62044c0150212334c00e8091004202246788c31193102260108089017230c467780bf014e32d205fc021017230c46778089186217e4250851b0ff21e24809858919bd02e604485f90942007464b80a71912146c3fc87892026162464740a7a3061e2428d84da812300840488cd08113005404440a5826630c471140a188a6521204cc7fd0f0e128404c400b80163dea04cc56f0a3605ac43d864f23fd02462378098811f002407840898012336a042d0d900b901de11081e904b6003a031c085045901860df8216809f070c0b0849901bd010690a8003025900de135800e802f19b415f93a121b9003614b809a8013002c00b80090b0a0872004c04703d2005c005804f00ee00dc020800b002e013c031805102ae002402f800d0442096c028804704f22582006c44b00c215ec25485bb085211a423290a5001a28c407e8239254501de27580e10af62c6a031c0170226013a030c00106b22162027c04f002e0a9c005405583ca0002027c037008206cc121811b02910106020804f001e012c0058487014a005c2bd8001006e017c225918f2586215c00684e309d216a47838101044e02c4a06811f0a42056c044404f819a0106005828b002e01042bd8687063a013a020c00b0d0e112c00b8037008206b400740418516112c02092e327124b0c42b8221050a138c2d4872700c2015403f406183821044a174055936e0bac0d94041830608240e38c37017100de02381e900aa12a400b81790af614a42b2874f24e613e4a0680770c6200dc020800b008e06e4871844b00a24a0ca5981b3046e09d409a8961234610ac09f810309d2492c110830703c5015606680418016))) (q (q (ReplayFast.packedGroup 6 0xa4016816f1fca0a4c9478003066240b4a8382d7016a00d2002c013004a160c34f83c9094e00c4002818b1d2e1f7c4c5801f1aaa040c1d0950702d900de8168190806b0b6416b822504f100c6009802f030a01ba016c013094e0a3c0c48d5480531a5c0094027804e004a012c04d0025007e0c5898b122202ea003c577021100162bb8005000e0e3c152831f00520604255806b029d001e01881810b025034255803703021604a0684ab0062001c2828836800f001c03281f5006a007c0c08581281a00e4232802d004a082c0d140398b02145c076800700ca07d401a8181281a12ac89b92e90e8a036403a8203041e17c404d90650155001e0fa81810b025034255804d0896145c01c81630a4e001c89b403981da112c0fa81810b0250342558465059e4ba43a280d900ea438c101820f0be100c60c08581281a12ac41b81810b020d843a6940d01b200c490a403583021604a0684ab276e20dc01a903107ca00ec1b040358b020604a06927d0956073a00fc1810b025034255804d006a007c90a927d031e4edc00183c9106e233c0e4803b226e4ba40b68ebf0072409c01f869f288e01040ab403b8a0a12fa01cd3b7030249f4014829a803f00d400f81810b02503410984ab006f140441b401f8dd642e400f403580ca48542c0818106c21d3401492f5276d00a6014817a805b02ac04d40298792084a013c483094e062c74b8bbf02763552012d03300d9008e027856f00c1005e8a6809b002e09b414a401780b6008403689bf002e12240a48213008e03c40ae802326ba090a011c521046a12742b787a70f5e1a3c4404021917201b200bc0172702088200fc1090036026a00bc0b7002715dc0024001802608840848005000200a40268017270200844c2814d028a026c22684e326d24e1c8ab8ecd045e164c06d8081065d005e007826b0212005c00084eb0189005e0848005001e005c0008985013613ac02b401782120b8c01b40138212005c009807e803b4da404d40178212005c0848369033a008c00e801e804700144ec81d5052e026c781902880430014884902f013612244c2401d821200144ec801d026207541b4802102b209c44b04021800a00a4844826a803f005c0118182803b0da412a8249016500060008297002f475400240018002026a009d275000900069429119112a1134213864308c2119c226800513b2000429a859b0026003c00f808d170e024c0f6900b0085004e3148029015e01142f2928e800b00140794011826612cc087400b894e120c26140098bf203c2003c5270e220c0a002c577004200140138006800b004400291490135001600281e8800f001403f902b03d100160088007000a4b8c1104005800e005c0028013011e17e4250803500161c9c0d080590a360022005c01102fa001a002c007000a0074340800a803b001c00e896901350076003808f002e096412183b70f52052409481b2802700449c4809b011e128400880070bf23244859803b04421c9c12280130a421fdc0d9881f2029004e00380111922088401d90b3011e12840a5802d002e048a003c0f90026001c0644013802600740128011054a0e3c04784a100aa17e4127822708ae0904877857900b9009600381b30026041c04784a1004a3a0c88e9122804b004c08382590022023c012812322461ea48e783b703cd00960098007002215bc2e78149099e026a00ec0070365004e00891cf003a03e4009803c803b001c0d980530026088407c8007011e06cc02a801d08960094084401d811e113400e4035804e0274016c51b0bf200e2009c013000e0a5a009c0111122026a003c011000e5014110400786d2001c09889c30026023401381d7036d004e003811122520042003c00701f100263ff8034800f023c016807d029201240168079011e17e403b872704860da400882a5071e012c047800900be2184294818d030e41bc8be836312221adc35e8a9d000e29243288013152100b601681e8809305040a4802d011e01f40f4402d8022023c250826702ee0a4407c4011811e034414180110942012403c814100e6014490d8529243e04340ad80690f12231c5da822101f200b408282f9073201fc2b180dd01350146008805100be02b4024405180e60144110804901a20044041806700fd01ce0248011117207a2024c04900aa01cc121404980e6012400b82428093023c06885f90506128407c8049029101ce04380d10a3601cc0f44087811e03448098011267208843c487a50216052203ec5f909420a0203bd2c910f6207a008c01103d201b60d9914d00a50046008822100a30344051808e807347245fc40118072023c068828300da004402881751d0601548bb81c280a3004401c808f01a20a0c02881d10272005c8bb81e680a30044068808f0506014412181b322ee0522008c06d007200444d781e8802300440e9406d807201b400881e880db00e402a819d011e0344141800900be041c0ca82688073034401c808301f2034401c807d004e01dc047824d0bf20a0c250804900da09840dd815080db01b4047407d80ee034401c807d049a023c25091eb04de2134805859b08ae215c04d407781a200e4041808f0d6617e414184a10012017c054819b009204ac03b811c8107023c35982888073034401c801700e601f628d824280e706ac0474039811e) (ReplayFast.packedGroup 4 0x2c152838f00060774344802900c2004428d80230012207c1a594870441000e00980030059002600493d08007004c00f800b054a0e3c00182931d123f94038800d005e0cc435283e705b2197c2ee85e110ae009614a809a8043090c00fc01f0061004600980030021007e009800b054a0e3c0f9400d86364672002c2a500b6003a001c00d000a000c007400d8026276400a8006800b1a6c002400b802602c42598365040d00160018021000a112c81488910066520c1659374800b004c152838f004a009c00282931d1207ec0c48036800b004c9888003000a02c42598206800b004c0138025000a15e40018021054a0e3c816910b00160a3c11f833100f600342fa94450d824412006c5790a1a141c9f58a388017004c01282a500060e3c16c823f0312002c6aa400580060084152838f003e00cc0128027205a1dcc3ba8709000a00d48a1923327c2003201ac01305261d2c0c8403380264c4400182a5071e121c8d18031095a0252018c013005b03c425980fa8053018c00940278026000c005816e804b000c018800b88c24c04006400580263a5c5df80328007004c34f85830016004c00283c9094e00c4014802d02de1a7c2c1801f00062d0200fc6ad0d6e514457187cc800b009c00240038026160c253869f0986119c23283c90062)) (q (ReplayFast.packedGroup 2 0x5c008c00f001603e4006c0150001002e008800b00190046069801b000d003615380248017542404d40038006054a002c0130156000e00989d9000e00542bb869b000a0a941c7800f0006002c429825f19221184009816f27be10449ba920f046244fa005c01313b2001c004c01900fd000e0098021003e) (q (ReplayFast.packedGroup 1 0x1404d80010aee4da400180f8800300442bb8009000100462bb80050039001e042800680074534001400b80da002c8f480108017002c04d800501f2) (ReplayFast.packedGroup 0 0x2bb8001001a15dc00180018002003a001c02b002a001a000c00b0aee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31279 : (runProg 6 (evenMask 217) (s31279,get4 s31279 0) p31279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h21 h38 h46 h52 h72 h85 h99 h108 h116 h128
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s31279 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3670,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z964 91),Z5058,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u128 Z1642 128),(R (R Z6419 u21 21) u85 85),(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R Z2722 u21 21),Z7134,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z455,Z3876,Z455,Z455⟩,⟨Z1156,Z5176,Z1156,Z1156⟩,⟨(R u101 Z1934 101),Z6737,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2889,Z7293,Z2889,Z2889⟩⟩,⟨⟨Z648,Z4298,Z648,Z648⟩,⟨Z1355,Z5813,Z1355,Z1355⟩,⟨(R u108 Z2253 108),Z6861,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3106 57),Z7431,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z759,(R (R Z4785 u8 8) u72 72),Z759,Z759⟩,⟨Z1513,(R Z6134 u99 99),Z1513,Z1513⟩,⟨(R u128 Z2471 128),(R Z6973 u99 99),(R u128 Z2471 128),(R u128 Z2471 128)⟩,⟨Z3376,(R (R (R Z7602 u21 21) u85 85) u99 99),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3743,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R Z1014 u52 52),Z5084,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1733 u33 33) u38 38),Z6494,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨(R Z2776 u38 38),Z7185,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z510 u66 66),(R (R Z3988 u8 8) u72 72),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1199,Z5281,Z1199,Z1199⟩,⟨(R u37 Z1974 37),Z6768,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2914 57),(R (R Z7321 u21 21) u85 85),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z679,Z4364,Z679,Z679⟩,⟨(R u91 Z1384 91),(R (R Z5977 u21 21) u85 85),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6903,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u46 Z3168 46),(R (R Z7490 u21 21) u85 85),(R u46 Z3168 46),(R u46 Z3168 46)⟩⟩,⟨⟨Z783,(R (R Z4811 u8 8) u72 72),Z783,Z783⟩,⟨Z1536,Z6204,Z1536,Z1536⟩,⟨Z2560,(R Z7007 u99 99),Z2560,Z2560⟩,⟨Z3439,(R Z7655 u99 99),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z3784,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨(R u116 Z1034 116),Z5108,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6564,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2808,Z7212,Z2808,Z2808⟩⟩,⟨⟨Z570,(R (R Z4024 u8 8) u72 72),Z570,Z570⟩,⟨(R Z1227 u8 8),Z5422,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2060 u72 72),Z6795,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u121 Z2942 121),(R Z7353 u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z702,Z4644,Z702,Z702⟩,⟨(R u27 Z1401 27),Z6036,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R Z6923 u99 99),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R Z3236 u64 64),Z7519,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z822,(R (R Z4845 u8 8) u72 72),Z822,Z822⟩,⟨(R u27 Z1554 27),Z6282,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2587,(R (R Z7055 u21 21) u85 85),Z2587,Z2587⟩,⟨Z3545,(R Z7736 u99 99),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z320,Z3833,Z320,Z320⟩,⟨Z1134,Z5151,Z1134,Z1134⟩,⟨(R u101 Z1889 101),Z6715,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2855,(R Z7239 u99 99),Z2855,Z2855⟩⟩,⟨⟨(R u108 Z604 108),Z4136,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5586,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2141 u44 44),Z6821,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2979 121),Z7401,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z727,(R (R Z4753 u8 8) u72 72),Z727,Z727⟩,⟨(R Z1494 u85 85),Z6070,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2430,Z6948,Z2430,Z2430⟩,⟨(R u128 Z3300 128),(R (R Z7573 u21 21) u85 85),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z911,(R (R Z4874 u8 8) u72 72),Z911,Z911⟩,⟨(R u91 Z1592 91),Z6354,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2683 116),(R (R Z7095 u21 21) u85 85),(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3615,Z7846,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3692,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z973 91),Z5065,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u128 Z1648 128),(R (R Z6438 u21 21) u85 85),(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u101 Z2738 101),(R Z7143 u99 99),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u2 Z477 2),Z3881,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R Z1174 u21 21),(R Z5180 u124 124),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1941 101),Z6749,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u128 Z2893 128),(R Z7298 u99 99),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z666,Z4314,Z666,Z666⟩,⟨(R u27 Z1363 27),(R Z5866 u124 124),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2262 108),Z6884,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3132 121),Z7445,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z764,(R (R Z4792 u8 8) u72 72),Z764,Z764⟩,⟨Z1519,Z6159,Z1519,Z1519⟩,⟨(R u128 Z2481 128),Z6980,(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3384,(R (R Z7610 u21 21) u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3749,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1019 116),Z5088,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1761 u66 66),Z6526,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2788,Z7190,Z2788,Z2788⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z3996 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1203,Z5312,Z1203,Z1203⟩,⟨(R u101 Z1998 101),Z6776,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2923 57),(R (R Z7327 u21 21) u85 85),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z683,Z4448,Z683,Z683⟩,⟨(R u91 Z1389 91),Z5986,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2317 101),Z6907,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3180 u64 64),(R (R Z7496 u21 21) u85 85),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z793,(R (R Z4822 u8 8) u72 72),Z793,Z793⟩,⟨Z1540,Z6238,Z1540,Z1540⟩,⟨(R u116 Z2570 116),Z7028,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3449,Z7664,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z3791,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨Z1106,Z5113,Z1106,Z1106⟩,⟨Z1857,(R Z6590 u99 99),Z1857,Z1857⟩,⟨Z2815,(R (R Z7217 u21 21) u85 85),Z2815,Z2815⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4036 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1236,Z5466,Z1236,Z1236⟩,⟨Z2064,Z6803,Z2064,Z2064⟩,⟨Z2946,Z7360,Z2946,Z2946⟩⟩,⟨⟨Z709,Z4688,Z709,Z709⟩,⟨(R u91 Z1422 91),Z6044,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2389,Z6930,Z2389,Z2389⟩,⟨(R u128 Z3245 128),(R Z7534 u99 99),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4857 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1564 27),(R (R Z6297 u21 21) u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2613,Z7068,Z2613,Z2613⟩,⟨Z3564,Z7760,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z3858,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1138,Z5161,Z1138,Z1138⟩,⟨(R u101 Z1893 101),Z6719,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2859,Z7252,Z2859,Z2859⟩⟩,⟨⟨Z608,Z4168,Z608,Z608⟩,⟨Z1307,(R Z5677 u124 124),Z1307,Z1307⟩,⟨(R u108 Z2157 108),Z6834,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7411 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z732,(R (R Z4757 u8 8) u72 72),Z732,Z732⟩,⟨Z1500,Z6090,Z1500,Z1500⟩,⟨Z2434,Z6954,Z2434,Z2434⟩,⟨(R u128 Z3310 128),(R (R (R Z7579 u21 21) u85 85) u99 99),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨Z922,(R (R (R Z4886 u8 8) u72 72) u124 124),Z922,Z922⟩,⟨Z1606,Z6392,Z1606,Z1606⟩,⟨(R u116 Z2692 116),(R (R Z7099 u21 21) u85 85),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3708,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z982 91),(R Z5070 u124 124),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u128 Z1652 128),(R (R Z6444 u21 21) u85 85),(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2757,Z7173,Z2757,Z2757⟩⟩,⟨⟨Z489,Z3885,Z489,Z489⟩,⟨Z1183,Z5185,Z1183,Z1183⟩,⟨(R u37 Z1960 37),Z6753,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u116 Z2897 116),Z7308,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z671,Z4328,Z671,Z671⟩,⟨(R u27 Z1372 27),(R Z5872 u124 124),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R u108 Z2272 108) u124 124),Z6889,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,⟨(R u121 Z3142 121),(R Z7458 u99 99),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z770,(R (R Z4802 u8 8) u72 72),Z770,Z770⟩,⟨Z1527,Z6180,Z1527,Z1527⟩,⟨(R u121 Z2516 121),(R Z6992 u99 99),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3390,(R Z7634 u99 99),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1026,Z5096,Z1026,Z1026⟩,⟨(R (R Z1787 u3 3) u33 33),Z6550,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2799,Z7199,Z2799,Z2799⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4004 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1210,Z5354,Z1210,Z1210⟩,⟨Z2028,Z6781,Z2028,Z2028⟩,⟨(R u121 Z2932 121),Z7333,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u46 Z687 46),Z4508,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1393 91),(R Z5996 u99 99),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 Z2332 46),Z6914,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R u128 Z3195 128),Z7502,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4832 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1544,Z6248,Z1544,Z1544⟩,⟨(R u116 Z2578 116),Z7038,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3472,(R Z7688 u99 99),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z247,Z3814,Z247,Z247⟩,⟨Z1110,Z5132,Z1110,Z1110⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6618,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2824,(R (R Z7224 u21 21) u85 85),Z2824,Z2824⟩⟩,⟨⟨Z592,(R (R Z4044 u8 8) u72 72),Z592,Z592⟩,⟨(R Z1248 u72 72),Z5480,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2106 121),(R (R Z6808 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2950 57),(R Z7368 u99 99),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z719 u110 110),Z4730,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u91 Z1428 91),(R (R Z6052 u21 21) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2404,Z6935,Z2404,Z2404⟩,⟨Z3252,Z7543,Z3252,Z3252⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4863 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1571 27),Z6308,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2621 116),(R Z7073 u99 99),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3575,(R Z7773 u99 99),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3862,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1142 u85 85),Z5165,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1897 101),Z6723,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2875,(R Z7260 u99 99),Z2875,Z2875⟩⟩,⟨⟨Z612,Z4196,Z612,Z612⟩,⟨Z1331,(R Z5705 u124 124),Z1331,Z1331⟩,⟨(R Z2168 u110 110),Z6845,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7415 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z747,(R (R Z4762 u8 8) u72 72),Z747,Z747⟩,⟨Z1505,Z6095,Z1505,Z1505⟩,⟨Z2444,(R (R Z6960 u21 21) u85 85),Z2444,Z2444⟩,⟨(R u128 Z3314 128),(R (R Z7586 u21 21) u85 85),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩,⟨⟨(R Z932 u66 66),(R (R Z4892 u8 8) u72 72),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R Z1630 u64 64),(R (R Z6406 u21 21) u85 85),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R u116 Z2697 116) u124 124),(R Z7109 u99 99),(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3721,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1010,Z5076,Z1010,Z1010⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6464,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2766,Z7177,Z2766,Z2766⟩⟩,⟨⟨Z504,(R (R Z3978 u8 8) u72 72),Z504,Z504⟩,⟨(R Z1195 u85 85),(R Z5190 u124 124),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1970 37),Z6761,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7315,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R u46 Z675 46),Z4348,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u91 Z1380 91),Z5966,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2276,Z6896,Z2276,Z2276⟩,⟨(R u121 Z3150 121),Z7466,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z774,(R (R Z4806 u8 8) u72 72),Z774,Z774⟩,⟨Z1531,Z6190,Z1531,Z1531⟩,⟨Z2537,Z6999,Z2537,Z2537⟩,⟨Z3420,Z7644,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u8 8),Z3764,(R (R Z166 u3 3) u8 8),(R (R Z166 u3 3) u8 8)⟩,⟨(R u116 Z1030 116),Z5100,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1819,Z6559,Z1819,Z1819⟩,⟨Z2803,Z7205,Z2803,Z2803⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4014 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1219,Z5389,Z1219,Z1219⟩,⟨(R (R Z2035 u8 8) u38 38),Z6790,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2936 121),Z7340,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u46 Z691 46),Z4568,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u27 Z1397 27),Z6018,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 Z2348 46),(R (R Z6919 u21 21) u85 85),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R Z3209 u110 110),Z7509,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z809,(R (R Z4837 u8 8) u72 72),Z809,Z809⟩,⟨Z1548,(R Z6258 u99 99),Z1548,Z1548⟩,⟨(R u116 Z2582 116),Z7042,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3510,(R Z7700 u99 99),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z3824,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨Z1114,Z5137,Z1114,Z1114⟩,⟨(R u37 Z1879 37),Z6684,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2841,(R Z7229 u99 99),Z2841,Z2841⟩⟩,⟨⟨(R u108 Z598 108),Z4126,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1252 u72 72),Z5538,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u46 Z2124 46),(R (R Z6815 u21 21) u85 85),(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨(R u57 Z2954 57),Z7389,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z4738 u8 8) u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1473 u21 21),Z6062,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2418,Z6943,Z2418,Z2418⟩,⟨(R u128 Z3293 128),(R (R Z7567 u21 21) u85 85),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z896,(R (R Z4867 u8 8) u72 72),Z896,Z896⟩,⟨(R u91 Z1585 91),Z6332,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2674 116),Z7084,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3593,(R Z7794 u99 99),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z3868,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1146 u85 85),Z5172,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1902 101),Z6732,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2885 u52 52) u64 64),Z7269,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R Z642 u5 5),Z4258,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1350,Z5803,Z1350,Z1350⟩,⟨(R u108 Z2197 108),(R Z6853 u99 99),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R (R Z3075 u44 44) u64 64),Z7423,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z754,(R (R Z4766 u8 8) u72 72),Z754,Z754⟩,⟨Z1509,Z6110,Z1509,Z1509⟩,⟨(R u128 (R u108 Z2467 108) 128),(R (R Z6966 u21 21) u85 85),(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,⟨Z3341,(R (R Z7594 u21 21) u85 85),Z3341,Z3341⟩⟩,⟨⟨Z936,(R (R Z4900 u8 8) u72 72),Z936,Z936⟩,⟨Z1635,(R (R (R Z6414 u21 21) u85 85) u99 99),Z1635,Z1635⟩,⟨(R u37 Z2703 37),Z7118,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),Z5059,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1644,(R (R Z6420 u21 21) u85 85),Z1644,Z1644⟩,⟨(R u101 Z2729 101),Z7135,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z459,Z3877,Z459,Z459⟩,⟨Z1158,Z5177,Z1158,Z1158⟩,⟨(R u101 Z1935 101),Z6738,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u128 (R u116 Z2890 116) 128),(R (R Z7294 u21 21) u85 85),(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨Z650,Z4300,Z650,Z650⟩,⟨Z1356,(R Z5814 u124 124),Z1356,Z1356⟩,⟨(R u108 Z2256 108),Z6875,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3110 57),Z7434,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z760,(R (R Z4787 u8 8) u72 72),Z760,Z760⟩,⟨Z1515,(R Z6136 u99 99),Z1515,Z1515⟩,⟨(R u128 (R u108 Z2478 108) 128),Z6974,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,⟨Z3378,(R (R (R Z7603 u21 21) u85 85) u99 99),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3745,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R Z1015 u52 52),(R Z5085 u124 124),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1755,(R Z6498 u99 99),Z1755,Z1755⟩,⟨(R Z2777 u38 38),Z7186,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z511 u66 66),(R (R Z3990 u8 8) u72 72),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R Z1200 u85 85),Z5283,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1986 101),Z6769,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2915 57),(R (R Z7322 u21 21) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u46 Z680 46),Z4368,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u91 Z1385 91),(R (R Z5978 u21 21) u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2291 37),(R (R Z6904 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u46 Z3175 46),(R (R Z7491 u21 21) u85 85),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨Z784,(R (R Z4813 u8 8) u72 72),Z784,Z784⟩,⟨Z1537,Z6214,Z1537,Z1537⟩,⟨(R Z2563 u52 52),Z7011,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3441,(R Z7657 u99 99),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3786,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨(R u116 Z1035 116),Z5109,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6570 u99 99),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2810,Z7213,Z2810,Z2810⟩⟩,⟨⟨Z576,(R (R Z4028 u8 8) u72 72),Z576,Z576⟩,⟨Z1228,Z5425,Z1228,Z1228⟩,⟨(R Z2061 u72 72),Z6796,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u121 Z2943 121),Z7354,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z703,Z4668,Z703,Z703⟩,⟨(R u27 Z1403 27),Z6037,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6924,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R u128 Z3239 128),(R Z7522 u99 99),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R Z824 u72 72),(R (R (R Z4846 u8 8) u72 72) u124 124),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1558 27),Z6284,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2592,Z7056,Z2592,Z2592⟩,⟨Z3546,(R Z7739 u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u8 8),Z3835,(R (R (R Z321 u3 3) u5 5) u8 8),(R (R (R Z321 u3 3) u5 5) u8 8)⟩,⟨Z1135,Z5155,Z1135,Z1135⟩,⟨(R u101 Z1890 101),Z6716,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2856,Z7246,Z2856,Z2856⟩⟩,⟨⟨Z605,Z4140,Z605,Z605⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5591,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2145 108),Z6826,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2980 121),Z7403,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z728,(R (R Z4754 u8 8) u72 72),Z728,Z728⟩,⟨(R Z1495 u85 85),Z6072,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2431,Z6949,Z2431,Z2431⟩,⟨(R u128 Z3304 128),(R (R Z7575 u21 21) u85 85),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z914,(R (R Z4876 u8 8) u72 72),Z914,Z914⟩,⟨(R u91 Z1596 91),Z6362,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2685 116),(R (R Z7096 u21 21) u85 85),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3694,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z977 91),Z5066,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1649,(R (R Z6440 u21 21) u85 85),Z1649,Z1649⟩,⟨(R u101 Z2740 101),Z7149,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z482 u9 9),Z3882,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1180,Z5181,Z1180,Z1180⟩,⟨(R Z1957 u110 110),Z6750,(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨(R u128 Z2894 128),Z7299,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z668,Z4316,Z668,Z668⟩,⟨(R u27 Z1364 27),Z5868,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2264 108),Z6885,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3136 121),Z7448,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z765,(R (R Z4799 u8 8) u72 72),Z765,Z765⟩,⟨Z1520,Z6160,Z1520,Z1520⟩,⟨Z2488,Z6982,Z2488,Z2488⟩,⟨Z3385,(R (R Z7624 u21 21) u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3750,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1021,Z5090,Z1021,Z1021⟩,⟨(R Z1762 u66 66),(R Z6534 u99 99),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2790,Z7191,Z2790,Z2790⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z3998 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1205,Z5318,Z1205,Z1205⟩,⟨(R u101 Z1999 101),Z6777,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2929 57),(R (R Z7329 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u46 Z684 46),Z4456,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u91 Z1390 91),Z5990,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2320 101),(R Z6908 u99 99),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u128 Z3186 128),(R (R Z7498 u21 21) u85 85),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z796,(R (R Z4827 u8 8) u72 72),Z796,Z796⟩,⟨Z1541,Z6240,Z1541,Z1541⟩,⟨(R u116 Z2571 116),Z7029,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3463,Z7665,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3805,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1107,Z5114,Z1107,Z1107⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6592 u99 99),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2817,(R (R (R Z7218 u21 21) u85 85) u99 99),Z2817,Z2817⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4038 u8 8) u72 72) u124 124),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1238,Z5469,Z1238,Z1238⟩,⟨(R u57 Z2067 57),Z6804,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2947 57),(R Z7362 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z711,Z4704,Z711,Z711⟩,⟨(R u91 Z1423 91),Z6046,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2392,Z6932,Z2392,Z2392⟩,⟨(R u128 Z3246 128),(R Z7536 u99 99),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4859 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1565 27),(R (R Z6298 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2616 u52 52),(R (R Z7069 u21 21) u85 85),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3566,Z7761,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z343,Z3859,Z343,Z343⟩,⟨Z1139,(R Z5162 u124 124),Z1139,Z1139⟩,⟨(R u101 Z1894 101),Z6720,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2862,Z7254,Z2862,Z2862⟩⟩,⟨⟨(R u108 Z609 108),Z4172,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1324,Z5678,Z1324,Z1324⟩,⟨(R u108 Z2158 108),Z6837,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7412 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z733,(R (R Z4758 u8 8) u72 72),Z733,Z733⟩,⟨Z1501,Z6092,Z1501,Z1501⟩,⟨Z2435,Z6956,Z2435,Z2435⟩,⟨(R u128 (R Z3311 u124 124) 128),(R (R Z7580 u21 21) u85 85),(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨Z924,(R (R Z4887 u8 8) u72 72),Z924,Z924⟩,⟨Z1620,Z6394,Z1620,Z1620⟩,⟨(R (R u116 Z2694 116) u124 124),(R (R Z7104 u21 21) u85 85),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3716,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z985,Z5071,Z985,Z985⟩,⟨Z1653,Z6454,Z1653,Z1653⟩,⟨Z2758,Z7174,Z2758,Z2758⟩⟩,⟨⟨Z497,Z3886,Z497,Z497⟩,⟨Z1184,(R Z5187 u124 124),Z1184,Z1184⟩,⟨(R u37 Z1961 37),(R Z6755 u99 99),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u116 Z2898 116),Z7310,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z672,Z4334,Z672,Z672⟩,⟨(R u27 Z1377 27),Z5954,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R u108 Z2273 108) u124 124),Z6891,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,⟨(R u121 Z3143 121),(R Z7459 u99 99),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z771,(R (R Z4803 u8 8) u72 72),Z771,Z771⟩,⟨Z1528,(R (R Z6182 u21 21) u85 85),Z1528,Z1528⟩,⟨(R u121 Z2523 121),Z6993,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3413,Z7640,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3757,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1027,Z5097,Z1027,Z1027⟩,⟨(R (R Z1788 u3 3) u33 33),Z6551,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨Z2800,Z7200,Z2800,Z2800⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4006 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1212,Z5361,Z1212,Z1212⟩,⟨(R Z2032 u38 38),Z6782,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2933 121),(R Z7334 u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z688,Z4512,Z688,Z688⟩,⟨Z1394,Z5998,Z1394,Z1394⟩,⟨(R u46 Z2341 46),Z6915,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u128 Z3197 128),(R Z7503 u99 99),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4833 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1545,Z6250,Z1545,Z1545⟩,⟨(R u116 Z2579 116),Z7039,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3475,Z7694,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3816,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1111,Z5134,Z1111,Z1111⟩,⟨(R u108 Z1862 108),Z6622,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2829,(R (R Z7225 u21 21) u85 85),Z2829,Z2829⟩⟩,⟨⟨Z593,(R (R Z4046 u8 8) u72 72),Z593,Z593⟩,⟨Z1249,Z5490,Z1249,Z1249⟩,⟨Z2112,(R (R (R Z6809 u21 21) u85 85) u99 99),Z2112,Z2112⟩,⟨(R u57 Z2951 57),Z7372,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z720 u110 110),Z4732,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1446 u124 124),Z6054,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2406,Z6936,Z2406,Z2406⟩,⟨Z3257,Z7544,Z3257,Z3257⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4864 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1572 27),(R Z6314 u99 99),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2624 116),Z7079,(R u116 Z2624 116),(R u116 Z2624 116)⟩,⟨Z3579,(R Z7774 u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3863,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1143 u85 85),(R Z5169 u124 124),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1898 101),Z6726,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2880 u52 52) u64 64),(R Z7262 u99 99),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z618,Z4248,Z618,Z618⟩,⟨Z1344,Z5707,Z1344,Z1344⟩,⟨Z2170,Z6846,Z2170,Z2170⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7418 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z751,(R (R Z4763 u8 8) u72 72),Z751,Z751⟩,⟨Z1506,Z6096,Z1506,Z1506⟩,⟨(R u46 Z2450 46),(R (R Z6961 u21 21) u85 85),(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨(R u128 (R Z3315 u124 124) 128),(R (R (R Z7588 u21 21) u85 85) u99 99),(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨(R Z933 u66 66),(R (R Z4896 u8 8) u72 72),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R Z1631 u64 64),(R (R Z6408 u21 21) u85 85),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R (R u116 Z2698 116) u124 124),Z7110,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3722,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R Z1011 u52 52),Z5079,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1712,Z6476,Z1712,Z1712⟩,⟨Z2768,Z7178,Z2768,Z2768⟩⟩,⟨⟨(R Z506 u66 66),(R (R Z3980 u8 8) u72 72),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R Z1196 u85 85),(R Z5191 u124 124),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1971 37),Z6762,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7317,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨Z676,Z4354,Z676,Z676⟩,⟨(R u91 Z1381 91),Z5970,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6898,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨Z3155,Z7480,Z3155,Z3155⟩⟩,⟨⟨Z775,(R (R Z4808 u8 8) u72 72),Z775,Z775⟩,⟨Z1532,Z6194,Z1532,Z1532⟩,⟨Z2541,(R Z7001 u99 99),Z2541,Z2541⟩,⟨Z3432,Z7647,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z175,Z3775,Z175,Z175⟩,⟨(R u116 Z1031 116),Z5101,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1822,Z6560,Z1822,Z1822⟩,⟨Z2804,(R Z7206 u99 99),Z2804,Z2804⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4016 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1222 u8 8),Z5417,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6791,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2937 121),Z7341,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z698,(R Z4612 u124 124),Z698,Z698⟩,⟨(R u27 Z1398 27),Z6022,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6920,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3211,Z7510,Z3211,Z3211⟩⟩,⟨⟨Z813,(R (R Z4838 u8 8) u72 72),Z813,Z813⟩,⟨Z1549,Z6262,Z1549,Z1549⟩,⟨(R u116 Z2583 116),Z7043,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3512,(R Z7702 u99 99),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z3828,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨Z1115,Z5138,Z1115,Z1115⟩,⟨(R u37 Z1880 37),Z6704,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2850,Z7230,Z2850,Z2850⟩⟩,⟨⟨(R u108 Z600 108),Z4128,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1253 u72 72),(R Z5556 u124 124),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u46 Z2134 46),(R (R Z6816 u21 21) u85 85),(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u57 Z2956 57),Z7395,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z724,(R (R Z4741 u8 8) u72 72),Z724,Z724⟩,⟨Z1476,Z6064,Z1476,Z1476⟩,⟨Z2424,Z6944,Z2424,Z2424⟩,⟨(R u128 Z3294 128),(R (R Z7568 u21 21) u85 85),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z898,(R (R Z4869 u8 8) u72 72),Z898,Z898⟩,⟨(R u91 Z1586 91),Z6338,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2676 116),Z7085,(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3596,Z7809,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z3873,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1147,Z5173,Z1147,Z1147⟩,⟨(R u101 Z1903 101),Z6734,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u116 Z2886 116),Z7270,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4260,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1352,(R Z5808 u124 124),Z1352,Z1352⟩,⟨(R u108 Z2203 108),(R Z6854 u99 99),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7424,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z755,(R (R Z4767 u8 8) u72 72),Z755,Z755⟩,⟨Z1510,(R (R Z6118 u21 21) u85 85),Z1510,Z1510⟩,⟨(R u108 Z2468 108),(R (R Z6968 u21 21) u85 85),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3353,(R (R Z7595 u21 21) u85 85),Z3353,Z3353⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4903 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1636 128),(R (R (R Z6416 u21 21) u85 85) u99 99),(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u37 Z2706 37),(R Z7119 u99 99),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z970 91),Z5061,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1646,(R (R Z6430 u21 21) u85 85),Z1646,Z1646⟩,⟨(R u101 Z2732 101),(R Z7140 u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z471,Z3879,Z471,Z471⟩,⟨Z1168,Z5178,Z1168,Z1168⟩,⟨(R u101 Z1937 101),Z6740,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u116 Z2891 116),Z7296,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z656,Z4308,Z656,Z656⟩,⟨Z1357,(R Z5815 u124 124),Z1357,Z1357⟩,⟨(R u108 Z2258 108),Z6876,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3112 57),(R Z7435 u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z761,(R (R Z4788 u8 8) u72 72),Z761,Z761⟩,⟨Z1516,Z6157,Z1516,Z1516⟩,⟨(R u108 Z2479 108),Z6977,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3380,(R (R Z7607 u21 21) u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3746,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1016,Z5086,Z1016,Z1016⟩,⟨Z1759,(R Z6500 u99 99),Z1759,Z1759⟩,⟨(R Z2778 u38 38),Z7188,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z3992 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1201,Z5305,Z1201,Z1201⟩,⟨(R u101 Z1987 101),(R Z6770 u99 99),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u57 Z2916 57),(R (R (R Z7323 u21 21) u85 85) u99 99),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u46 Z681 46),Z4406,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1387 91),(R (R Z5980 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2313 101),Z6905,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u46 Z3177 46),(R (R (R Z7492 u21 21) u85 85) u99 99),(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨Z787,(R (R Z4814 u8 8) u72 72),Z787,Z787⟩,⟨Z1538,Z6222,Z1538,Z1538⟩,⟨(R Z2565 u52 52),Z7013,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3443,(R Z7658 u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z3787,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨Z1036,Z5111,Z1036,Z1036⟩,⟨(R u108 Z1855 108),(R Z6572 u99 99),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2811,(R (R Z7215 u21 21) u85 85),Z2811,Z2811⟩⟩,⟨⟨Z582,(R (R Z4032 u8 8) u72 72),Z582,Z582⟩,⟨Z1229,Z5445,Z1229,Z1229⟩,⟨(R Z2062 u72 72),Z6798,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u121 Z2944 121),Z7357,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z705,Z4680,Z705,Z705⟩,⟨(R u27 Z1404 27),Z6038,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2382,Z6927,Z2382,Z2382⟩,⟨(R u128 Z3240 128),Z7526,(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4855 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1559 27),Z6286,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2594,Z7058,Z2594,Z2594⟩,⟨Z3550,Z7745,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),Z3837,(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨Z1136,Z5158,Z1136,Z1136⟩,⟨(R u101 Z1891 101),Z6717,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2857,(R Z7248 u99 99),Z2857,Z2857⟩⟩,⟨⟨(R u108 Z606 108),Z4154,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5670,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2147 108),Z6829,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2981 121),Z7406,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z729,(R (R Z4755 u8 8) u72 72),Z729,Z729⟩,⟨Z1496,Z6082,Z1496,Z1496⟩,⟨Z2432,(R Z6950 u99 99),Z2432,Z2432⟩,⟨(R u128 Z3305 128),(R (R Z7576 u21 21) u85 85),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨Z918,(R (R Z4884 u8 8) u72 72),Z918,Z918⟩,⟨(R u91 Z1597 91),(R Z6366 u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2686 116),(R (R Z7097 u21 21) u85 85),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z979 91),Z5067,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u128 Z1650 128),(R (R Z6441 u21 21) u85 85),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2753,Z7150,Z2753,Z2753⟩⟩,⟨⟨Z486,Z3883,Z486,Z486⟩,⟨Z1181,Z5182,Z1181,Z1181⟩,⟨Z1958,(R (R Z6751 u21 21) u85 85),Z1958,Z1958⟩,⟨Z2895,Z7304,Z2895,Z2895⟩⟩,⟨⟨Z669,Z4320,Z669,Z669⟩,⟨(R u27 Z1365 27),(R Z5869 u124 124),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2267 108),Z6887,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3137 121),Z7450,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z766,(R (R Z4800 u8 8) u72 72),Z766,Z766⟩,⟨Z1524,Z6176,Z1524,Z1524⟩,⟨(R u57 Z2490 57),(R Z6983 u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3386,(R (R Z7630 u21 21) u85 85),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3752,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1022 116),Z5093,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1763 u66 66),(R Z6536 u99 99),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2794,Z7192,Z2794,Z2794⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4000 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1206,Z5331,Z1206,Z1206⟩,⟨(R u101 Z2000 101),Z6779,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2930 121),(R (R Z7330 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z685,(R Z4460 u124 124),Z685,Z685⟩,⟨(R u91 Z1391 91),Z5992,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2322 101),Z6909,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u128 Z3188 128),(R (R Z7499 u21 21) u85 85),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4828 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1542,(R (R Z6242 u21 21) u85 85),Z1542,Z1542⟩,⟨Z2573,Z7034,Z2573,Z2573⟩,⟨Z3469,Z7680,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3810,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1108,Z5129,Z1108,Z1108⟩,⟨(R u108 Z1859 108),(R Z6594 u99 99),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2819,(R (R Z7219 u21 21) u85 85),Z2819,Z2819⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4040 u8 8) u72 72) u124 124),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1242,Z5476,Z1242,Z1242⟩,⟨(R u121 Z2093 121),(R (R Z6806 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2948 57),(R Z7365 u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z714,Z4716,Z714,Z714⟩,⟨(R u91 Z1425 91),Z6048,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2395,(R (R Z6933 u21 21) u85 85),Z2395,Z2395⟩,⟨(R u128 Z3247 128),(R Z7537 u99 99),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4861 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1566 27),(R (R Z6300 u21 21) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2618 u52 52),Z7071,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3570,Z7766,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3860,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1140,Z5163,Z1140,Z1140⟩,⟨(R u101 Z1895 101),Z6721,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2863,Z7255,Z2863,Z2863⟩⟩,⟨⟨(R u108 Z610 108),(R Z4178 u124 124),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1329,Z5700,Z1329,Z1329⟩,⟨(R u108 Z2159 108),(R Z6839 u99 99),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7413 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z737,(R (R Z4759 u8 8) u72 72),Z737,Z737⟩,⟨Z1502,Z6093,Z1502,Z1502⟩,⟨(R u46 Z2437 46),Z6957,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨(R u128 (R Z3312 u124 124) 128),(R (R Z7583 u21 21) u85 85),(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨Z927,(R (R Z4888 u8 8) u72 72),Z927,Z927⟩,⟨(R Z1628 u64 64),(R (R Z6402 u21 21) u85 85),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R u116 Z2695 116) u124 124),(R (R Z7105 u21 21) u85 85),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3718,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z989,Z5072,Z989,Z989⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6456,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2762,(R (R Z7175 u21 21) u85 85),Z2762,Z2762⟩⟩,⟨⟨Z498,(R (R Z3974 u8 8) u72 72),Z498,Z498⟩,⟨Z1193,Z5188,Z1193,Z1193⟩,⟨(R u37 Z1962 37),Z6756,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u128 Z2899 128),(R Z7311 u99 99),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z673,Z4336,Z673,Z673⟩,⟨(R u91 Z1378 91),Z5956,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R u108 Z2274 108) u124 124),(R Z6892 u99 99),(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,⟨(R u121 Z3144 121),Z7463,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z772,(R (R Z4804 u8 8) u72 72),Z772,Z772⟩,⟨Z1529,(R (R Z6184 u21 21) u85 85),Z1529,Z1529⟩,⟨(R u121 Z2529 121),Z6996,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3415,Z7641,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,⟨(R u116 Z1028 116),Z5098,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1791 u3 3) u33 33),Z6557,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨Z2801,(R (R Z7202 u21 21) u85 85),Z2801,Z2801⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4008 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1214,Z5385,Z1214,Z1214⟩,⟨(R (R Z2033 u8 8) u38 38),Z6783,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2934 121),Z7335,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u46 Z689 46),Z4532,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u27 Z1395 27),Z6000,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 Z2342 46),Z6917,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R u128 Z3199 128),Z7504,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z804,(R (R Z4834 u8 8) u72 72),Z804,Z804⟩,⟨Z1546,Z6254,Z1546,Z1546⟩,⟨(R u116 Z2580 116),(R (R Z7040 u21 21) u85 85),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3508,Z7695,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z293,Z3817,Z293,Z293⟩,⟨Z1112,(R Z5135 u124 124),Z1112,Z1112⟩,⟨(R u116 Z1863 116),Z6624,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2830,Z7227,Z2830,Z2830⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4048 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1250 u72 72),Z5508,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2117,(R (R Z6810 u21 21) u85 85),Z2117,Z2117⟩,⟨(R u57 Z2952 57),Z7374,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4736 u8 8) u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z1469 u21 21),Z6058,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2412,(R Z6937 u99 99),Z2412,Z2412⟩,⟨Z3263,Z7558,Z3263,Z3263⟩⟩,⟨⟨Z883,(R (R (R Z4865 u8 8) u72 72) u124 124),Z883,Z883⟩,⟨(R u91 Z1580 91),Z6318,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2627 116),(R (R Z7082 u21 21) u85 85),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3589,(R Z7788 u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z352,Z3864,Z352,Z352⟩,⟨(R Z1144 u85 85),Z5170,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1899 101),Z6728,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z7263 u99 99),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z621,Z4254,Z621,Z621⟩,⟨Z1345,Z5755,Z1345,Z1345⟩,⟨Z2181,(R Z6848 u99 99),Z2181,Z2181⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7420 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z752,(R (R Z4764 u8 8) u72 72),Z752,Z752⟩,⟨Z1507,Z6102,Z1507,Z1507⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R (R Z6962 u21 21) u85 85) u99 99),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨(R u128 (R Z3316 u124 124) 128),(R (R Z7589 u21 21) u85 85),(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨(R Z934 u66 66),(R (R (R Z4898 u8 8) u72 72) u124 124),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R Z1632 u64 64),(R (R Z6410 u21 21) u85 85),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R (R u116 Z2699 116) u124 124),Z7113,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3724,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R Z1012 u52 52),Z5081,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1726,Z6484,Z1726,Z1726⟩,⟨Z2771,(R Z7179 u99 99),Z2771,Z2771⟩⟩,⟨⟨(R Z507 u66 66),(R (R Z3982 u8 8) u72 72),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R Z1197 u85 85),Z5192,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1972 37),Z6765,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u116 Z2904 116),Z7318,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z677,Z4356,Z677,Z677⟩,⟨(R u91 Z1382 91),Z5974,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6901,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨Z3158,Z7486,Z3158,Z3158⟩⟩,⟨⟨Z777,(R (R Z4809 u8 8) u72 72),Z777,Z777⟩,⟨Z1534,(R Z6198 u99 99),Z1534,Z1534⟩,⟨Z2548,(R Z7004 u99 99),Z2548,Z2548⟩,⟨Z3433,Z7649,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z176,Z3776,Z176,Z176⟩,⟨Z1032,Z5103,Z1032,Z1032⟩,⟨Z1825,Z6562,Z1825,Z1825⟩,⟨Z2805,Z7207,Z2805,Z2805⟩⟩,⟨⟨Z560,(R (R Z4020 u8 8) u72 72),Z560,Z560⟩,⟨(R Z1224 u8 8),Z5418,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2058,(R (R Z6793 u21 21) u85 85),Z2058,Z2058⟩,⟨(R u121 Z2939 121),Z7343,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z699,Z4614,Z699,Z699⟩,⟨(R u27 Z1399 27),Z6030,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 (R Z2351 u38 38) 46),Z6921,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨(R Z3233 u64 64),Z7512,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z815,(R (R Z4840 u8 8) u72 72),Z815,Z815⟩,⟨Z1551,Z6264,Z1551,Z1551⟩,⟨Z2584,(R Z7044 u99 99),Z2584,Z2584⟩,⟨Z3536,(R Z7703 u99 99),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3829,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1132,Z5148,Z1132,Z1132⟩,⟨(R u37 Z1885 37),Z6713,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2853,Z7235,Z2853,Z2853⟩⟩,⟨⟨Z602,Z4132,Z602,Z602⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5568,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 Z2135 46),Z6818,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u121 Z2977 121),(R (R Z7398 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z725,(R (R Z4751 u8 8) u72 72),Z725,Z725⟩,⟨Z1483,(R Z6066 u99 99),Z1483,Z1483⟩,⟨Z2427,(R (R Z6946 u21 21) u85 85),Z2427,Z2427⟩,⟨(R u128 Z3298 128),(R (R (R Z7569 u21 21) u85 85) u99 99),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z901,(R (R Z4870 u8 8) u72 72),Z901,Z901⟩,⟨(R u91 Z1590 91),(R (R Z6350 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2677 116),(R Z7086 u99 99),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3602,Z7810,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z443 65),Z3874,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1148,Z5174,Z1148,Z1148⟩,⟨(R u101 Z1904 101),(R (R Z6735 u21 21) u85 85),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u128 Z2887 128),Z7284,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨Z645,Z4264,Z645,Z645⟩,⟨Z1353,(R Z5811 u124 124),Z1353,Z1353⟩,⟨(R Z2222 u99 99),Z6858,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),(R Z7425 u99 99),(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z757,(R (R Z4770 u8 8) u72 72),Z757,Z757⟩,⟨Z1511,(R (R Z6120 u21 21) u85 85),Z1511,Z1511⟩,⟨(R u128 Z2469 128),(R (R Z6969 u21 21) u85 85),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3372,(R (R (R Z7597 u21 21) u85 85) u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u27 Z945 27),Z4906,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1640,(R (R Z6417 u21 21) u85 85),Z1640,Z1640⟩,⟨(R u37 Z2708 37),(R Z7128 u99 99),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3691,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z971 91),Z5064,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1647 128),(R (R Z6432 u21 21) u85 85),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u101 Z2734 101),(R Z7142 u99 99),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z475,Z3880,Z475,Z475⟩,⟨(R Z1170 u21 21),Z5179,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1938 101),Z6745,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u116 Z2892 116),Z7297,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z665,Z4312,Z665,Z665⟩,⟨Z1358,Z5816,Z1358,Z1358⟩,⟨(R u108 Z2260 108),Z6881,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3118 57),Z7442,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z763,(R (R Z4789 u8 8) u72 72),Z763,Z763⟩,⟨Z1518,Z6158,Z1518,Z1518⟩,⟨(R u128 (R u108 Z2480 108) 128),Z6979,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,⟨Z3382,(R (R Z7609 u21 21) u85 85),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3747,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1018,Z5087,Z1018,Z1018⟩,⟨(R Z1760 u66 66),Z6514,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R Z2779 u38 38),(R (R Z7189 u21 21) u85 85),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z3994 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1202,Z5308,Z1202,Z1202⟩,⟨(R u101 Z1988 101),Z6771,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2917 57),(R (R Z7324 u21 21) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z682,Z4416,Z682,Z682⟩,⟨(R u91 Z1388 91),Z5982,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2316 101),Z6906,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u46 Z3178 46),(R (R Z7493 u21 21) u85 85),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z789,(R (R Z4815 u8 8) u72 72),Z789,Z789⟩,⟨Z1539,Z6224,Z1539,Z1539⟩,⟨(R u116 Z2568 116),Z7014,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3446,Z7662,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3789,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1095,(R Z5112 u124 124),Z1095,Z1095⟩,⟨(R u116 Z1856 116),(R Z6582 u99 99),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2813,(R (R Z7216 u21 21) u85 85),Z2813,Z2813⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4034 u8 8) u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1232,Z5452,Z1232,Z1232⟩,⟨(R Z2063 u72 72),Z6801,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u121 Z2945 121),Z7359,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z708,(R Z4684 u124 124),Z708,Z708⟩,⟨(R u91 Z1421 91),Z6039,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2388,Z6929,Z2388,Z2388⟩,⟨(R u128 Z3241 128),Z7528,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z826,(R (R (R Z4856 u8 8) u72 72) u124 124),Z826,Z826⟩,⟨(R u27 Z1560 27),Z6294,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2606,Z7065,Z2606,Z2606⟩,⟨Z3551,Z7746,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),Z3854,(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨Z1137,Z5159,Z1137,Z1137⟩,⟨(R u101 Z1892 101),(R (R Z6718 u21 21) u85 85),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2858,Z7249,Z2858,Z2858⟩⟩,⟨⟨(R u108 Z607 108),Z4156,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5676,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2152,(R Z6830 u99 99),Z2152,Z2152⟩,⟨(R u121 Z2982 121),Z7408,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z731,(R (R Z4756 u8 8) u72 72),Z731,Z731⟩,⟨(R Z1498 u85 85),Z6084,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2433,Z6951,Z2433,Z2433⟩,⟨(R u128 Z3306 128),(R (R Z7578 u21 21) u85 85),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z920,(R (R Z4885 u8 8) u72 72),Z920,Z920⟩,⟨(R u91 Z1598 91),Z6382,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2689 116),(R (R (R Z7098 u21 21) u85 85) u99 99),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z980 91),Z5069,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u128 Z1651 128),(R (R Z6442 u21 21) u85 85),(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2755,Z7170,Z2755,Z2755⟩⟩,⟨⟨Z488,Z3884,Z488,Z488⟩,⟨Z1182,(R Z5184 u124 124),Z1182,Z1182⟩,⟨(R u37 Z1959 37),Z6752,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u128 (R u116 Z2896 116) 128),(R (R Z7307 u21 21) u85 85),(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨Z670,Z4324,Z670,Z670⟩,⟨(R u27 Z1371 27),Z5871,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R u108 Z2270 108) u124 124),(R (R Z6888 u21 21) u85 85),(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,⟨(R u121 Z3138 121),(R Z7453 u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z768,(R (R Z4801 u8 8) u72 72),Z768,Z768⟩,⟨Z1526,Z6178,Z1526,Z1526⟩,⟨(R u57 Z2499 57),Z6990,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3388,Z7633,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3754,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1025 116),Z5095,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1773,Z6538,Z1773,Z1773⟩,⟨Z2797,Z7194,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4002 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1208,Z5338,Z1208,Z1208⟩,⟨Z2011,(R (R Z6780 u21 21) u85 85),Z2011,Z2011⟩,⟨(R u121 Z2931 121),Z7332,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u46 Z686 46),Z4506,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1392 91),(R Z5994 u99 99),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2325 u110 110),Z6912,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3193,Z7501,Z3193,Z3193⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4831 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1543,(R (R Z6244 u21 21) u85 85),Z1543,Z1543⟩,⟨Z2577,Z7037,Z2577,Z2577⟩,⟨Z3470,Z7685,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3811,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1109,Z5131,Z1109,Z1109⟩,⟨(R u116 Z1860 116),(R Z6596 u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2821,(R (R Z7222 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4042 u8 8) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1245,(R Z5478 u124 124),Z1245,Z1245⟩,⟨(R u121 Z2100 121),(R (R Z6807 u21 21) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2949 57),(R Z7367 u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z718,(R Z4724 u124 124),Z718,Z718⟩,⟨(R u91 Z1426 91),(R (R Z6050 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2401,Z6934,Z2401,Z2401⟩,⟨Z3251,Z7541,Z3251,Z3251⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4862 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1570 27),Z6304,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2619 u52 52),Z7072,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3572,(R Z7771 u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3861,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1141,Z5164,Z1141,Z1141⟩,⟨(R u101 Z1896 101),(R Z6722 u99 99),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2869,(R Z7257 u99 99),Z2869,Z2869⟩⟩,⟨⟨(R u108 Z611 108),(R Z4180 u124 124),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1330,Z5703,Z1330,Z1330⟩,⟨Z2163,Z6843,Z2163,Z2163⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7414 u21 21) u85 85) u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z739,(R (R Z4761 u8 8) u72 72),Z739,Z739⟩,⟨Z1504,Z6094,Z1504,Z1504⟩,⟨(R u46 Z2439 46),(R (R Z6959 u21 21) u85 85),(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨(R u128 (R Z3313 u124 124) 128),(R (R Z7585 u21 21) u85 85),(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨(R Z930 u66 66),(R (R Z4890 u8 8) u72 72),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R Z1629 u64 64),(R (R Z6404 u21 21) u85 85),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u116 Z2696 116),Z7108,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3719,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1001,Z5073,Z1001,Z1001⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6460 u99 99),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2764,Z7176,Z2764,Z2764⟩⟩,⟨⟨Z501,(R (R Z3976 u8 8) u72 72),Z501,Z501⟩,⟨Z1194,Z5189,Z1194,Z1194⟩,⟨(R u37 Z1969 37),Z6759,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2901,Z7312,Z2901,Z2901⟩⟩,⟨⟨Z674,Z4344,Z674,Z674⟩,⟨(R u91 Z1379 91),Z5962,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u108 Z2275 108) u124 124),Z6893,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,⟨(R u121 Z3149 121),Z7465,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z773,(R (R Z4805 u8 8) u72 72),Z773,Z773⟩,⟨Z1530,Z6188,Z1530,Z1530⟩,⟨(R u121 Z2532 121),Z6998,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3418,(R Z7643 u99 99),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z161,Z3763,Z161,Z161⟩,⟨Z1029,(R Z5099 u124 124),Z1029,Z1029⟩,⟨Z1818,Z6558,Z1818,Z1818⟩,⟨Z2802,Z7203,Z2802,Z2802⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4012 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1216,Z5388,Z1216,Z1216⟩,⟨(R (R Z2034 u8 8) u38 38),Z6785,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2935 121),Z7338,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u46 Z690 46),Z4554,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u27 Z1396 27),Z6010,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 Z2345 46),Z6918,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3202,Z7507,Z3202,Z3202⟩⟩,⟨⟨Z806,(R (R Z4836 u8 8) u72 72),Z806,Z806⟩,⟨Z1547,Z6256,Z1547,Z1547⟩,⟨(R u116 Z2581 116),Z7041,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3509,(R Z7697 u99 99),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z3823,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨Z1113,Z5136,Z1113,Z1113⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6678,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2839,Z7228,Z2839,Z2839⟩⟩,⟨⟨Z596,Z4052,Z596,Z596⟩,⟨(R Z1251 u72 72),Z5530,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u46 Z2122 46),(R (R Z6813 u21 21) u85 85),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u57 Z2953 57),Z7375,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4737 u8 8) u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1470,Z6060,Z1470,Z1470⟩,⟨Z2414,Z6938,Z2414,Z2414⟩,⟨(R u128 Z3292 128),Z7564,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z894,(R (R Z4866 u8 8) u72 72),Z894,Z894⟩,⟨(R u91 Z1584 91),Z6320,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2646 u99 99),Z7083,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3591,(R Z7789 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),Z3866,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1145 u85 85),Z5171,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1901 101),Z6729,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2884 u52 52) u64 64),Z7267,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4256,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1347,Z5777,Z1347,Z1347⟩,⟨(R Z2193 u44 44),(R Z6851 u99 99),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R Z7421 u21 21) u85 85),(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z753,(R (R (R Z4765 u8 8) u72 72) u124 124),Z753,Z753⟩,⟨Z1508,Z6106,Z1508,Z1508⟩,⟨(R u108 Z2466 108),(R (R Z6963 u21 21) u85 85),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3339,(R (R Z7592 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨(R Z935 u66 66),(R (R Z4899 u8 8) u72 72),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1634,(R (R Z6412 u21 21) u85 85),Z1634,Z1634⟩,⟨Z2700,Z7115,Z2700,Z2700⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3742,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R Z1013 u52 52),Z5082,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u2 Z1732 2),Z6488,(R u2 Z1732 2),(R u2 Z1732 2)⟩,⟨(R Z2774 u38 38),Z7180,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z509 u66 66),(R (R Z3984 u8 8) u72 72),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R Z1198 u85 85),Z5233,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1973 37),(R (R Z6766 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u128 Z2905 128),(R (R Z7320 u21 21) u85 85),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u46 Z678 46),(R Z4360 u124 124),(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u91 Z1383 91),Z5976,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6902,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u46 Z3166 46),(R (R Z7489 u21 21) u85 85),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z780,(R (R (R Z4810 u8 8) u72 72) u124 124),Z780,Z780⟩,⟨Z1535,Z6202,Z1535,Z1535⟩,⟨Z2558,(R Z7006 u99 99),Z2558,Z2558⟩,⟨Z3437,Z7650,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z187,Z3780,Z187,Z187⟩,⟨(R u116 Z1033 116),Z5106,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1831,Z6563,Z1831,Z1831⟩,⟨Z2806,Z7210,Z2806,Z2806⟩⟩,⟨⟨Z565,(R (R Z4022 u8 8) u72 72),Z565,Z565⟩,⟨(R Z1225 u8 8),Z5421,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2059 u72 72),Z6794,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z2941 121),(R Z7344 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z700,Z4616,Z700,Z700⟩,⟨(R u27 Z1400 27),Z6034,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6922,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R Z3234 u64 64),(R Z7513 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z819,(R (R Z4842 u8 8) u72 72),Z819,Z819⟩,⟨Z1553,Z6274,Z1553,Z1553⟩,⟨Z2586,Z7050,Z2586,Z2586⟩,⟨Z3539,(R Z7733 u99 99),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z300,Z3830,Z300,Z300⟩,⟨Z1133,Z5150,Z1133,Z1133⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z6714,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2854,Z7238,Z2854,Z2854⟩⟩,⟨⟨Z603,Z4134,Z603,Z603⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5584 u124 124),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 Z2136 46),Z6819,(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R u121 Z2978 121),Z7400,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z726,(R (R Z4752 u8 8) u72 72),Z726,Z726⟩,⟨Z1489,(R Z6068 u99 99),Z1489,Z1489⟩,⟨Z2429,Z6947,Z2429,Z2429⟩,⟨(R u128 Z3299 128),(R (R Z7570 u21 21) u85 85),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨Z910,(R (R Z4872 u8 8) u72 72),Z910,Z910⟩,⟨(R u91 Z1591 91),(R (R Z6352 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2680 116),Z7092,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3613,Z7815,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z450 65),Z3875,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1154,(R Z5175 u124 124),Z1154,Z1154⟩,⟨(R u101 Z1932 101),Z6736,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2888,Z7290,Z2888,Z2888⟩⟩,⟨⟨Z647,Z4292,Z647,Z647⟩,⟨Z1354,Z5812,Z1354,Z1354⟩,⟨(R u108 Z2251 108),Z6860,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3105,Z7426,Z3105,Z3105⟩⟩,⟨⟨Z758,(R (R Z4784 u8 8) u72 72),Z758,Z758⟩,⟨Z1512,Z6130,Z1512,Z1512⟩,⟨Z2470,Z6972,Z2470,Z2470⟩,⟨Z3373,(R (R (R Z7600 u21 21) u85 85) u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u27 Z954 27),Z4975,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u128 Z1641 128),(R (R Z6418 u21 21) u85 85),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u37 Z2714 37),Z7129,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31279 ok31279)
