import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s32287 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113643491687329514818043960) (lf 720657309608706068) (lf 57349)) (node (lf 53328528777241) (lf 878294296514854936) (lf 53328528777241) (lf 53328528777241)) (node (lf 1126004372998078618) (lf 1144030866671910996) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245099679) (lf 837768495059386420) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 7379454317793297612932) (lf 70926889525313) (lf 6493992592248802672672) (lf 7379454317793297612932)) (node (lf 15503532199) (lf 864777999202385950) (lf 15503532199) (lf 15503532199)) (node (lf 1153027619828400288) (lf 954846689523761176) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1099005867797004452) (lf 8855473108646722584676) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 5838725143) (lf 3293467) (lf 118759067680816) (lf 5838725143)) (node (lf 3288702989) (lf 117660831105068) (lf 3288702989) (lf 3288702989)) (node (lf 62128917192777) (lf 8412553052910864777244) (lf 62128917192777) (lf 62128917192777)) (node (lf 136905372803241) (lf 9127460872) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 15944730714125) (lf 3375445) (lf 1071984262045827152) (lf 15944730714125)) (node (lf 1080969475564880040) (lf 1008908580441292858) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 66526426865689) (lf 8855337967672552390696) (lf 66526426865689) (lf 66526426865689)) (node (lf 70926084186193) (lf 990888681219162124) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 1204363) (lf 1153058409375531192) (lf 120956211920916) (lf 1204363)) (node (lf 106113677893785) (lf 1026904287253135384) (lf 106113677893785) (lf 106113677893785)) (node (lf 8389140525) (lf 1026943873429831776) (lf 8389140525) (lf 8389140525)) (node (lf 70925010329681) (lf 8265042167208377647162) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 11879587983) (lf 141303956119745) (lf 1044923081460154400) (lf 11879587983)) (node (lf 89464347826477860678582308) (lf 1116979578335592478) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8486430125394151096454) (lf 9371954879332323426328) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777095) (lf 12013928496) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 48929945329673) (lf 3408169) (lf 8781695110963702595632) (lf 48929945329673)) (node (lf 91277957943850287122169894) (lf 864786795295408174) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510330785941) (lf 9150548916650155622428) (lf 121510330785941) (lf 121510330785941)) (node (lf 15772442795) (lf 891790796242665484) (lf 15772442795) (lf 15772442795))) (node (node (lf 88521223397525) (lf 3490145) (lf 88521223397525) (lf 88521223397525)) (node (lf 1098979476296319140) (lf 963877535526600768) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136904298930389) (lf 1144006672785571880) (lf 136904298930389) (lf 136904298930389)) (node (lf 132507057856689) (lf 120952453726220) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1006706695) (lf 70927023726687) (lf 6272613645666841002010) (lf 1006706695)) (node (lf 15235113123) (lf 107212853051420) (lf 15235113123) (lf 15235113123)) (node (lf 4228243487) (lf 1117018065000661092) (lf 4228243487) (lf 4228243487)) (node (lf 123710025212065) (lf 9150666030031676768320) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 14161207443) (lf 3547567) (lf 122056797306916) (lf 14161207443)) (node (lf 128105521160329) (lf 900827139132686376) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502125705) (lf 8855193845887406506012) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129454243913) (lf 693629111150673928) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 101715094446217) (lf 3309873) (lf 120960775323736) (lf 101715094446217)) (node (lf 7010555477762724118670) (lf 1116988374428614702) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 103367511405016791359471638) (lf 8264898036627138740254) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826438291503) (lf 84667764260876) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 52231030448159) (lf 3375473) (lf 52231030448159) (lf 52231030448159)) (node (lf 1564823) (lf 954873085252239432) (lf 1564823) (lf 1564823)) (node (lf 16846135515) (lf 105561438289964) (lf 16846135515) (lf 16846135515)) (node (lf 2056419) (lf 1071986461069115404) (lf 2056419) (lf 2056419)))) (node (node (node (lf 40134926082057) (lf 1148555359906676926) (lf 8707655920994969059354) (lf 40134926082057)) (node (lf 125906229469349) (lf 1035913685531148316) (lf 125906229469349) (lf 125906229469349)) (node (lf 8657575985) (lf 131954482577520) (lf 8657575985) (lf 8657575985)) (node (lf 8634112179769926238370) (lf 8855464086054305038408) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 99516339626131) (lf 3260687) (lf 11409162282) (lf 99516339626131)) (node (lf 1053944579064422538) (lf 107213659013160) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1794187) (lf 1144000075715149852) (lf 1794187) (lf 1794187)) (node (lf 136904835916005) (lf 8559955857719852957704) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1270046982769180699) (lf 3547567) (lf 140753058660456) (lf 1270046982769180699)) (node (lf 62126769446953) (lf 1035926879670681652) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777753) (lf 8855473070163815612446) (lf 1777753) (lf 1777753)) (node (lf 8855513644349823500462) (lf 792723697592205324) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 122606218076303) (lf 3391869) (lf 122606218076303) (lf 122606218076303)) (node (lf 12416622745) (lf 1144024269602144328) (lf 12416622745) (lf 12416622745)) (node (lf 121510666338460) (lf 1080990361923141676) (lf 121510666338460) (lf 121510666338460)) (node (lf 16712114389) (lf 9530114062) (lf 16712114389) (lf 16712114389))))) (node (node (node (node (lf 286727) (lf 141303956283577) (lf 90169885884436) (lf 286727)) (node (lf 10625756950164884652056) (lf 810731505138958360) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362559533) (lf 1026938375871692886) (lf 4362559533) (lf 4362559533)) (node (lf 9371954918371161194654) (lf 8855301945472603127860) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1206988891270258692) (lf 70926620958785) (lf 8191120068630932701216) (lf 1206988891270258692)) (node (lf 15503581351) (lf 954849991749959710) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 1116976278525018136) (lf 1630279) (lf 1630279)) (node (lf 61029942616163) (lf 1117024657305698416) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 14429659287) (lf 3522847) (lf 129754184122416) (lf 14429659287)) (node (lf 7315234853) (lf 125357412614188) (lf 7315234853) (lf 7315234853)) (node (lf 14698586323) (lf 9371783744745506291740) (lf 14698586323) (lf 14698586323)) (node (lf 9150666052579048063144) (lf 127552476479496) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 51129237069837) (lf 3359063) (lf 8560289170271767347292) (lf 51129237069837)) (node (lf 417827) (lf 1035930178205564986) (lf 417827) (lf 417827)) (node (lf 66526426767385) (lf 9150593959243499175976) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926084153393) (lf 1071953475719790604) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 1597587) (lf 8523833403) (lf 972858889278717972) (lf 1597587)) (node (lf 123708011454621) (lf 1080947482781679640) (lf 123708011454621) (lf 123708011454621)) (node (lf 8389042205) (lf 1080987068958376032) (lf 8389042205) (lf 8389042205)) (node (lf 70925010313305) (lf 7822320312737077985344) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 11812323464) (lf 1157564758855778496) (lf 8707854082677108604960) (lf 11812323464)) (node (lf 89464347826477860678565896) (lf 1144021518340046878) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 48933703852103) (lf 7895918118056491204636) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143297191) (lf 1466448) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 84628054252196339615170568) (lf 3522857) (lf 122059079008326) (lf 84628054252196339615170568)) (node (lf 97318524510351) (lf 954858787842981934) (lf 97318524510351) (lf 97318524510351)) (node (lf 134705007206549) (lf 1008892086760243228) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722662957) (lf 792714901499052044) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 87971467575444) (lf 3391845) (lf 87971467575444) (lf 87971467575444)) (node (lf 516153) (lf 1026927930309902400) (lf 516153) (lf 516153)) (node (lf 136904298930377) (lf 1080959575597105196) (lf 136904298930377) (lf 136904298930377)) (node (lf 1153054011731804336) (lf 990910671452045324) (lf 1153054011731804336) (lf 1153054011731804336)))) (node (node (node (lf 4764852231) (lf 141304358985967) (lf 8191075029336124031002) (lf 4764852231)) (node (lf 55528357437477) (lf 878304192388087836) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575599) (lf 1144039662764933220) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474265) (lf 9372062987713613070400) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 29139004497941) (lf 3227913) (lf 1062939679261327396) (lf 29139004497941)) (node (lf 8560118009301034123400) (lf 963877533915988008) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 118760746303624) (lf 783712100156801052) (lf 118760746303624) (lf 118760746303624)) (node (lf 57731273269289) (lf 1044909887320064008) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 119307817394313) (lf 3506485) (lf 130856380121176) (lf 119307817394313)) (node (lf 8781505959783715618958) (lf 1144021519413788718) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122610110881991) (lf 1116979577059901470) (lf 122610110881991) (lf 122610110881991)) (node (lf 13503584177088541540398) (lf 1044919782924828684) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 86441664369572614550765582) (lf 3359091) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362543157) (lf 1008916280780783688) (lf 4362543157) (lf 4362543157)) (node (lf 14967070875) (lf 1026930672914726956) (lf 14967070875) (lf 14967070875)) (node (lf 1859763) (lf 8117234003248553295886) (lf 1859763) (lf 1859763)))) (node (node (node (lf 79791760605869319544422404) (lf 70927023841377) (lf 127553684439066) (lf 79791760605869319544422404)) (node (lf 1026919682362613922) (lf 1116978478823964700) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 106115691323553) (lf 136352529088632) (lf 106115691323553) (lf 106115691323553)) (node (lf 107598678076773038304280612) (lf 9150666034429723279432) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 99516071190661) (lf 3227925) (lf 130853293113386) (lf 99516071190661)) (node (lf 3288703019) (lf 107214061027372) (lf 3288703019) (lf 3288703019)) (node (lf 893009) (lf 8855220867485170778140) (lf 893009) (lf 893009)) (node (lf 132506789404873) (lf 8559982879317617229832) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 102815008776339) (lf 3293511) (lf 8560289158177139441734) (lf 102815008776339)) (node (lf 11216124835161333678120) (lf 1116991672963498036) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 48934106603545) (lf 1116985074618040360) (lf 48934106603545) (lf 48934106603545)) (node (lf 1974385) (lf 1062939679260966924) (lf 1974385) (lf 1974385))) (node (node (lf 8191075032088930599054) (lf 3383707) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16711688377) (lf 1008922877850550356) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 1144050653250650156) (lf 53332690001951) (lf 53332690001951)) (node (lf 16443416757) (lf 130851414065166) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1138821) (lf 141303956185305) (lf 765693305882492948) (lf 1138821)) (node (lf 10805829789) (lf 900803497686532120) (lf 10805829789) (lf 10805829789)) (node (lf 8389091381) (lf 1080981571400237142) (lf 8389091381) (lf 8389091381)) (node (lf 1843297) (lf 8855446060660679245876) (lf 1843297) (lf 1843297))) (node (node (lf 148437157003279) (lf 116061638510494949099438144) (lf 10738073632) (lf 148437157003279)) (node (lf 22542605918217) (lf 1008893187278503966) (lf 22542605918217) (lf 22542605918217)) (node (lf 1468220762355195910) (lf 9150449835259330035736) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 57731273252903) (lf 12013600776) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14429708439) (lf 3277089) (lf 990888681219424304) (lf 14429708439)) (node (lf 26941189349391) (lf 136348770959404) (lf 26941189349391) (lf 26941189349391)) (node (lf 1744981) (lf 8486403079600620503068) (lf 1744981) (lf 1744981)) (node (lf 9150666052578913616040) (lf 1044909887320621064) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 51129505521685) (lf 3162463) (lf 8707908159957497610334) (lf 51129505521685)) (node (lf 1466531) (lf 102263910531130) (lf 1466531) (lf 1466531)) (node (lf 119311441764505) (lf 8855464068462118993960) (lf 119311441764505) (lf 119311441764505)) (node (lf 111225898279995991730552880) (lf 14764703756) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 1409359877) (lf 16846250171) (lf 1062930883168305172) (lf 1409359877)) (node (lf 15101075617) (lf 83572212858904) (lf 15101075617) (lf 15101075617)) (node (lf 1564735) (lf 123158389555296) (lf 1564735) (lf 1564735)) (node (lf 70925010280529) (lf 9150485886046581620800) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 1204243) (lf 3162371) (lf 96768029491236) (lf 1204243)) (node (lf 128104447402121) (lf 878297596123529256) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964745) (lf 711654511353249820) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071984270166769830) (lf 14765416540) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 84122774184073) (lf 3260715) (lf 140750776959046) (lf 84122774184073)) (node (lf 131404458762415) (lf 1008901983371526190) (lf 131404458762415) (lf 131404458762415)) (node (lf 1098999269653364884) (lf 8855473069064303984668) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 131957302051044) (lf 990873288056143884) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 120956816408724) (lf 3408231) (lf 120956816408724) (lf 120956816408724)) (node (lf 1515699) (lf 1080971125838446656) (lf 1515699) (lf 1515699)) (node (lf 9150593986187843240136) (lf 1008905279020367916) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 1007715) (lf 1044956066809085964) (lf 1007715) (lf 1007715)))) (node (node (node (lf 11208302727) (lf 141304358756543) (lf 6493992588950267789338) (lf 11208302727)) (node (lf 88255274414894044227608610) (lf 900827138327379996) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325087) (lf 1117019164512288870) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214564942040) (lf 9371900862525073948744) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 83417800140907063963435012) (lf 3178765) (lf 96768432144426) (lf 83417800140907063963435012)) (node (lf 10994520702001000833058) (lf 1026927928699289640) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 127557845983368) (lf 900805692213264412) (lf 127557845983368) (lf 127557845983368)) (node (lf 66527500738633) (lf 8559928836122088685576) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7969714099905612644488) (lf 3473719) (lf 130856648556636) (lf 7969714099905612644488)) (node (lf 35737416622125) (lf 900818890849321012) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609976631447) (lf 8265006123018195828766) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507192058031) (lf 765699900402040844) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 122606352326811) (lf 3408249) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362543145) (lf 1035937878545055816) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057749) (lf 1117009263874179116) (lf 68725987057749) (lf 68725987057749)) (node (lf 8121131109) (lf 8707601871202370748430) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 92919001325703) (lf 70927023808577) (lf 1044919782925271066) (lf 92919001325703)) (node (lf 1026919682362613892) (lf 1144000076588236828) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 141300197695665) (lf 139651063988348) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108474425509) (lf 9150593984532266614870) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 7822122132367603810436) (lf 3408153) (lf 9445705836725881471018) (lf 7822122132367603810436)) (node (lf 24741897609229) (lf 107214866432044) (lf 24741897609229) (lf 24741897609229)) (node (lf 892941) (lf 6862999529118679597084) (lf 892941) (lf 892941)) (node (lf 128108608430249) (lf 8560027915313891016712) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 8043618172539944263818) (lf 3490121) (lf 1153040260453302352) (lf 8043618172539944263818)) (node (lf 132503030849705) (lf 1144013270727770164) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526426882121) (lf 9150422822457658785832) (lf 66526426882121) (lf 66526426882121)) (node (lf 70926084202601) (lf 990885382684229644) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 8191210140077751713934) (lf 3506559) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1531963) (lf 1035944475614822484) (lf 1531963) (lf 1531963)) (node (lf 1576312652513853470) (lf 8855301942174068244526) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 974935) (lf 8707908115977032499214) (lf 974935) (lf 974935))))) (node (node (node (node (lf 1138823) (lf 1153058410180968664) (lf 8117360107336654782484) (lf 1138823)) (node (lf 12953329823) (lf 963853892469833752) (lf 12953329823) (lf 12953329823)) (node (lf 4362510381) (lf 117660831416406) (lf 4362510381) (lf 4362510381)) (node (lf 53332690051105) (lf 8265006138411358617658) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 13892968591) (lf 141304358904001) (lf 127554087092256) (lf 13892968591)) (node (lf 57727649128485) (lf 1035914785042776094) (lf 57727649128485) (lf 57727649128485)) (node (lf 118210990497927) (lf 9150485864056349065240) (lf 118210990497927) (lf 118210990497927)) (node (lf 108203214755541699262988326) (lf 12013142028) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 18143619768341) (lf 3227941) (lf 8191345257408394657840) (lf 18143619768341)) (node (lf 61027123585067) (lf 139647305891884) (lf 61027123585067) (lf 61027123585067)) (node (lf 12544308436063486623764) (lf 9371846795140289593372) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 15906726059) (lf 8560280116893024223240) (lf 15906726059) (lf 15906726059))) (node (node (lf 1946329101) (lf 3318163) (lf 1946329101) (lf 1946329101)) (node (lf 93091568007182266614972436) (lf 900827140743299136) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 136903762043081) (lf 1035920281594282024) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303419363561) (lf 15972810764) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 2483200005) (lf 8658067549) (lf 8707854076080038838292) (lf 2483200005)) (node (lf 11208532131) (lf 878288799225069596) (lf 11208532131) (lf 11208532131)) (node (lf 8523358271) (lf 1035953271707844708) (lf 8523358271) (lf 8523358271)) (node (lf 106390194929471084095537184) (lf 8855446067257749012544) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 10134659219) (lf 3416479) (lf 108862657576996) (lf 10134659219)) (node (lf 101716168319113) (lf 878304193193394216) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874249) (lf 7084306414808068325404) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755045) (lf 15570231400) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 119307280507017) (lf 3178801) (lf 15570108496) (lf 119307280507017)) (node (lf 131404458746027) (lf 1035923581135798318) (lf 131404458746027) (lf 131404458746027)) (node (lf 52232641470535) (lf 9372026939125384740892) (lf 52232641470535) (lf 52232641470535)) (node (lf 1957999) (lf 765696601867108364) (lf 1957999) (lf 1957999))) (node (node (lf 18144022454287) (lf 3260783) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564851) (lf 107215269625920) (lf 1564851) (lf 1564851)) (node (lf 9150593986187843141784) (lf 864793387331960876) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2056437) (lf 1062971565098647564) (lf 2056437) (lf 2056437)))) (node (node (node (lf 13355835527) (lf 1153061709118554334) (lf 7969759136447480545306) (lf 13355835527)) (node (lf 88255274414894044227608580) (lf 963877533110681628) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325151) (lf 1144040762276560998) (lf 17114325151) (lf 17114325151)) (node (lf 15504023779) (lf 9150593976835685220424) (lf 15504023779) (lf 15504023779))) (node (node (lf 83418980840616371454885892) (lf 3293453) (lf 8191147095726255112234) (lf 83418980840616371454885892)) (node (lf 1342104577880973346) (lf 1080971124227833896) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1695883) (lf 1035913683047645212) (lf 1695883) (lf 1695883)) (node (lf 66528037642281) (lf 81372987424776) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1269787) (lf 3309885) (lf 130856782774366) (lf 1269787)) (node (lf 62126769446959) (lf 963877534721294388) (lf 62126769446959) (lf 62126769446959)) (node (lf 999917878962176150) (lf 9150485867354883948574) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 131407411994799) (lf 990879885126008844) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 122606352326799) (lf 3506553) (lf 122606352326799) (lf 122606352326799)) (node (lf 8120639529) (lf 1117002671837872200) (lf 8120639529) (lf 8120639529)) (node (lf 123709890928797) (lf 1117015860944044076) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389566549) (lf 96766553096206) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 11342651529) (lf 70926889590897) (lf 8560280126788628873242) (lf 11342651529)) (node (lf 6912598055) (lf 107212987269150) (lf 6912598055) (lf 6912598055)) (node (lf 1153027620231119024) (lf 711652312329994264) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 134705812644005) (lf 9372026976508780085344) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7822230220957885309060) (lf 3522841) (lf 8707863095373921501226) (lf 7822230220957885309060)) (node (lf 59926403964941) (lf 109964249595948) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040845519) (lf 810733703155580956) (lf 16040845519) (lf 16040845519)) (node (lf 136904835899593) (lf 8191120055436793167880) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 18143888236565) (lf 3244369) (lf 1062971565098647632) (lf 18143888236565)) (node (lf 12953460905) (lf 900822189384204346) (lf 12953460905) (lf 12953460905)) (node (lf 66526963769429) (lf 9371810772940340330536) (lf 66526963769429) (lf 66526963769429)) (node (lf 70926084202545) (lf 11811553292) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 53328528793629) (lf 878287699444989976) (lf 53328528793629) (lf 53328528793629)) (node (lf 105015911211163) (lf 1117009268907638868) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862871) (lf 8855446057362144362542) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926621024313) (lf 8117261028144852451348) (lf 70926621024313) (lf 70926621024313)))))) (node (node (node (node (node (lf 155653) (lf 113643749955258445145505848) (lf 8117288049742616723476) (lf 155653)) (node (lf 53330676293661) (lf 83572212203544) (lf 53330676293661) (lf 53330676293661)) (node (lf 1126002723126591642) (lf 1008923973604081750) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140202699579551) (lf 7379562419573154644020) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1171595) (lf 70926889394241) (lf 738678305187987488) (lf 1171595)) (node (lf 11745419427) (lf 878307491057238046) (lf 11745419427) (lf 11745419427)) (node (lf 1630403) (lf 1008889885857513496) (lf 1630403) (lf 1630403)) (node (lf 1099008066820260004) (lf 9150621013826612281444) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 84023517438318590189256710) (lf 3359007) (lf 120958090969136) (lf 84023517438318590189256710)) (node (lf 7315267629) (lf 123154631229484) (lf 7315267629) (lf 7315267629)) (node (lf 1513271053890756680) (lf 8855274910680699322396) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132506789159081) (lf 118756383326216) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1946378261) (lf 3391829) (lf 8191345279398627213400) (lf 1946378261)) (node (lf 1466419) (lf 1008913531397734458) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 9150485872852442087464) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926084186161) (lf 999895880608120844) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 1335435) (lf 2056315) (lf 127553281785876) (lf 1335435)) (node (lf 123705863938201) (lf 1026927927625547800) (lf 123705863938201) (lf 123705863938201)) (node (lf 8389140509) (lf 1035951068926492768) (lf 8389140509) (lf 8389140509)) (node (lf 53332689952801) (lf 8855337977568157040698) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 11879587977) (lf 141303419248833) (lf 1153009474127659040) (lf 11879587977)) (node (lf 89464347790445215167578120) (lf 1116999920575774750) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 8486466154191170060422) (lf 711654505984540700) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777063) (lf 13288128563) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 31338296188937) (lf 3424553) (lf 13288210502) (lf 31338296188937)) (node (lf 91277957943850287122137102) (lf 878307492130979886) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134705007239381) (lf 9371909845535072895004) (lf 134705007239381) (lf 134705007239381)) (node (lf 16846250155) (lf 78070694395916) (lf 16846250155) (lf 16846250155))) (node (node (lf 121506840682651) (lf 3514795) (lf 121506840682651) (lf 121506840682651)) (node (lf 1098979476296319124) (lf 1008911878976176192) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709622493337) (lf 837765192095219756) (lf 123709622493337) (lf 123709622493337)) (node (lf 141303419347121) (lf 122052099571724) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 4764803079) (lf 115457138711704186634747966) (lf 6493974574551758274586) (lf 4764803079)) (node (lf 8338730055520019054755) (lf 783712106397941788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523341871) (lf 125353654714468) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490649) (lf 1080969472007602240) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 14161240211) (lf 3383707) (lf 127554355527716) (lf 14161240211)) (node (lf 6789194545579406164104) (lf 954855489308098600) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595147913) (lf 9150341751067296202780) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129454243881) (lf 738665108095467528) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 119307280490633) (lf 3326257) (lf 122060286967896) (lf 119307280490633)) (node (lf 8781505959783715651750) (lf 1116999921649516590) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215052822) (lf 9150341752166807830558) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1648386740367253606) (lf 972862187813158924) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 52228882915343) (lf 3441009) (lf 52228882915343) (lf 52228882915343)) (node (lf 1368215) (lf 963880280748900424) (lf 1368215) (lf 1368215)) (node (lf 14832853147) (lf 1144019866924613676) (lf 14832853147) (lf 14832853147)) (node (lf 2056403) (lf 1153051255569743884) (lf 2056403) (lf 2056403)))) (node (node (node (lf 9740061028098481635332) (lf 2105473) (lf 108861986488346) (lf 9740061028098481635332)) (node (lf 125905424130181) (lf 1035935127148740636) (lf 125905424130181) (lf 125905424130181)) (node (lf 8657575969) (lf 1144046256076603504) (lf 8657575969) (lf 8657575969)) (node (lf 1876069) (lf 9150611991234194735176) (lf 1876069) (lf 1876069))) (node (node (lf 117108525670547) (lf 3293455) (lf 122057199960106) (lf 117108525670547)) (node (lf 1053944578863022218) (lf 1144006673658003496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1925259) (lf 6862972507520915324956) (lf 1925259) (lf 1925259)) (node (lf 128108608659657) (lf 6272586614173472079880) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1270046982634954770) (lf 3162439) (lf 130857722298476) (lf 1270046982634954770)) (node (lf 11215908654132681343016) (lf 1035935128759353396) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 53332287348821) (lf 9150666011339979096094) (lf 53332287348821) (lf 53332287348821)) (node (lf 9372026984762365821102) (lf 11006148620) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 122606218043535) (lf 3416479) (lf 122606218043535) (lf 122606218043535)) (node (lf 16711622837) (lf 963886877818667092) (lf 16711622837) (lf 16711622837)) (node (lf 123160135106716) (lf 1117024657037197356) (lf 123160135106716) (lf 123160135106716)) (node (lf 16712114357) (lf 118756785979406) (lf 16712114357) (lf 16712114357))))) (node (node (node (node (lf 286739) (lf 136905641238745) (lf 738671708118220820) (lf 286739)) (node (lf 10625756967207516225564) (lf 837753102903230488) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8389140539) (lf 1035945571368353878) (lf 8389140539) (lf 8389140539)) (node (lf 9371954918371161129118) (lf 864790092823658548) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1171471) (lf 70926084087873) (lf 8560054950105794822176) (lf 1171471)) (node (lf 15503515783) (lf 954870333990141982) (lf 15503515783) (lf 15503515783)) (node (lf 56630687899719) (lf 83571205570584) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273482311) (lf 9372063014101892137072) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 10671546515) (lf 3178785) (lf 130853695766576) (lf 10671546515)) (node (lf 59926403915789) (lf 126456924258348) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698602707) (lf 7379562406379015110684) (lf 14698602707) (lf 14698602707)) (node (lf 8855486620552901755048) (lf 129751499767816) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 6241361947) (lf 3408215) (lf 8781650099156684619868) (lf 6241361947)) (node (lf 417811) (lf 1080966174479351866) (lf 417811) (lf 417811)) (node (lf 123709622509781) (lf 1008898683830009896) (lf 123709622509781) (lf 123709622509781)) (node (lf 62129454063665) (lf 13288128524) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1597603) (lf 17114816747) (lf 990873288056635412) (lf 1597603)) (node (lf 12953329817) (lf 1080971123154092056) (lf 12953329817) (lf 12953329817)) (node (lf 8388976669) (lf 1117015862219309152) (lf 8388976669) (lf 8388976669)) (node (lf 70925010313297) (lf 8265042170506912530496) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 11812470926) (lf 1157564758318907584) (lf 8781641058972081029152) (lf 11812470926)) (node (lf 97318121824421) (lf 92368305225768) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874311) (lf 8264852999531353325596) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071984270166999238) (lf 974928) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 84628054252200188107210760) (lf 3162411) (lf 127556637229126) (lf 84628054252200188107210760)) (node (lf 131403519221931) (lf 954870335063883822) (lf 131403519221931) (lf 131403519221931)) (node (lf 1098999269854716114) (lf 9371954881531346681884) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727060930605) (lf 9932275724) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 990879889489084564) (lf 3424613) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 466967) (lf 1035933476740448320) (lf 466967) (lf 466967)) (node (lf 123709622395033) (lf 1116988373152940076) (lf 123709622395033) (lf 123709622395033)) (node (lf 1153054011597586608) (lf 999917870841004044) (lf 1153054011597586608) (lf 1153054011597586608)))) (node (node (node (lf 4764917767) (lf 141304358985951) (lf 8560009910810986151962) (lf 4764917767)) (node (lf 55528894308389) (lf 864776899690758172) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575583) (lf 1080990363735162982) (lf 12953575583) (lf 12953575583)) (node (lf 123709890961569) (lf 1144019866925105216) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 46731190542357) (lf 3260681) (lf 1153011673150914596) (lf 46731190542357)) (node (lf 8560118009301034107016) (lf 1008898684836642856) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 127556839325832) (lf 810733698323677212) (lf 127556839325832) (lf 127556839325832)) (node (lf 66528037642341) (lf 5460875831733246869512) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 119309428072601) (lf 3359031) (lf 122060555403356) (lf 119309428072601)) (node (lf 8781505959233624260750) (lf 878304193998700596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122610110881943) (lf 1144001175226777630) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192090855) (lf 1062934181702746124) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 88521357615255) (lf 3391859) (lf 88521357615255) (lf 88521357615255)) (node (lf 3825639465) (lf 1026930675532202056) (lf 3825639465) (lf 3825639465)) (node (lf 14698569883) (lf 1117002666804314156) (lf 14698569883) (lf 14698569883)) (node (lf 1126034062429536434) (lf 8559955861018387841038) (lf 1126034062429536434) (lf 1126034062429536434)))) (node (node (node (lf 9740205152083657170950) (lf 70927023841345) (lf 129752707727386) (lf 9740205152083657170950)) (node (lf 1026913085091496068) (lf 1116999920441557020) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 141300197744817) (lf 1144050654123114616) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134568226422340206628) (lf 1080973870054113352) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 117110136316053) (lf 3277077) (lf 891806190077001770) (lf 117110136316053)) (node (lf 26941055131661) (lf 98965375057964) (lf 26941055131661) (lf 26941055131661)) (node (lf 663565) (lf 9150368772665060474908) (lf 663565) (lf 663565)) (node (lf 132506789404841) (lf 87970057289736) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 120409073901723) (lf 3342663) (lf 990910671452045392) (lf 120409073901723)) (node (lf 11216124835161333661736) (lf 1116999922052169780) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 53332287348809) (lf 8264925063722461151272) (lf 53332287348809) (lf 53332287348809)) (node (lf 62129856946281) (lf 792726996127137804) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8191210140627843104918) (lf 3408255) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416524441) (lf 1026937272601968724) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 139646433460268) (lf 69825498701855) (lf 69825498701855)) (node (lf 991351) (lf 1044913185855504398) (lf 991351) (lf 991351))))) (node (node (node (node (lf 1204357) (lf 141303956185273) (lf 8117333085738890510356) (lf 1204357)) (node (lf 106113677910173) (lf 900827138058944536) (lf 106113677910173) (lf 106113677910173)) (node (lf 3959791645) (lf 1117010364661170262) (lf 3959791645) (lf 3959791645)) (node (lf 53332690051161) (lf 9150593965840568942644) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 1215997190170861574) (lf 141304358969585) (lf 118757993938976) (lf 1215997190170861574)) (node (lf 57727112241161) (lf 1008913529518686238) (lf 57727112241161) (lf 57727112241161)) (node (lf 1468229558448218118) (lf 7896107267041817853976) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 61029808365639) (lf 417804) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 14429642887) (lf 3326241) (lf 999895880608383024) (lf 14429642887)) (node (lf 61026184060971) (lf 136352529055788) (lf 61026184060971) (lf 61026184060971)) (node (lf 51133264076821) (lf 8855337961075482624028) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040960235) (lf 1071931485487497224) (lf 16040960235) (lf 16040960235))) (node (node (lf 2214830093) (lf 3211615) (lf 8781695136252470034526) (lf 2214830093)) (node (lf 1466515) (lf 107214866972730) (lf 1466515) (lf 1466515)) (node (lf 123709622509769) (lf 9150611973642008690728) (lf 123709622509769) (lf 123709622509769)) (node (lf 132507192107241) (lf 14898937868) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 2483101701) (lf 16846119099) (lf 1153002877057892372) (lf 2483101701)) (node (lf 8265006124671624773784) (lf 107212585271320) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592315) (lf 1144037459983581280) (lf 4362592315) (lf 4362592315)) (node (lf 53332287299617) (lf 900825486912454720) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1543675923) (lf 3219847) (lf 792723699739787300) (lf 1543675923)) (node (lf 101716705222821) (lf 810740301231980584) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729259986953) (lf 9371657643955939688476) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071983720075411622) (lf 14899634270) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 119307280507029) (lf 3309867) (lf 14496235600) (lf 119307280507029)) (node (lf 131403519221903) (lf 1008913530592428078) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098999269854716052) (lf 9150620974244193681436) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16108069098) (lf 999880487445102604) (lf 16108069098) (lf 16108069098))) (node (node (lf 120957017759892) (lf 3457383) (lf 120957017759892) (lf 120957017759892)) (node (lf 1564857) (lf 1116998270033264704) (lf 1564857) (lf 1564857)) (node (lf 8265118743802991411352) (lf 1026919677798285356) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 811091) (lf 1062970465587003404) (lf 811091) (lf 811091)))) (node (node (node (lf 13355786375) (lf 140204578824415) (lf 738675006653104154) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 954848892238331932) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 126453166342246) (lf 17114325179) (lf 17114325179)) (node (lf 1013431976714764448) (lf 8265105225299742343240) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 83418980732527781374738436) (lf 3195149) (lf 7305703380186586021930) (lf 83418980732527781374738436)) (node (lf 1342097980676988962) (lf 1035920282600914984) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1695939) (lf 954848888547016732) (lf 1695939) (lf 1695939)) (node (lf 66527500738601) (lf 5682263782215928414216) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7969822190145161576596) (lf 3506487) (lf 140752253354076) (lf 7969822190145161576596)) (node (lf 62125695688749) (lf 900827139937992756) (lf 62125695688749) (lf 62125695688749)) (node (lf 118211661586583) (lf 8855301933377975222302) (lf 118211661586583) (lf 118211661586583)) (node (lf 140203907735759) (lf 792721498568917004) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88521357582479) (lf 3424633) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362543129) (lf 1080973871060746312) (lf 4362543129) (lf 4362543129)) (node (lf 53332555767837) (lf 1008923970718318636) (lf 53332555767837) (lf 53332555767837)) (node (lf 8121131093) (lf 93468018163726) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 110511187370119) (lf 70927023743073) (lf 1062934181703188506) (lf 110511187370119)) (node (lf 1368103) (lf 1144021518205829148) (lf 1368103) (lf 1368103)) (node (lf 141300197695649) (lf 9371648634557661675544) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307497681061) (lf 9150621011627589025888) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7822230220957885309074) (lf 3424537) (lf 8191345254109859774506) (lf 7822230220957885309074)) (node (lf 59926403964965) (lf 105562444922924) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966972615) (lf 7084360458003596869660) (lf 14966972615) (lf 14966972615)) (node (lf 136905372803301) (lf 8707601867903835865096) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 8043618171440365453450) (lf 3539273) (lf 999920069864292432) (lf 8043618171440365453450)) (node (lf 12953460911) (lf 1144021519816441908) (lf 12953460911) (lf 12953460911)) (node (lf 48934106505241) (lf 837761897989619752) (lf 48934106505241) (lf 48934106505241)) (node (lf 62129856913489) (lf 999892582073188364) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1318945) (lf 3178881) (lf 1318945) (lf 1318945)) (node (lf 4228341803) (lf 1080980468130512980) (lf 4228341803) (lf 4228341803)) (node (lf 1576329145255452702) (lf 9150449847353957941294) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 2039929) (lf 5903651739295679725588) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1204359) (lf 1153058410180968632) (lf 8707655917696434176020) (lf 1204359)) (node (lf 15100813471) (lf 963877532842246168) (lf 15100813471) (lf 15100813471)) (node (lf 4362510365) (lf 1144031962425442390) (lf 4362510365) (lf 4362510365)) (node (lf 53332690018385) (lf 8855301948771138011194) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7600842271574514024582) (lf 141304358772929) (lf 129753110380576) (lf 7600842271574514024582)) (node (lf 31338833158153) (lf 1035935127282958366) (lf 31338833158153) (lf 31338833158153)) (node (lf 127007083520135) (lf 8265105198911463276568) (lf 127007083520135) (lf 127007083520135)) (node (lf 108203214782563847118569510) (lf 12013830180) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 18143619768329) (lf 3260709) (lf 8707854091473201627184) (lf 18143619768329)) (node (lf 61026049810447) (lf 139651063988268) (lf 61026049810447) (lf 61026049810447)) (node (lf 12544308438262711230484) (lf 9150539909450900865052) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16040943843) (lf 8560289124092278980616) (lf 16040943843) (lf 16040943843))) (node (node (lf 51129237020685) (lf 3342687) (lf 51129237020685) (lf 51129237020685)) (node (lf 101716973625493) (lf 954868683447631936) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441666201) (lf 9150666016837537234984) (lf 119311441666201) (lf 119311441666201)) (node (lf 132507192074417) (lf 17180917772) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 10000343173) (lf 8389501021) (lf 8781641052375011262484) (lf 10000343173)) (node (lf 11476967587) (lf 756690508633669660) (lf 11476967587) (lf 11476967587)) (node (lf 4228341807) (lf 1080989264223535204) (lf 4228341807) (lf 4228341807)) (node (lf 106390194929471083827036192) (lf 9150593972437638709312) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 10403094675) (lf 3449251) (lf 11006509092) (lf 10403094675)) (node (lf 128104447385737) (lf 864783496760524840) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745161) (lf 7379454319987958022172) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273498697) (lf 15972810803) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 88520954912905) (lf 3211569) (lf 15838576720) (lf 88520954912905)) (node (lf 131403384971407) (lf 1035935128356700206) (lf 131403384971407) (lf 131403384971407)) (node (lf 52232641372183) (lf 1116978477817331740) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826572574823) (lf 792718200033984524) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 52229017165851) (lf 3285391) (lf 52229017165851) (lf 52229017165851)) (node (lf 1466535) (lf 1144019867797536832) (lf 1466535) (lf 1466535)) (node (lf 9150593986187708924056) (lf 102262903357484) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2007267) (lf 1071978764487606284) (lf 2007267) (lf 2007267)))) (node (node (node (lf 13355901063) (lf 1153061709118554302) (lf 96767358402586) (lf 13355901063)) (node (lf 99517145063587) (lf 1008892087766876188) (lf 99517145063587) (lf 99517145063587)) (node (lf 1581121) (lf 1117024658312331376) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 1008916276016054344) (lf 15772459235) (lf 15772459235))) (node (node (lf 83418980840616371656237060) (lf 3162383) (lf 8560081977201117233194) (lf 83418980840616371656237060)) (node (lf 129205167055019) (lf 1116985075893731368) (lf 129205167055019) (lf 129205167055019)) (node (lf 1794243) (lf 1080949679992438812) (lf 1794243) (lf 1794243)) (node (lf 62129453998121) (lf 666607517010395144) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 32437673631771) (lf 3350935) (lf 140752387571806) (lf 32437673631771)) (node (lf 35737416605737) (lf 1008905281906409524) (lf 35737416605737) (lf 35737416605737)) (node (lf 972895731106496662) (lf 9150593953745941037086) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 140203773452463) (lf 1044923081459761164) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 122608365609119) (lf 3539321) (lf 122608365609119) (lf 122608365609119)) (node (lf 8120639513) (lf 109960491925576) (lf 8120639513) (lf 8120639513)) (node (lf 123160135155924) (lf 123153624596524) (lf 123160135155924) (lf 123160135155924)) (node (lf 7852564565) (lf 792711605111881742) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 13490135177) (lf 70926889590881) (lf 9445723842328297963546) (lf 13490135177)) (node (lf 11342766243) (lf 783713205909569566) (lf 11342766243) (lf 11342766243)) (node (lf 1153027620231119008) (lf 7379454317788934766616) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 134706081079461) (lf 1117015861212676192) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1237015) (lf 3162395) (lf 8707908131370195288106) (lf 1237015)) (node (lf 3288703013) (lf 116557561364524) (lf 3288703013) (lf 3288703013)) (node (lf 14966972559) (lf 7379535384781250838556) (lf 14966972559) (lf 14966972559)) (node (lf 136904835899561) (lf 8707628889501600137224) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 18143888236557) (lf 3260753) (lf 1071978764487606352) (lf 18143888236557)) (node (lf 132504104607913) (lf 900827140340645946) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332287332377) (lf 8265042157312772997160) (lf 53332287332377) (lf 53332287332377)) (node (lf 62129856716849) (lf 891809487940616204) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 35736342749209) (lf 711652313336627224) (lf 35736342749209) (lf 35736342749209)) (node (lf 138001260044443) (lf 116557561692244) (lf 138001260044443) (lf 138001260044443)) (node (lf 123710025162911) (lf 9372026949020989390894) (lf 123710025162911) (lf 123710025162911)) (node (lf 113643749955258445950943320) (lf 8191048004439824875540) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))))) (node (node (node (node (node (lf 286725) (lf 141303956283625) (lf 8191075026037589147668) (lf 286725)) (node (lf 53330676293657) (lf 107212584615960) (lf 53330676293657) (lf 53330676293657)) (node (lf 9224227823600260169882) (lf 1008923977362178134) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9371954918371161194702) (lf 7822284277342989189172) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 1269899) (lf 70926621089889) (lf 7969759139746015428640) (lf 1269899)) (node (lf 15503515811) (lf 900806796221415454) (lf 15503515811) (lf 15503515811)) (node (lf 1728707) (lf 1026904284635430936) (lf 1728707) (lf 1728707)) (node (lf 1099008067021611172) (lf 9150666049822886068324) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 10268893331) (lf 3440927) (lf 122057602613296) (lf 10268893331)) (node (lf 59926672416781) (lf 123158389325868) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 9150422815860589019164) (lf 5839167571) (lf 5839167571)) (node (lf 136904835670185) (lf 120955406614536) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 51129237069845) (lf 3490133) (lf 9445723876413158424664) (lf 51129237069845)) (node (lf 434227) (lf 1026922978950807610) (lf 434227) (lf 434227)) (node (lf 53332287234073) (lf 900812292772921384) (lf 53332287234073) (lf 53332287234073)) (node (lf 62129722499121) (lf 1044931877552914444) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1597579) (lf 8523849851) (lf 129752305074196) (lf 1597579)) (node (lf 12953329821) (lf 1035911486507892760) (lf 12953329821) (lf 12953329821)) (node (lf 3557138461) (lf 1035951072684589152) (lf 3557138461) (lf 3557138461)) (node (lf 70925010329633) (lf 900822188377571386) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 96767761825928) (lf 1157564758855909600) (lf 8117540257918819696672) (lf 96767761825928)) (node (lf 89464347826474012186542088) (lf 86870747742238) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 8486466157489704943750) (lf 6641539521041959993372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608413863) (lf 13289021510) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 48930482233353) (lf 3457321) (lf 118760544075846) (lf 48930482233353)) (node (lf 97318524510375) (lf 900815592314437678) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510599237781) (lf 8855446047466539712540) (lf 121510599237781) (lf 121510599237781)) (node (lf 1941613) (lf 693635708220506124) (lf 1941613) (lf 1941613))) (node (node (lf 121506572230805) (lf 3539297) (lf 121506572230805) (lf 121506572230805)) (node (lf 9002839869819446395028) (lf 1008913531800387648) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762026697) (lf 864786790262095916) (lf 136903762026697) (lf 136903762026697)) (node (lf 141303419314353) (lf 130849266335756) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1543626759) (lf 115457138711704186634616894) (lf 87971265249306) (lf 1543626759)) (node (lf 1351717) (lf 878297595318222876) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 125357412810852) (lf 8523341855) (lf 8523341855)) (node (lf 123710025179297) (lf 9372026958916594040896) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 7748434236364146507923) (lf 3178761) (lf 129753378816036) (lf 7748434236364146507923)) (node (lf 8560118009301034123428) (lf 954870334661230632) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906121) (lf 756690507627036700) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500755017) (lf 792708304429219848) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 119309428007061) (lf 3375413) (lf 127557845188696) (lf 119309428007061)) (node (lf 8781442908838841073806) (lf 95666840764462) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122610110882003) (lf 963857187447603230) (lf 122610110882003) (lf 122610110882003)) (node (lf 1648379043718676526) (lf 990876586591076364) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 86441664234464075638292494) (lf 3457393) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 855785096216887446) (lf 963880284506996808) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14967070931) (lf 963880277192015916) (lf 14967070931) (lf 14967070931)) (node (lf 2056371) (lf 5682263785514463297550) (lf 2056371) (lf 2056371)))) (node (node (node (lf 9740205143286557491204) (lf 70927023841401) (lf 10335420442) (lf 9740205143286557491204)) (node (lf 125906229436549) (lf 1080949681804935196) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862469153) (lf 1144046259834699888) (lf 70922862469153) (lf 70922862469153)) (node (lf 59930430971941) (lf 8855473093253559795784) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 99516339658901) (lf 3326223) (lf 127554758180906) (lf 99516339658901)) (node (lf 8633913991695749628042) (lf 1144021519011135528) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1053962173398139018) (lf 7084333436405832597532) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 128108608659625) (lf 84671522357256) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1270046982769172498) (lf 3227975) (lf 140753327095916) (lf 1270046982769172498)) (node (lf 11216124826914795126824) (lf 1080962875944468532) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 48934106603593) (lf 9372026940224896368670) (lf 48934106603593) (lf 48934106603593)) (node (lf 9372026984762097385646) (lf 90165322481676) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 122608365592719) (lf 3441021) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953526441) (lf 963886881576763476) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 1144046255204073516) (lf 1826911) (lf 1826911)) (node (lf 16443547861) (lf 127552879132686) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1161947396767268868) (lf 136905641238713) (lf 8117306064141126238228) (lf 1161947396767268868)) (node (lf 10625756967207516225560) (lf 864774700667502616) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 3959857197) (lf 1035945575126450262) (lf 3959857197) (lf 3959857197)) (node (lf 9371954918370892693662) (lf 8855337974269622157364) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 148436083138566) (lf 116061638510497148659695712) (lf 96767761055776) (lf 148436083138566)) (node (lf 8486285992611741450374) (lf 963857191004717086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 47833655336967) (lf 9150395792063801491480) (lf 47833655336967) (lf 47833655336967)) (node (lf 61029942616135) (lf 1144046255204171888) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14429642899) (lf 3211553) (lf 140749300564016) (lf 14429642899)) (node (lf 7315234829) (lf 131950724382764) (lf 7315234829) (lf 7315234829)) (node (lf 14430134419) (lf 7896071240443822080028) (lf 14430134419) (lf 14430134419)) (node (lf 9150634525732254580904) (lf 130851011411976) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 18143888187405) (lf 3473751) (lf 9445732885811436437596) (lf 18143888187405)) (node (lf 1482931) (lf 1116994971498381370) (lf 1482931) (lf 1482931)) (node (lf 119311441764553) (lf 9371954888128416448552) (lf 119311441764553) (lf 119311441764553)) (node (lf 70926083956785) (lf 655372) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 7158066364012550996100) (lf 17114816731) (lf 999880487445594132) (lf 7158066364012550996100)) (node (lf 15100813465) (lf 1116976279800709144) (lf 15100813465) (lf 15100813465)) (node (lf 11658630516849915559964) (lf 1117015865977405536) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 53332555735073) (lf 8412616123096857378880) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 96767761825928) (lf 9482770504547611443392) (lf 93469494558756) (lf 96767761825928)) (node (lf 92919941079177) (lf 107213658357800) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453641) (lf 8855148809891132719132) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071984270166999206) (lf 14496981080) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 84628054252200188107194376) (lf 3195179) (lf 129755660517446) (lf 84628054252200188107194376)) (node (lf 97318524477583) (lf 963865987097739310) (lf 97318524477583) (lf 97318524477583)) (node (lf 990910679573217428) (lf 9150611967044938924060) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 68726792429613) (lf 891794094777597964) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 990879889489084564) (lf 3457381) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 516119) (lf 1035935129564659776) (lf 516119) (lf 516119)) (node (lf 136904298930329) (lf 837768490630152236) (lf 136904298930329) (lf 136904298930329)) (node (lf 958563) (lf 1153040260453302284) (lf 958563) (lf 958563)))) (node (node (node (lf 9597689991) (lf 141304358985919) (lf 8707583863400931000346) (lf 9597689991)) (node (lf 55528894341157) (lf 878307490923020316) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114341567) (lf 1080990367493259366) (lf 17114341567) (lf 17114341567)) (node (lf 141302345474209) (lf 8265096218100487585864) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 46732801155093) (lf 3293449) (lf 8560280132286187012132) (lf 46732801155093)) (node (lf 1400875) (lf 1008913530189774888) (lf 1400875) (lf 1400875)) (node (lf 1044953874296258696) (lf 837755296490553372) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129454227529) (lf 78074452492296) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 119309428007049) (lf 3408183) (lf 127558113624156) (lf 119309428007049)) (node (lf 1450033) (lf 864790093830291508) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 8264952079822667284510) (lf 119311441649815) (lf 119311441649815)) (node (lf 140203907735787) (lf 1071941381091704844) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 88521357615247) (lf 3252619) (lf 88521357615247) (lf 88521357615247)) (node (lf 3825639449) (lf 1026930679290298440) (lf 3825639449) (lf 3825639449)) (node (lf 16846119067) (lf 109959484866604) (lf 16846119067) (lf 16846119067)) (node (lf 2007157) (lf 8117288046444081840142) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9740205152083657170948) (lf 70927023808625) (lf 891797393983979546) (lf 9740205152083657170948)) (node (lf 8412526037914533249156) (lf 85771236114460) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744801) (lf 1144050657881211000) (lf 141300197744801) (lf 141300197744801)) (node (lf 13134604257418583777316) (lf 9372026963314640552008) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 117110136348821) (lf 3227927) (lf 990885382684540970) (lf 117110136348821)) (node (lf 59926672416811) (lf 107214463729708) (lf 59926672416811) (lf 59926672416811)) (node (lf 893021) (lf 783712105391308828) (lf 893021) (lf 893021)) (node (lf 136904835915977) (lf 6272631650169745866760) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 6862900449933387776138) (lf 3424585) (lf 999917870841004112) (lf 6862900449933387776138)) (node (lf 106114751783081) (lf 98965375647796) (lf 106114751783081) (lf 106114751783081)) (node (lf 66526963769431) (lf 8486340035802906968104) (lf 66526963769431) (lf 66526963769431)) (node (lf 62129856946257) (lf 11408850956) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8191210140627843104910) (lf 3441023) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16711622825) (lf 1026937276360065108) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418591) (lf 8855274920576303972398) (lf 69825364418591) (lf 69825364418591)) (node (lf 1040503) (lf 1062927584633421838) (lf 1040503) (lf 1040503))))) (node (node (node (node (lf 1335429) (lf 141303956054201) (lf 96766955749396) (lf 1335429)) (node (lf 10805829785) (lf 954846693215076376) (lf 10805829785) (lf 10805829785)) (node (lf 8389091373) (lf 1117010368419266646) (lf 8389091373) (lf 8389091373)) (node (lf 53332690051153) (lf 1008905280899776564) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 11745353871) (lf 141304358969569) (lf 120957017227296) (lf 11745353871)) (node (lf 31339370061861) (lf 1026907585788018718) (lf 31339370061861) (lf 31339370061861)) (node (lf 127007486189767) (lf 8265042148516679974936) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029808136231) (lf 1466380) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7895918115861830975622) (lf 3178789) (lf 1044931877553176624) (lf 7895918115861830975622)) (node (lf 61026184060967) (lf 9329147948) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544308438262711230546) (lf 9150485866255372320796) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 15906726115) (lf 1152996279988125704) (lf 15906726115) (lf 15906726115))) (node (node (lf 51129505521677) (lf 3277151) (lf 8781713156148537688168) (lf 51129505521677)) (node (lf 1482805) (lf 1144016569262653498) (lf 1482805) (lf 1482805)) (node (lf 136904298930391) (lf 8855473075661373751336) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303419363565) (lf 15570108428) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 1409392645) (lf 1144052309766652090) (lf 8191345242015231868948) (lf 1409392645)) (node (lf 1335331) (lf 1143997877564981272) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 1144037463741677664) (lf 4362592303) (lf 4362592303)) (node (lf 70925010280481) (lf 9371846814931498893376) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 1812111379) (lf 3227907) (lf 8560081973902582349860) (lf 1812111379)) (node (lf 97318121808009) (lf 878300894658461736) (lf 97318121808009) (lf 97318121808009)) (node (lf 57730333810761) (lf 756690502258327580) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 15570108467) (lf 1908841) (lf 1908841))) (node (node (lf 88520954929289) (lf 3326251) (lf 14764703824) (lf 88520954929289)) (node (lf 96218744414351) (lf 1026916381881040942) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 9150666010240467468316) (lf 1761367) (lf 1761367)) (node (lf 15906717924) (lf 1044916484389896204) (lf 15906717924) (lf 15906717924))) (node (node (lf 1302559) (lf 3162479) (lf 1302559) (lf 1302559)) (node (lf 1515687) (lf 1116999922857476160) (lf 1515687) (lf 1515687)) (node (lf 9150593986187843240088) (lf 1080962874132037676) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 811059) (lf 1153042459476590604) (lf 811059) (lf 811059)))) (node (node (node (lf 10134610055) (lf 140204578824383) (lf 8707601877799440515098) (lf 10134610055)) (node (lf 88255274414891845003001860) (lf 954870333855924252) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 126456924438630) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564909216) (lf 9150548940839411433544) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 83418980840616371656237074) (lf 3244301) (lf 792726998274670634) (lf 83418980840616371656237074)) (node (lf 1342104577880981547) (lf 1035935127954047016) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1794255) (lf 1008892084880769052) (lf 1794255) (lf 1794255)) (node (lf 57731139051561) (lf 5903624711100845686792) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7969822190145161576584) (lf 3522871) (lf 127558247841886) (lf 7969822190145161576584)) (node (lf 35737416622121) (lf 954862086377865268) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976533143) (lf 9150449838557864919070) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203907735727) (lf 10737680396) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 122606352326807) (lf 3449251) (lf 122606352326807) (lf 122606352326807)) (node (lf 8120705081) (lf 1080973874818842696) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057693) (lf 1144031961552699436) (lf 68725987057693) (lf 68725987057693)) (node (lf 8121131061) (lf 765690007347609614) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 92919001325701) (lf 70927023743041) (lf 1153006175592775706) (lf 92919001325701)) (node (lf 3154452519) (lf 756691608145297438) (lf 3154452519) (lf 3154452519)) (node (lf 141300197630113) (lf 8264852997332330070040) (lf 141300197630113) (lf 141300197630113)) (node (lf 134706081112293) (lf 9150666047623862812768) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 7822230218758660702340) (lf 3473689) (lf 8560280135584721895466) (lf 7822230218758660702340)) (node (lf 3020251149) (lf 107215269134380) (lf 3020251149) (lf 3020251149)) (node (lf 16040714439) (lf 7379508363183486566428) (lf 16040714439) (lf 16040714439)) (node (lf 132506789388489) (lf 93467615510536) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 8043618172539877081226) (lf 3178833) (lf 1153042459476590672) (lf 8043618172539877081226)) (node (lf 132504104607919) (lf 864793392365174842) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426882073) (lf 8265006128515753967656) (lf 66526426882073) (lf 66526426882073)) (node (lf 62129856913457) (lf 1044928579017981964) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18144022470681) (lf 3309953) (lf 18144022470681) (lf 18144022470681)) (node (lf 3959775259) (lf 1080980471888609364) (lf 3959775259) (lf 3959775259)) (node (lf 12913288357932668993566) (lf 9150485876150976970798) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 70926621122665) (lf 84672327663636) (lf 70926621122665) (lf 70926621122665))))) (node (node (node (node (lf 1335431) (lf 1153058410180837560) (lf 9932767252) (lf 1335431)) (node (lf 123708011454623) (lf 1008889888743620632) (lf 123708011454623) (lf 123708011454623)) (node (lf 8389140533) (lf 1144031966183538774) (lf 8389140533) (lf 8389140533)) (node (lf 70925010329689) (lf 9150449853951027707962) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 10805698697) (lf 141303956250849) (lf 130852622024736) (lf 10805698697)) (node (lf 57727112224777) (lf 1080950781316562974) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023044231) (lf 9150548914451132366872) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407277777123) (lf 98417297195044) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 18143619751945) (lf 3309861) (lf 8707863098672456384560) (lf 18143619751945)) (node (lf 61026049777679) (lf 878300895061114926) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510599237843) (lf 954848891231698972) (lf 121510599237843) (lf 121510599237843)) (node (lf 16846282987) (lf 792711602964119564) (lf 16846282987) (lf 16846282987))) (node (node (lf 6241361941) (lf 3375457) (lf 6241361941) (lf 6241361941)) (node (lf 134702322458773) (lf 954870336271843392) (lf 134702322458773) (lf 134702322458773)) (node (lf 136903762043033) (lf 1080956277868068904) (lf 136903762043033) (lf 136903762043033)) (node (lf 141303419363505) (lf 108857020432396) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 11074084997) (lf 114852675792889672658419804) (lf 8560289130689348747284) (lf 11074084997)) (node (lf 15235063971) (lf 878294296783290396) (lf 15235063971) (lf 15235063971)) (node (lf 4228341791) (lf 1080989267981631588) (lf 4228341791) (lf 4228341791)) (node (lf 123710025212121) (lf 1008911877969543232) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 14161191059) (lf 3482023) (lf 118758262374436) (lf 14161191059)) (node (lf 128105521225897) (lf 878307491728326696) (lf 128105521225897) (lf 128105521225897)) (node (lf 12101532535098593320968) (lf 8412471988117571960860) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 57731273498665) (lf 108863664291910) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 101715631349909) (lf 3244337) (lf 15972810832) (lf 101715631349909)) (node (lf 131403384938639) (lf 1080959577409585198) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151174) (lf 9372062967922403770396) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856897071) (lf 10334978060) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 52229017165847) (lf 3309935) (lf 52229017165847) (lf 52229017165847)) (node (lf 1466519) (lf 1144021520621748288) (lf 1466519) (lf 1466519)) (node (lf 14967087323) (lf 1008911876090232876) (lf 14967087323) (lf 14967087323)) (node (lf 2007251) (lf 1153043558988234764) (lf 2007251) (lf 2007251)))) (node (node (node (lf 13356032135) (lf 1153061709118423230) (lf 792718202181648410) (lf 13356032135)) (node (lf 125905424130211) (lf 1008913529384468508) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738356162593) (lf 1117024662070427760) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772475619) (lf 9371954905720602493000) (lf 15772475619) (lf 15772475619))) (node (node (lf 99516071190675) (lf 3211535) (lf 8707655929791062081578) (lf 99516071190675)) (node (lf 837765199679471754) (lf 1116999921246863400) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1925315) (lf 1116978477548273692) (lf 1925315) (lf 1925315)) (node (lf 66527500509225) (lf 8117233999950018412552) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10404224882845128286226) (lf 3506497) (lf 129757942218856) (lf 10404224882845128286226)) (node (lf 62125695672361) (lf 1026919680415924276) (lf 62125695672361) (lf 62125695672361)) (node (lf 999917878962077846) (lf 1008893186271871006) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 9372026984762366017742) (lf 1062937480237678604) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 87421577519247) (lf 3187075) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953526453) (lf 109964250021960) (lf 12953526453) (lf 12953526453)) (node (lf 1008927827197329564) (lf 1144037459110920236) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 7852433461) (lf 8707655914397899292686) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13490266249) (lf 70926889590849) (lf 8781650062872800903194) (lf 13490266249)) (node (lf 11745435815) (lf 878300893987373086) (lf 11745435815) (lf 11745435815)) (node (lf 1153027620231053472) (lf 8264898033328603856920) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1099008067021611234) (lf 9372063005305799114848) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 2080579607) (lf 3195163) (lf 108863462883376) (lf 2080579607)) (node (lf 26941055082509) (lf 116561319460908) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714383) (lf 7822257242551085383708) (lf 16040714383) (lf 16040714383)) (node (lf 128108474212521) (lf 96766150443016) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2214830107) (lf 3293521) (lf 1153043558988234832) (lf 2214830107)) (node (lf 16174686377) (lf 954865384912748602) (lf 16174686377) (lf 16174686377)) (node (lf 66526426865737) (lf 8412616109902717845544) (lf 66526426865737) (lf 66526426865737)) (node (lf 62129722695761) (lf 96762392346636) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 53328528793625) (lf 878288798956634136) (lf 53328528793625) (lf 53328528793625)) (node (lf 855786745484361882) (lf 116561319788628) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862815) (lf 7084387492795500675124) (lf 140202833862815) (lf 140202833862815)) (node (lf 113643749955258445950943288) (lf 8559982885914686996500) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))))) (node (node (node (node (node (lf 155655) (lf 141303956283609) (lf 8560009907512451268628) (lf 155655)) (node (lf 10625612834976808796184) (lf 783709907374686232) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362559541) (lf 1026938372113596502) (lf 4362559541) (lf 4362559541)) (node (lf 8265145767599913156766) (lf 8265006135112823734324) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1400971) (lf 70926621089857) (lf 8117333092335960277024) (lf 1400971)) (node (lf 11745419399) (lf 900827138461597726) (lf 11745419399) (lf 11745419399)) (node (lf 1859779) (lf 1080947480969183256) (lf 1859779) (lf 1859779)) (node (lf 1892455) (lf 9150666050922397696102) (lf 1892455) (lf 1892455))) (node (node (lf 10671562903) (lf 3490079) (lf 127555160834096) (lf 10671562903)) (node (lf 3020201997) (lf 125353654517804) (lf 3020201997) (lf 3020201997)) (node (lf 14430150867) (lf 837755300919853084) (lf 14430150867) (lf 14430150867)) (node (lf 9150666052579048063176) (lf 122054918258696) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1946378253) (lf 3539285) (lf 9445732883612413182040) (lf 1946378253)) (node (lf 483379) (lf 1026927929907249210) (lf 483379) (lf 483379)) (node (lf 66526963769369) (lf 8855446054063609479208) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926084153425) (lf 1062946276330831884) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 1335443) (lf 8389615675) (lf 891794095449096212) (lf 1335443)) (node (lf 15100813469) (lf 1035935126880305176) (lf 15100813469) (lf 15100813469)) (node (lf 8389042221) (lf 1080987065200279648) (lf 8389042221) (lf 8389042221)) (node (lf 53332555800657) (lf 1026922977944174650) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 10738581640) (lf 1157564758855909568) (lf 8560280130087163756576) (lf 10738581640)) (node (lf 89464347826477860678582280) (lf 1144001176099864606) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1646665) (lf 6862900449926877265948) (lf 1646665) (lf 1646665)) (node (lf 131407143526599) (lf 655411) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 84628054252200188107210772) (lf 3506473) (lf 120959567364166) (lf 84628054252200188107210772)) (node (lf 105015240155307) (lf 900827139535339566) (lf 105015240155307) (lf 105015240155307)) (node (lf 134704738771093) (lf 9150593952646429409308) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727060930661) (lf 720657306387382284) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 121506840682645) (lf 3375461) (lf 121506840682645) (lf 121506840682645)) (node (lf 1098977826827436180) (lf 1026926277485690944) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762026649) (lf 1008901980485435436) (lf 136903762026649) (lf 136903762026649)) (node (lf 1085498367919587504) (lf 140746078945292) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 2617368583) (lf 115457138711701987074490430) (lf 8117288053041151606810) (lf 2617368583)) (node (lf 29140078370853) (lf 837755301926486044) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575611) (lf 1144039659006836836) (lf 12953575611) (lf 12953575611)) (node (lf 141302345490593) (lf 1116998269026631744) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1220629) (lf 3211529) (lf 972867685371740196) (lf 1220629)) (node (lf 8560081976655523119240) (lf 963862688562855976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 127557845983430) (lf 9371702679952213475356) (lf 127557845983430) (lf 127557845983430)) (node (lf 66527500754985) (lf 9126903816) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 101715631349897) (lf 3391797) (lf 129756868477016) (lf 101715631349897)) (node (lf 8781505959783715651726) (lf 107214061666350) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441748167) (lf 1008893184392396830) (lf 119311441748167) (lf 119311441748167)) (node (lf 1648386740367253550) (lf 999883785980035084) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 86441664369572614550798358) (lf 3482023) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515577) (lf 1008916277022687304) (lf 1515577) (lf 1515577)) (node (lf 16846151899) (lf 1008916274136809516) (lf 16846151899) (lf 16846151899)) (node (lf 1859795) (lf 5903624714399380570126) (lf 1859795) (lf 1859795)))) (node (node (node (lf 9740205152082650513412) (lf 70927023841393) (lf 120956614574106) (lf 9740205152082650513412)) (node (lf 810740302977712260) (lf 1080971123422527516) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 96718788228421268019740704) (lf 136348770992248) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13134604257418583777378) (lf 9150620998433449492552) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 117108525703317) (lf 3195157) (lf 129753781469226) (lf 117108525703317)) (node (lf 26941055131685) (lf 95666840125484) (lf 26941055131685) (lf 26941055131685)) (node (lf 761937) (lf 7379481341585722294300) (lf 761937) (lf 761937)) (node (lf 136905372803303) (lf 693629114774667272) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 102815008792731) (lf 3260743) (lf 990900775847329862) (lf 102815008792731)) (node (lf 11216124835161333678124) (lf 1080971125033140276) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 66526426882133) (lf 900812289283031080) (lf 66526426882133) (lf 66526426882133)) (node (lf 9372022478413690945710) (lf 1044925280483049484) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7010483411371519295630) (lf 3359103) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953526425) (lf 1008922874092453972) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 136347764326444) (lf 69825498701911) (lf 69825498701911)) (node (lf 16443547829) (lf 129751902421006) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1106053) (lf 136905641107641) (lf 8560027921910960783380) (lf 1106053)) (node (lf 10625756967207516209176) (lf 878307490654584856) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 3959857181) (lf 1080981567642140758) (lf 3959857181) (lf 3959857181)) (node (lf 9371950412022486253726) (lf 900818889842688052) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 148437156880390) (lf 116061638510497148122693696) (lf 108862389141536) (lf 148437156880390)) (node (lf 1384489) (lf 963877533244899358) (lf 1384489) (lf 1384489)) (node (lf 1468229559387750471) (lf 8265006119719660945432) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 61029942616103) (lf 1144050653250683000) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10671546503) (lf 3244321) (lf 891809488611885104) (lf 10671546503)) (node (lf 1433647) (lf 131954482479148) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 8412616103305648078876) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9150666052579047833768) (lf 8560181037701221892104) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 2214830101) (lf 3490135) (lf 9445777921807710224476) (lf 2214830101)) (node (lf 1532083) (lf 1116999922454822970) (lf 1532083) (lf 1532083)) (node (lf 136903762043093) (lf 8486529186987256873000) (lf 136903762043093) (lf 136903762043093)) (node (lf 111225898279995991999184944) (lf 14496235532) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 872488965) (lf 17114816699) (lf 1044916484390387732) (lf 872488965)) (node (lf 123708011454617) (lf 1116999920173121560) (lf 123708011454617) (lf 123708011454617)) (node (lf 11658900736126092673052) (lf 123154631458912) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 70925010313249) (lf 8855337980866691924032) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 11812470920) (lf 1157561459784024256) (lf 765702101975515172) (lf 11812470920)) (node (lf 128104984289447) (lf 783718703467708456) (lf 128104984289447) (lf 128104984289447)) (node (lf 57730333745223) (lf 9150296715071022415900) (lf 57730333745223) (lf 57730333745223)) (node (lf 1044962122311188646) (lf 14764703795) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 88520954929301) (lf 3244331) (lf 130855172161606) (lf 88520954929301)) (node (lf 131403519221927) (lf 963877534318641198) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098997070630109332) (lf 1026906485269757980) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 131957302051044) (lf 81369229328396) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 120957017759898) (lf 3359079) (lf 120957017759898) (lf 120957017759898)) (node (lf 93696104730989123072213014) (lf 1080969473014235200) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 136903761928345) (lf 864790088797028396) (lf 136903761928345) (lf 136903761928345)) (node (lf 958547) (lf 999920069864292364) (lf 958547) (lf 958547)))) (node (node (node (lf 10134560903) (lf 141304358887647) (lf 8781370839695903424538) (lf 10134560903)) (node (lf 88253503491431971867082756) (lf 900805696709787676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325103) (lf 1117019160754192486) (lf 12819325103) (lf 12819325103)) (node (lf 141302345441441) (lf 8855392028460266979400) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 46732801187861) (lf 3326217) (lf 8707863092075386617892) (lf 46732801187861)) (node (lf 32438747504683) (lf 1026913083346157608) (lf 32438747504683) (lf 32438747504683)) (node (lf 1044953874296258696) (lf 864776894657429532) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129454227497) (lf 639585919246123016) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 6789122479188201341064) (lf 3424567) (lf 129757136912476) (lf 6789122479188201341064)) (node (lf 26941189365801) (lf 878307492533633076) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976631495) (lf 9150395795362336374814) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203907735783) (lf 1153006175592333324) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 105014166282395) (lf 3375481) (lf 105014166282395) (lf 105014166282395)) (node (lf 8120639541) (lf 1035937874786959432) (lf 8120639541) (lf 8120639541)) (node (lf 1810525) (lf 1008922871206674476) (lf 1810525) (lf 1810525)) (node (lf 8389599349) (lf 6493992582353198022670) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 10268778631) (lf 70927023808609) (lf 990876586591518746) (lf 10268778631)) (node (lf 1026919682161262724) (lf 107212853706780) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115288670369) (lf 139647305891964) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307766132963) (lf 8855446078252865290324) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 6641530511650192507012) (lf 3375385) (lf 999892582073499690) (lf 6641530511650192507012)) (node (lf 3020251173) (lf 102263909990444) (lf 3020251173) (lf 3020251173)) (node (lf 761869) (lf 9371729701549977747484) (lf 761869) (lf 761869)) (node (lf 136904835915945) (lf 90169080578056) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 8043492070650799079562) (lf 3457353) (lf 1044953867785797712) (lf 8043492070650799079562)) (node (lf 11879702697) (lf 107214464319540) (lf 11879702697) (lf 11879702697)) (node (lf 53332287348761) (lf 8855274917277769089064) (lf 53332287348761) (lf 53332287348761)) (node (lf 62129856946225) (lf 891806189405683724) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8191210140627843072142) (lf 3473791) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16711622809) (lf 1035944471856726100) (lf 16711622809) (lf 16711622809)) (node (lf 1576329145255452758) (lf 8265006131814288850990) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 974951) (lf 8560262105793049591822) (lf 974951) (lf 974951))))) (node (node (node (node (lf 1597573) (lf 136904835801273) (lf 792714903646765076) (lf 1597573)) (node (lf 106113677910169) (lf 954870333587488792) (lf 106113677910169) (lf 106113677910169)) (node (lf 8389091357) (lf 117657073320022) (lf 8389091357) (lf 8389091357)) (node (lf 70925010329693) (lf 9150666023434607001652) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 13892837519) (lf 141304358969537) (lf 122056528871456) (lf 13892837519)) (node (lf 26940786647049) (lf 1026927928028200990) (lf 26940786647049) (lf 26940786647049)) (node (lf 127008023060679) (lf 8855337958876459368472) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798886) (lf 974860) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1253401) (lf 3195173) (lf 1062946276331094064) (lf 1253401)) (node (lf 61026184060943) (lf 13087244332) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762974726248130400632852) (lf 900805695703154716) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846266603) (lf 8191345235418162102280) (lf 16846266603) (lf 16846266603))) (node (node (lf 6241394717) (lf 3293535) (lf 6241394717) (lf 6241394717)) (node (lf 3557072917) (lf 900825487919087680) (lf 3557072917) (lf 3557072917)) (node (lf 123709622509721) (lf 9150620980841263448104) (lf 123709622509721) (lf 123709622509721)) (node (lf 132507192107185) (lf 15838576652) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 2483134469) (lf 8658067565) (lf 8560280123490093989908) (lf 2483134469)) (node (lf 2885984291) (lf 1144021517937393688) (lf 2885984291) (lf 2885984291)) (node (lf 4362592287) (lf 1035953267949748324) (lf 4362592287) (lf 4362592287)) (node (lf 70925010214945) (lf 9371900858127027437632) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 5570207763) (lf 3318163) (lf 8707655926492527198244) (lf 5570207763)) (node (lf 128104984289445) (lf 837761898996252712) (lf 128104984289445) (lf 128104984289445)) (node (lf 48933703852041) (lf 6862945485923151052828) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454243941) (lf 15570722920) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 119307817394327) (lf 3440943) (lf 14898937936) (lf 119307817394327)) (node (lf 105015105904783) (lf 1026927929101942830) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232775721031) (lf 1080949680798302236) (lf 52232775721031) (lf 52232775721031)) (node (lf 16108069092) (lf 720660604922314764) (lf 16108069092) (lf 16108069092))) (node (node (lf 18144022454295) (lf 3211631) (lf 18144022454295) (lf 18144022454295)) (node (lf 1515671) (lf 105562445414464) (lf 1515671) (lf 1515671)) (node (lf 9150562459341049888920) (lf 98964368425004) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 111830139851395718072385586) (lf 1044957166320730124) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 11208351879) (lf 140203773386943) (lf 765696604417376282) (lf 11208351879)) (node (lf 88255274414894044026257412) (lf 963856091493089308) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 1144040758518464614) (lf 17114325167) (lf 17114325167)) (node (lf 6913040483) (lf 8855446071655795523656) (lf 6913040483) (lf 6913040483))) (node (node (lf 83418980840614172431630340) (lf 3260685) (lf 8117360119431282688042) (lf 83418980840614172431630340)) (node (lf 1342104577746755618) (lf 1080956278874701864) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1925327) (lf 1026906483658686492) (lf 1925327) (lf 1925327)) (node (lf 66528037642313) (lf 6051198663690790535176) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7969822190145161560200) (lf 3178813) (lf 129757271130206) (lf 7969822190145161560200)) (node (lf 62125695688745) (lf 963869285632622644) (lf 62125695688745) (lf 62125695688745)) (node (lf 999917878962176198) (lf 8265042151815214858270) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 132507191861423) (lf 87966299193356) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 105014166282383) (lf 3473785) (lf 105014166282383) (lf 105014166282383)) (node (lf 3825541145) (lf 1117002668079775816) (lf 3825541145) (lf 3825541145)) (node (lf 68725718556701) (lf 1080987063388209196) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389566565) (lf 7969759129850410778638) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 110511187370117) (lf 70927023611969) (lf 8191345245313766752282) (lf 110511187370117)) (node (lf 6912548903) (lf 878294296917508126) (lf 6912548903) (lf 6912548903)) (node (lf 869299194036617376) (lf 9150296712871999160344) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 130307766132901) (lf 1080987064193646688) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7822230220957683957892) (lf 3490073) (lf 8560289142783976652842) (lf 7822230220957683957892)) (node (lf 7315234859) (lf 109960491499564) (lf 7315234859) (lf 7315234859)) (node (lf 13893165199) (lf 8264952078723155656732) (lf 13893165199) (lf 13893165199)) (node (lf 132506789388457) (lf 765686708812726280) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1286173) (lf 3211601) (lf 1044957166320730192) (lf 1286173)) (node (lf 16174686383) (lf 878307492936286266) (lf 16174686383) (lf 16174686383)) (node (lf 53332287332425) (lf 9150449844055423057960) (lf 53332287332425) (lf 53332287332425)) (node (lf 70926084202577) (lf 1153014971685486604) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 35736342749213) (lf 702645114081869848) (lf 35736342749213) (lf 35736342749213)) (node (lf 34638576050203) (lf 1117009265149542484) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576329145188270110) (lf 9371846805035894243374) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 70926621024345) (lf 693635711844433940) (lf 70926621024345) (lf 70926621024345))))) (node (node (node (node (lf 1597575) (lf 1121530463204868280) (lf 118757188632596) (lf 1597575)) (node (lf 10805813401) (lf 1008913529116033048) (lf 10805813401) (lf 10805813401)) (node (lf 4362444829) (lf 1026943869671735392) (lf 4362444829) (lf 4362444829)) (node (lf 53332690018337) (lf 864793391358541882) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 11879440521) (lf 141303956250817) (lf 999887084515360800) (lf 11879440521)) (node (lf 57727649128457) (lf 1080971123556745246) (lf 57727649128457) (lf 57727649128457)) (node (lf 7896134315035445444742) (lf 9150593950447406153752) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608643271) (lf 1062947929356861476) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 48930482233365) (lf 3375401) (lf 8707908134668730171440) (lf 48930482233365)) (node (lf 91276186993368266130636814) (lf 837765197531136046) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311307530389) (lf 8265105201110486532124) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040943787) (lf 9529573388) (lf 16040943787) (lf 16040943787))) (node (node (lf 6241361933) (lf 3440993) (lf 6241361933) (lf 6241361933)) (node (lf 828761849185206420) (lf 963875882702389312) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709622493385) (lf 1116985074887098408) (lf 123709622493385) (lf 123709622493385)) (node (lf 141303419347177) (lf 990900775847247884) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 11074183301) (lf 2089087) (lf 8707908119275567382548) (lf 11074183301)) (node (lf 11476983971) (lf 85771235459100) (lf 11476983971) (lf 11476983971)) (node (lf 8523341883) (lf 1117018061242564708) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490653) (lf 9371954901322555981888) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 10403111059) (lf 3514795) (lf 120957285662756) (lf 10403111059)) (node (lf 128104984289417) (lf 900812293779554344) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906183) (lf 8486258964412544385052) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642343) (lf 666607512983797768) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 119307817394325) (lf 3260721) (lf 17180917840) (lf 119307817394325)) (node (lf 131404458745999) (lf 1080971124630487086) (lf 131404458745999) (lf 131404458745999)) (node (lf 103367511432038939215151126) (lf 1144000075715805212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826572574767) (lf 891797393312530444) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 52229017165839) (lf 3342703) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564839) (lf 954873081494143048) (lf 1564839) (lf 1564839)) (node (lf 14832853203) (lf 1116998268757737516) (lf 14832853203) (lf 14832853203)) (node (lf 2007219) (lf 1153049056546455564) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1122313) (lf 1153061708313116862) (lf 8117360110635189665818) (lf 1122313)) (node (lf 125906229436579) (lf 1026927927893983260) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362477601) (lf 131950724481136) (lf 4362477601) (lf 4362477601)) (node (lf 15504007331) (lf 8486529204579442917448) (lf 15504007331) (lf 15504007331))) (node (node (lf 117108257235091) (lf 3244303) (lf 108863060230186) (lf 117108257235091)) (node (lf 1053937981793255562) (lf 92368305881128) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1925339) (lf 85770228826140) (lf 1925339) (lf 1925339)) (node (lf 132506789404901) (lf 8191020976244990836744) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1270031589472165906) (lf 3522881) (lf 130857453863016) (lf 1270031589472165906)) (node (lf 62126769446957) (lf 1026927929504596020) (lf 62126769446957) (lf 62126769446957)) (node (lf 999917328870719638) (lf 9371954882630858309662) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9372026984762366017710) (lf 1071944679626637324) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 105014032031887) (lf 3219847) (lf 105014032031887) (lf 105014032031887)) (node (lf 12416622761) (lf 1144024265844047944) (lf 12416622761) (lf 12416622761)) (node (lf 123160135155868) (lf 1080989262411497516) (lf 123160135155868) (lf 123160135155868)) (node (lf 16712114405) (lf 108861181181966) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 110512261243017) (lf 70926889525345) (lf 8707908122574102265882) (lf 110512261243017)) (node (lf 11342766215) (lf 837756401438113822) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933327044768) (lf 810731499300421656) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1062977070778040484) (lf 1144037459111149664) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 5838675991) (lf 3277083) (lf 11811815472) (lf 5838675991)) (node (lf 59926672416805) (lf 117657073008684) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071978770998018190) (lf 8264979100320919928860) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905372803273) (lf 108860778528776) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 51129505521691) (lf 3342673) (lf 1062977062656868432) (lf 51129505521691)) (node (lf 16174817457) (lf 963872584167505978) (lf 16174817457) (lf 16174817457)) (node (lf 48933972287513) (lf 8486403086197690269736) (lf 48933972287513) (lf 48933972287513)) (node (lf 62129722695729) (lf 972874282441244684) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 35736342732825) (lf 756688309610414104) (lf 35736342732825) (lf 35736342732825)) (node (lf 1126004372998078634) (lf 1144030862913814612) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 140202699612375) (lf 7379535397975390371892) (lf 140202699612375) (lf 140202699612375)) (node (lf 113643749955258445950812216) (lf 87970862596116) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))))))
set_option maxRecDepth 524288 in
private def p32287 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16742d385ad1d9e0dfc78b83d1054e247c4908927118622e445f8989135e260c4b884bd246630dc5f58c07183e1fbc282848b0c4214f2919d23317de302c61187db0a0a18ac28a52338fde195c34c848b1806220c60b4f17810e020c5d59221173d3b3e37f9232874309d437f86e70de6202c40b86b507423b3c2ce85ad1e2e48ce5e3923106fe2e5a918c88317b53c5e02f8f16a443122c8978fdf0636437a78bc34d0106008c008837f014e09ac09f83a521563c5c1e583d116993c5e13a8f17054142ae8558249048e2d72855cb0704962baa843cba704922bca78bc91f118626bc78b8bab174e2e7c3f7865724413c5e1cf8f17162a220c5814f17883210845b64ecf80220d340118a111442289432b87ef06fe09ac5018a0d04920f44150891f118626bc34c84ad21750e86011801100c20dfc1358af7172e10645a88215871a0e82096c34d15ae09d409682150b4a169c5e9806114510856041805f014e07cc27084d917e63b3c5e98061145216742d68215043e303c6138a9d0c0e29942ee85e90ba6452a767c80b102e1ad42b085a90dda16bc2cc8c27189628a460787ef01fe3b3c4618989236217942f485e7153a318c789c45910bd3b3e1eb88ef123e049c15080c7019a09145b283a5871a0e92096cad704ea0d3435a8019002215849188ecf0b5a1684514808117e60f5c1538925117a23d40964ecf869a02146138f130b3a169c5f98ecf014648ac7e681ab14ca174c78b863720de40ac0c08fa09f9b138404281a90bb93c5e04380831f9a421c18d90aa9d9f309c27084d901063b3c3158621014e085410f86070bba3c5a789cad704ea00640088561145202041eb82a7124a22f447a8ecf0c6e04ac09680ff17e6163c6074ecf810e020c7898ecf06363bda096c083014e07cc095812d01fa032c54e821114c948c635a85610b521bb42d785a50b32309c6258a2917e6303c3f783d70a0a03fc153891f124a230c45e898911ea14fc312812aa45f2b7c55d8883159548b650e8a3111062832915c019002248a60a18080a44f319c635886b176548964418c668127024c246522380be02a2779c4c5010124b6041892d015112360418019002212344598081125b052405548b3810602a2246c083098a02a2049d2230e721e6c56b8c5b012612345e98061145216b4913448d869a1ad437686f90b5e312c61d8a290fde09dc1eb9197135e230c586891f04920a82049c79b15ae0d3439c86b501262f4c37686f90b5e312c61d8a290fde09dc1eb9197054e26bc4f4891e81271e6c56b834d0e721ad404986e118961fbc13b8373175e0f44153891f118626bc34d848b181e16547798c268127129c40588170f360cbc198801900221c2c3ad86a10d3a318c04980810b5a1232049cc63061e024c246cc2710ee4892049c02509c613840438083004200642d685a10b2a303c2878eff1d8e3a447668ef5091a0f143e58115036a024c46e88b3125a1cbc41a8f0b07e20be416a522389c213640438083003200441a29229094e488c144834b0892115c22a837715ae316c5d78c63153a3bcc61385ad0b2a02045148c0f0c1e01842f68f06a453021c041834506ee021c041834518b62f4c2d49227984e3bcc912c373175d488e0438083068a0d3435a856106ee2b5c62d8c4b04ee1fbc1b98baf07a23bcc61385ad0b4216545148bf3181e018407f848b0a0a0a9c2a0891f1df727a44c44ef39106317a776cec7010e3b0c18582f11df53b0e0438ec31dda0be4779522189161a621a3c0611ddd0d161a283bf068d487e38c921d810e08ec16f4c81991215e4640521b84720a32475c9bb11d54866283852ea42f170c0b75215871e0f121cfc38d073d484e0848e8b8a0e1562744c7df24011a161c783fc8cff2b2c56d857915851206142865f0d59055e33f87bb0d0905460ab83b702a111f624083b308f935e66bc8d7510de35da720ce411d1221ac74552118fca19f2907c89b089a2172906c3eb0591482e1f3821702a911c6238846b078948262a4849ea40f0f9416483bf08f1150e3f88542a40b0fa441043238646480e1d7893713aa253a250c483094114ce1f688208a5b14b43de853285970a0435842c7858e0ed4165520187da207a082c107020a181c270802ca3ff03ac29751fd87de20828fdc3ef103d47e636286dd15a547de14491f58cb21ab28f9c7df103147c655f86c7179d47be46989df127547b625991d2a3d7277449551e9916624b416951e783724796024808c926700cc14e8066916f22dc49951e38e26139248ec9991239478622a83c4a3bf277c49651dd8082023a8edc04923b30c5c04751d7811e46d68da892ca3ab172427251d38086019a8e8c31305a5473e1f3847ea39b1edc4c591cb93c6272a4b1c9dd12c5472648b89df118d471e1d78945238b27a44a551c39256277446851c18092023a8dfc8d1237b277446d51bb826a0f128dcc9dd11f546de47e91b593be23728d9c8d51233273448c49a1934626828d8c5050a7d46be14083c4a35b114c4178400a35713f404d51a987ce08840a951a787ce08ac0aa51a58eb6468e14486b2a343468474386cf1b2d468635b86bd1b35467e35b86bb1cd1467614086aca333166c8cc519b8aae157c08485baa33304242ac42bd857a0abc1e251978cae1a5a3fdc7eb0ff532361e483d31919) (ReplayFast.packedGroup 6 0x21dc6374acb9596008400883e307de03d41db83b3010a020c56d81f116692dfe1d983b1010e0214202859516fe2e545e7c40717012e5643b840717292dfe1d983b1010e0214202801100320fbc2cc80810b2a0f8c40787810046216c42e874f0a8a1f2c32c826d068e222c2038b8a959f0fbc1f48a190b2a48b2565c02100220f8c1f780f507d22b3c2038acb16f30ecc1d88087010a2dfc202882f183621ac60b4b35803200445128c0b153203342cc8081179e2cc60308ede95b7008400883e307de03d400c8adb144a302c066859901022f3c58cc0611db12b6e010801107c60fbc07a83e9159e101c56d8acb8b2a48b40668aca95b70edc1d983b109c21364043808501062dfc202882f0c0a183c32281e695970fbc1d983b1010e021400c80110b3216540408acb178e2de443b8405105e2f7a567c3ef07d200640088b9f141a16640668081172e2b2e03086c91dc11e060498adb163248bc58c8acb0f022b5c0438085004600642b083e910361ee43df87cd0fbe1f843f18acf15be2b0c5598869070a2b8c226885d10b610142f287550e9e2adc569828d104e1fbc32b83c501f6152c5638505239a46c258cc019002216b42d4808116312cb614487510d612c6604180a70462089c55d8a3b083e2aaa3c0c01900222c6456585ad0b520204151878115760fa440d87b9241e2b7c4338ae28f03220456f42a381061914053409381260a8c56d8b2d0f0127164e389c4965b16b45964a81820a21723c0c781102e020c77980a701522a04596cacb163321fc56f4a818ed2008400c859504621914910478181062b8c439887515962aec2d68ef31d9d0a8e049876905461e04635887310ea30ac5d984d90106009400c8231014e02ac2628ef30e1e1c441f38597093e2cb23c0c0830042004458c8b31166a21d45d185ad0b4216a45068ef317362e5c05380610c8a086c1138a810f02292a59ac0830042004461985ad0b4216a47798a3517fe2f7c05380610c8a086c1138aa701e23b0c5384b31911621cc5dd4b19963216b42d7859d0b4e138426c8605010a020c496822b24660dcc91581391f9a07a40d58b3110e629c45538bdf183607e428085e9213d2cc63b484e309b21d8c2708605010a296c5488b311866300c39f85ed23163eec0c4907c9633021c04280831de622cc053822508d208c43428b1910e6296c581841317012c665388b1908262e523c0c0f11d850a8e04192351de602a43c092351de60a8c59a844d0126021c0428e9f1daa1a145c6822514d2104c5884e9f9de61bb42cc8e9e9dc71f141e24e9f889a1da427184e109b23b5410c83730c0e1d8442f4e9d87ae0a9c0958925138e23d23c0d2351de60a8c59a844d012648dc3c08bc7143a01844598ed5010e02143428b81044a08641b98a5b15222cc4581815b059e3b8a3c0cef3010e021443f8781105e28c45ed8f171722018477383f51ded1e06779844d10b61e0427184d90ed21d841b988b29017008400c854b24711e06226885d10b6202c40b8ef300460044370869d0d463b5491d838d04da1e048558e9c8f030e343b484e30f0214045e58b5104961cc474f523b804200643e583c50a8a48e60ea8114a46f30ac43f8c669de700640088ef2a46b2cd422683e7246a052423d5235966a48ce041822b014d3c5e43f850117b5041627084d9010a020c0128023003200443038105042e079a151cb35089a024c3b484d90106009400c8f170b5608bc1f385ad0b46165c3878711093e11fc6098bf70cb20d348d28b4104ea029c3f886b5010a020c2b0805f245604e40f38aa102020a8c48f88c3131246c42f2885d10be1f1435183c485470a9c15183cb048a2da43f383a49e2f00640088ef3166a020c767c231014d3b0e0658ede966b024c7678f17166a08b432287691d86205c2ca88b300420064910c21b022a48841c04edf810a020c7658edf03863b4a910c45710ba217c3e2832f07893c5e00c80111deb1314776c14901012cd659a8092868f287460f8b5b178e092c1a34ecf81263b3c59a4ed58106029a767c0830032004476785ad0b5202040534ecf81263b0e5d98ec19102319a59acb35111621fc5db4b35974622046174b2d8cb2138c26c83730ec61acc1df847a8f3704541e246e7810a008400881af01e114f67f981951e4905fe29e8f2702fe3cc229ec18902f6400a096c0851da604b476a448d82f20634760412d82f63afa049c48d0126138c26c86e7025a1e6c62d87610ec6205c37686e10d4614f2592c8bf11ed14f661d801117a62b5c271802300322c341c0873104d609242268b251452020429e4b25810608ac05381391d360f12373c34d0d6a2d045578b3d0f421bcc37386ff16720dfc59283d116412c9659a8657155e09dc3f78b250022008c00c826b15ce0924150891f118626bc34c848b165a16740408a0700c23bb2096c48d025a316c1bf8b11176610846334c378c0607c2493c5ab124330ac9128bb28a7b018476143a1871e20bc3e5412d891a13640438083003204b43d086e70dfe12841d08ad3157e14f42ce9221158d14f655f8019002202044908aab0a7a021c7c6913b05f2438229ec087095a3e2c89682f921bd0e8600c848d025a1bfc00883a10a7a0204490c08701063bd4766831b1e1914f61d082750032136437f86e709421bcc1a686b50ac2)) (q (ReplayFast.packedGroup 6 0x20440d8b5b00c20ed41f48c07169a2d8444588770d622d943a78b70901f024c14981f1068e1e044078b5b131a1f7c50a498d85262d6c5aa856116ba27dc2d78a0901fe263450ac81b07d22b2a4c6c7f10f722b2c5b6887f10d22d945b8844d10b6217439c874f0bca2d848d882770d7a465c4c68a11938e26ca4fbc29316ba2d6c5aa84e116a21b545b685db0ba24532407c2930a6a13640128019002216b42d48081093e28245a88061180e2d844a2880f16b925163ef8c4b076a206a407c6d51e110a4e3f183e3103507c63c080930046008400c8011072a07c440d87df0fc209b414985ad0b5203d40408a15101e28845bf8bca901f092c40787dd14210f2e3cb86aa8527008c1ca8011012607c440d87df04da1f843e687bf0f721e041a38087010a0a4c4fb83cb17f621a45ff844d080a10445be43cb81261e041a381f110361f343ef87e100460e54008826d13ee0a4c27085db0f720f2c29a80210ac228746218869188e113442e810501ea28848558944943b13842ed85350ac2092c4078a1d0b5e2f6c4348bdf089a2a0250ec24b07960e54010801101ea25145188acf0ba2113442d887f219a28a435e874f144925161c287f101fe03341cc900d128a185c4618bea93ef00441ca802117ce307c125880f178e16bc07a8a1d0fbb0334804429385261f7420e8c2e8fbb0a4c1e5856111062cc4621824b0fba48b42d78bdb101f1b5486147dd870a03fc066820507322a4409343f793c623c2149c4e10bb62e6c5d18ba7176e092c2e890be83e31e041ca83470fe2024c01080110ac20ec41d983e9101e0fbc0f885a90b4a03d454a89f717362e8c50680cd01fe2b6c5ba8b9b0fba2e8c2708087010a176c5db85d1206e3fe480983f705252b6e0438085080a20bc5db8869177527de29a80250042138428783b3076248b44fb8adb0f82101c5c083a1185e21ac6194adb810e02142028bce9393230c4e487b693ef03fc1da83b307620f2c3f88535010e0214102888b10ee2b6c59a8405172a2fcc5ff874f13ed2e5610280ff0fe203340938b9511de217446185e517d726248d84b3581fe1fc43e08b310d5e14140668489024e150477d88ee95b7009401084e10a1e2cd43e08b3117d60e8456d4beb910608141e58385019a049c47788c318a62e444a5827717d52cd60438085080a220c2038b90952b0d1c0f885a50b520fbc1f487810796158454a922d07660f2c59a8b3117cd2fae21983ae966b03fc3f88087010a14143ee80cd025223bc47888c3117226244c191b10a2e101c30b868517012a563f88b9b1746283428287dd019a03fc09488ef11e2230c45c8989130646c430b851695232fac47849f7876a0ecc42d87c10d5907c61f783e9076a0e541a385350f02024c26c8025004600640088081093e27dc2d0922d1522018460381f11756312c1368b35174d07c603084d90032009424f83b7076a0ecc2708085010630ec74f860503e22a546258c2310ee315a625c6590d5d2a561ca8023002209b454a86d5188e21dc60f4a95810a020c7688ee91e363bc40e1824b152930ee61d86db1e1130ee1ca80230022312c357865904da30ec59ac24b16693a7e1da8c0f1846220c6294c0f8e9e1ac2603c6c909163c3a548cb9724622f1a4fbc3470a6a006400883ef01020fa43c083950126020c01080f50b662a4450680a7044e106c4fb4beb93c6251a594c3b70766021404181e70c8a07c2548c0250a6a136400c849f076a0ecc1e583850fe2158407f8a91177e2e6c0308b2917d604ac47788c312960ebc21c8433086e2ffc5be8a890bfa300e417885c97d70edc1d98085010607cc0fd81e715112ca613b827517de2ca43588b2d0eb62fcc43a8bfe952303fc1db83b307961fc404280830ac21f740668b19172e2a4415181f1150a10dc149903d1f96070c7fe429387960e1414e8293238e0e625f1c8c312960eba548c0ff076e0ecc3f88085010604a47658ed311de230c4c491b10bca070c0f88a84868f024c1a38a911035248e4ea892296ff033458c4b7993d226ba598cbfb11062e6a565cb6d11062d321a3c7810126138400c80110fbe1f843f1834716aa2d5c5ae8b6d0b3216542ce808116a22d6c2ed8a0900c21b542e88f18868f008c3f180110fbe09b43f08781012613840108019159616642ca859d0102176c07a83471662285650a8beb177e092c0308b358daa3bc2598cb31049628846218bcb019a17440308edc96632cc45108a311422174436a90cc966303348068ed70ba201845ed4acf946a21a45184acb80461f8c00887df04da1f843dc8781012613845f18c07182e092c5658c030bb6220c43f88690ba22e7c6078c1b219a113435e885b0e9e302a565c7df180e092c3f08be300461f8c008826d004200642d685a901ea28640408bc3019a018476b4a9187d22b3c548858f15952a4656783e915222f8c5cd859517ce220c5fd4acf87c60fa45a68b570b2a2d6c4418b6c95230fa45488acb973e101c5bc4a9181261e045658acf019a008400883e307de03d440783e9004600642cc808115222e5c0308ee10daa2e9c32c82670d012a46008801907de1664040859501261e045658acf019a00841f180f5076e0ed41d984d9010a020c0128b7f0f821abc356920903e22a44445888315b61d3c62f4a91978e2cc45484adb9106) (ReplayFast.packedGroup 6 0x24c1ed87eb010e020c00c80110ac2020405282a306fe217c4908a9d17a61ce41c382cf08761b740308ef9064606fc74e4a65810a020c2fe81e89453021c0428a09871e20bc2024a03889a07d40498a3110f228a450a8a070462280c4ff834f06fe280c4ff80850106008c008847f07ba2ca41338a0913f6091c7e790810372414252dca6d10f22992516c23102fd288607f80fd1519287659e8879168907d60fa8b03012621ec0fa8b14901f03fc07e8c17101e2a920fac09303ea033a4e9c9d513a51ac635a86c70da62eac5d3874f0cb21ab41df885a83eb07d43588092942b021c041837503fd249e01180190e9e1d541464921972221e45c5478190021eb434b46b18d6221ec1018b910d6221ec3c088f1882629b2460d0b506023d9a3c0c085044a06ba358c781044a080c3588b808f03080c5c08085035e1ac62098a5a83eb13840fa85da874f04ac1a3cb2513b108061c683a683eb024c292852303e907fe3aa834483eb07d406781f1040607fc43d886f0401080e0438085071e2852100c087010a2db4637840d089a1a145c841ff970210345ad41f583ea2c0a0fcc2a7100207de49289c713ad07d643d8b1483e30e341ee83a2819f033c617887d1745033e43d8889176d024e04281f103fe0d1c04980cf03ea07dc29281a883ef0214010801101ea06a20fac1f1068e024c0678085010606a40f6c143014d033e325892081270d1c0ff84e1019e024c32585de819f0084008852501ed024e0f88a69068e07fc5b487810126021404186b1019e07b4615820103f2080c5168aa11766041c22581e683db006400885a30b3e28b40408bd701922c62067ca6916d213840428083004600445fb85dd019e18f40f48aa103ea07dc5168bb30b5602ac5eb837f1622099c62d82470db6403a0f4c1e9078207b2358c1f114d23ffc042904503023d521a3c1f103fe2da4042834711e223040d58a6902fe032451685a31856249c0c2c6b10336061479b4927810a18bc510417f810a05fc50e48c183e207fc1a388f10042004463388c101de168c0a28c2b10d2220c6358bb3089a11ea478c1f103fe0d1c0428c67035e2fdc5b48021002229a407b80cf0bae28721e5c24721850d1e0f881ff07960d1c4908a68901f116440743cb844e29a41a3cb690852319a0ffc1f1010a07fc53483cb03620f2c0f881ff14d20d1c270892d0c96176a1e5c1f103fe29a41e58bd7068e2fdc3c080830ac2031c0728a2d07ae249c2e781a7152a164c6098c670a0a03fc3ec8517130622e447881291597017c0534a9589c2176a4afd04907ea4222493c1f103fe29a446082271243089449048c1810a06ba29ec8c112bd07fe0f883cb17ae0d1c5fb84e1010a0084008817703fe03c409f85ab185617742e9853d208e064c7a2453d830e05f47ac41ff82ee07c41e58bd7068e2fdc04984e1010614f42ee864b0b5628b40658927030e3cbc7938f350f0e07fc62d8bb315230dfc0554927810a3fcc0c98f248a7b07c41e58bd7068e2fdc04289270a7a1ac450e8a21831a05e47a24a1d810a2a4229ec0850a79249e0f8834717ee2a5450e81f107962f5c1a38bf70f02024c5108acb145a16ac2cd8acf042e249a567cc131856138426c80851542181c2f4903520ee06047d74acb810e020c0658edd20263f24798829f203240ac588878705f2316c81c83770f2e2d0418d903a943b07c41e58bd7068e2fdc0438a1d029228b406580a3152a404c80c8f3105d62c4254ac5d718cd28760428a1d0a7b174c61585ab145a032c0bfc17f0a79287604286b1143a30ac2d58a2d01962a460bf8ff8943b080403d8a2c8d6302147ac90030302411a1e5c1f1068e2fdc3c0809309c2129c3588a2d07c228749158149079630ac4968a690bba174c51086db18b6319c4418869176631ac540c37f089a11fa496c08503510f2e0f880930f020d1c3588a2d143a129c00c8149245600945fb84d9010a165c24f892d18ce0f2c54081a914d12a0627081770bae178451043cb8db61b2436a8c5b189e30fc32c87e7079619f250ec1f10f020d1c3588a2d0106287409f80a6943b28745348bf709c2021463385e10bae419c7c8818120412886042903720f206047d84a1d8106087c05348778cb219f2358c011094e006408b8081022e129c2dd887700c22fdc5888c670d62287453480cb0bae3b7250ec085036123ce4ea88f290ef020c32580a68d63045c0418021002203c4053822908422eca1a3c38d03e21e0404984d9010e02140128019002215843f483470b46167c2c58a2d17ae127c0408c1301fe01843f88c07189e21dc1ee83a30a4a03b453489f70d622e3450ac44707f927de0428ee91d92062478c46b18db61b5462d8c3f165a312c5a083bf0d6121de0f88347176621dc635886b18cd21de0f88bb301261e042c58c130b3e2f5c26c8019004a127c00885a3010228b40308c07189e03fc2b0887713ee1d3c42d87c10d5527de0f8898d97663b0462d487780c20efc22b8459181e2d045508c5b06ae09d40fd86db1d39203e0428083022230da1a3c1f1246e316c0f88c2b12420d1c635886918cd1ac61c383d707ba0e3413a843b075e252c46188ef08f60e8c0f980c7024d0d1e22683dd06fe11e20f8c78101261364012801900220d1c29a81f10526203c2d285a70fc2168424f8b511412))) (q (q (ReplayFast.packedGroup 6 0x2eca45dc3ed103522e60e1815e901f0f0423f47b582221ebe283855a8f030124249808d0d6325944e688de8a8307cc055448d8dd60faa21dc37d01550fae14086ae87333fdc2758f248453112411442a989161cec89742a38cde1f2a114c27d06da0d0210ec6fb103507d61f58079029d06be28e87ca8313115c3b0418587ca11341bd8478825b1c0437d8730814b0a841d791c5123d024e0ce8f44804307d40108093014a088c096892c82ff114c514412d810a088c041818503d2165c2d585a30ac2031c0728143025a1f4c3ea8b54825b04b43f5808502fe2b0c55f8ac714ea141408081891172262c4e891b10a8220042598ee503763baa0c4c0851306145c2e781ae82ff04b43f5818916aa2d445ab86dd0a0a05fa0c4c189070a1fac04281af0b9e08741cc8947129222e445f89d1130a200428b86dd0a0a2f0a10ec7eb048e2bfc2828517130622e44e888010dba2bda0c4c3850fd62efc36e880113a222e44a38399048e2bea0c2c223010a18f40d58143054504b61ec83cf156502962b080a50042168c0968a530b2e295c28280930fa628ec1ec87eb0b56293c36e817f9002274445c89830a3104b6010822d014a00842cb85ab0b46024c0c287eb010a020c2b0817f0b9e18f40f4818914ea2a245428a8d07b21f4c0964189810a10ec0c48f3302f63fea0c4c085010606fc0dd8fc4830b050c76a412d8dba1414400851713a204ae4f18982814b00842d18093045a13842f080a510fa21940958a711496296c1f38a808257031c0428185010a1ac2052c4e10bc2021453686b1018e02140c240218126020c00c80110ac207d4052878107b6008410e887110ca2edc56f822914da1ebc2cf858b01022f6c60b80610dba03fc09680c9091a2db409583dd0fd223d41d288bd048a2494154834d046202aa096c085025a3b4c75f864b03123b723d7c22914da13845fd85e1019628b210ec78107b61fac0428019002215845718c6f10fa1f3c5dd821d0b3e162c407808117be306c03086dd01fe20044ec88bf11ee04ac0f9848d14e217640d5448d810a123210ecbff043a032c1148a70843b08a45ff8c6f09c2021404185e114e2175c0bf8ff91f92191410e903503862a9a114c085045206a2010c093014a1e040fa80210022031c3d78ae318de21f443c87cf1776318c3da880f87b61fac2b0859f0b162f7c60d80610dba03fc4008347868e04a23d7c093014a1e040fa808500420044436887110ca317c5db87af01de03d42ec8229035d1ebe01080110f5e1ed6078822906fe11f23d7cadf018e0f6c3f58019002215842cf858b0a4a03b40408bdb182e29b403086dd01fe27dc09488ef11ee230c45f898913b220043d787d10a82310c24586df18a51e06518886514691b9e225847a8d6306340bc81911e891a6e36c86dd17a510ee04280831f8e40140e18ff286470d340554321875e20044a581ff93d2273a052c1f501261fac2b081ff089a029451485cf0c9618f4532920f10be1f0c3e288230e720c8450a874f124e0c8c3e786b113fe27ec5038a2514160f6413a843b0d8e0e1c40089cf1186252c4d783af0d3603ec08084890abe2862358c7eb0f0229d453d8a9914fe1ac413a843b0d8e0e1c46186e7135e03ec510869b0912157a3c0c7eb01fa1e0455b8b1f17121ac413a84410d8e230c37389af0f6a1a5a3c0c0fd07b61fac2b08387087a1b9c5578ad304f20ebc4a5894d12a6230c45c88bf139e272c4c7880123f22afc2cf859315862b1c28287b70d161502373c3db0fd61ac4461894b075e09dc13a8b388d630f6c3f58021003215844c089cf10021b7436391f10b3e164c5f781151816141428b83c5019a0f745b043238fd62b7c518880f06462e445528c5307b20e1c21e86c7075e252c4a888c3117a273c4d987808643024c04189210d622b2c62f809311761b640fa8083003200442b08321014e09d41ab808103f2167c3e986e68d6321e420a8b0c83ff024c0ff8383870621f443c8bae8707317c4438bb683ff07d404980830ac224dc0ff8adf14622edc1ad86b10706017c0538227083e29b21c1c32307b2203c3f5812b1d3a23bc35a86c70da6230c6298c4312961d3c1c191f716891ac60f981fb14ca2a92191c087010609cc13b827518a62d143a78457069507fe0fa80930fd6021c041856110fa1f3c55d8a0d07b20c8c40089d9117e23dc50186b1069a0d3c0ff8b209407020c2b0805f00c22e5c2cf8593014e2e6c5cf81f3044e03fc09380cb14951ac61ec87eb1002275c45e892503f20aa41398277210e2eac36f874f23e90c8e55d86b50d621b7436387c1172e2eac3a786ad0d560efc260832283f30f643f581f8886b271c4924383810a10d413a83af07060e1c8d68b90926f2bcc43e8b14814b07d40498083014a2c5443c8b0d04622a42052c44d03ea024c052832091772b7c43c8ad68dcf2fec43c8bf28643020c118832115222872190c08701060dcc23f83b5068102962268a290126280c1ed81f50fd602943b4887906a6248456f880f070e0b3c21d82750db20ebc4a5894f118622ec48f8937054e0c8402f873906470a8c42f40a583ea024c501823114ca020c00c80110dce0204052837f15ae2a7407e83228dcf08c404280830b3e02ac1bf8bf30dce06ac52d80cb02fd0c8e1a7827503ea08c4532844d1452) (ReplayFast.packedGroup 6 0x26c62e587ca93230cec90f4669936226443344c238cea19bc60fcb110bbd2e560c08b949837070c0464c17806e08dc04491c323a12e8e1888bf311ba234c8ef8ba30111303e46880889817204432788ae980f21844554c03a37e02225ffc21101352fee229882f10c10a8e33a82a297e70c448e04bef863647725f5d1c305a52f9e38987970e612f7e3898bdb8f261cc25e7c329243d051e0a391ba97970c9c1e24bc38f422efe33b8730977708ec1714bb7889e2a925d9c5f1132a259a5d5c96311892e8e00282d2973f213c3024401906610025cdd1bd01192e5e47f88e101192e5605a815e971b073c0b983ff0f861ee42ef85e10c9614ba5c5c23705a52e2627c91d497032a9452b4b7f87e20b925bec66304a52dd6462896309212dc602091d896db193c2dc4b698342292a5b2c31b05a52d8627b8059061e026a5aec239005927d60d089f4967b00fc59e4b5b816a058a5abc68d09252cc62498a758e8a26f44b44a4b817605ba50ec6a10ec104f6020808c825f04bc09e83c4941b13d424f4a0789ee016404d49f5817603c24f4c71f05c1278e15d808093c3070c45c80070119277e35084a093bb021c02984831661029601780a48c1b020c3064949810e25224eac71d1439252e01d894a939b13e452549c789e648224dac7e923fd1a663f786988d2f1fbc34b453f8fe214fa422c7f123611ffe3f587fe90071fac40147fd8fd61ff2400c7eb10011fb63f68844908f1fb442348438fda210a4d6c6b9233d26ae0d08a069347021c53a496189f22832494c961125124264b0890891f3258447c48b593aa22d24adc9d5135524d64ad893491cb256c472491793be245a4c7c9a3131d25c64d189709353271c4d6496f938e25ba4ccc9e313c126464f189a8920727a44814965933227d24acc99912b1040e4e68102801b27340064951939a2592458c9dd1161253e4ee89b491db27744c843af92a20eba45ac94f075d040e4768102801b22d400648b191620032496c4431259251e2868946843b0fb410e480b826e202a4a2c6e11289061644c818496ab021490b4171810a05c20b6c08502d905ce042817282eb02140ba42e3810e0b8a16ec08705b9129624184a496a3020c8d5409b8106026a5a6c3d5191910161c7840488070e3c20143ff871e0ffa170c08705c10b9604382e485bf021c16f416f810a05ba287c4850a1d03161c980c487470e341d144a38906128a24fc483093d1986243866084870e441214a57810e295a010c86300412d162c8921296831bec74449bb937226564dd8994967b0f1409e839b01dd2ce613387e703e12cd627a84e4962317045884b31807a08ec0164a078106281a596c4d50bb92ca6196921a937b26644de4b1f90821d1a4a9c4fb0b7a19044a94b19807e09aa501c04f00a20f124f3c087140502964f3806507ae029257bc4f90b7a1904303494d8062048403248cf92b6233a3dbc04315ed09c61d787b723962532134c271002a09a20eec1dd07892c462df87ca961b0b041e24a8183262a02480c8b7120125561d7896112a923f64ef88fc96070f9423b4a578e42295a57fc7110e1e19643594afb900a22ba469c9df11a52bde09284b100c92a560178a9493ff02144ff4ae3871e46b256fcadf1f5e062c7a34adf830e067c83b4a07839a281a56dc82d10b92b5e8f7836a95a7367c6c5886f1b410cde19b83c488030e3c2288400959f04940324ac7958e064c0be81971e892b1e563819f03163cda563cf59030e411a561caad15ea0d545744ab78f821c74559c6af0ecd2a9e283858d0ab52a961c784009543117c1b34a9d8e461f2a4a1c95b12852a6628387ca952b0a7c8f64a918c8629b2546c01d04d52a2600e8266950b228c66d49079346241a540c17d1e81239e30f8125041101b64ef88e680d701b4000806a94ff0f0423b4a7b820e482a4b6c9d512d923a64e688e894eb121c39084e494e31c8c39087ca91f723ec4ee890a94db1e6440888a4924316f4490491392b6244a38dc71d0e361f2a532c45f0415260e1ee847687ef0fdc4c14a5b816a034252bc24105c9292e42b860a948f213c3b14a35947208645264a31890e1f2a516c71f09c928a61f38476944b0f9423c4a218476099a50ec79910921d8a488c9bb122124ae49589dd127128662de860a941b16f44278a0c942b16f4506c63f0c15282e0428a078176485a501c71f05c927fe05d85c902dd27ee4a0897c8f930eec3e486ac901b20343e549f7872a09b24f3c02f00cd23fe4dd88fe93971e743b149b39eaa18cc7c749af847609aa4c6c46d08e60f124c4c393072200b2306c60d235526164578755115125064cc894092a7076430346298c52254c30d86272319254e31491750c2645f2314c61d0c6218a48b9494b8582050404049498e321392306c1d303ae0f12304c60d09aa18223a9c4d709be181a3a6c7530e9a13924a3c10d0ab124de2298c02925b20943f688670e7e210a493c38d01ca0f841d143fd871e0ff2492d227124a2edc4328bba924b21c443e8c6e87070e0c4c648db80ca22f646d89dd1189033e45e80cf244a30aa490c6410bbd0ff622883fc91ef113423c48c9939a232247ac8f5148e105451f48f5882e10ac57741ff83fe279a477c7e10e0222ea461c44d113211fa082c4e109b204142268604917f27a44f348bd819e)) (q (ReplayFast.packedGroup 6 0x3f8a3adc23308b61d6c64385c30b8247fc2de8c8b0306329467bd13703863f82645cc87016a170c2de84b5191625f44a089e9061e406c921830306cd322e645861b0a05322e2749156990f170c83285c309d241aa3adc2330b8617048ff85bd0eb6322c643924c991713a48bb4c87990e060c8114c87994a070c7f58fef0c36321667b8cff082234a23add03f20fe46449248ff08507178c91b87e10466170c2e091ff114a0a0c3ad89e8918348ec91c428389be178c91b87e51b3a1fa43f085290a4608cc2e185c123fe11d423684731776137c26a8761061e08cc2e185c123fe16fc2de82e3003a0a0c2ab84a10152277c03e8c85191623046b64c858b8616f46438d6f118332144604c878466170c2e091ff0b7a491c6cf8c871ac20a647e890550386433a6b7c30319b6335c3938cde9adb416c92780b52029322e8128fdd20c1321e6b68d6e990b32147c1877f1bc6378435c8dde990b0c0c794830d03063cea460cd9f2046321418488c0990b32140648db31b6e1c9c6da4c859916321c3938c849b3f491483f4d9d89be1e543974d998f2a47da6b8c7d520cd358e4e989c29a631b1c6984d619ac21b1c6b14d6f9b3a330420b8d6e9adb35b46b88cbf0d7e330a6b8cd71082e367a6b8c6bf082e36626b6cd710d7e35b2931c6d90d86399a6cbc6c10dae1b6c6cb5261a272497e2758f94a4bb204426285b8a487490c7bc5251895612bc89952378466170c2e091ff24a248da92dc04100cd49661208b10a4af0c0c18683091ec148de26f9236a4ab016c25052518466170c2e091ff09be0e44171511d807e03ba80dd25120d53f7605a8fdc9f07406c88e8f83016a3ca62788f289f0713c47c15243a02a06049274f839f06490c794511d89e23cea80dc4f11e393f76830901b223a490c7ee525389d24072928d02522ae490c7f3524fa20a49047ec524d89d241c2925c4a91d4949260e181831949491e2e185bd248e41fc830878b20e5491e9229247016a49240c192411fba1e2c7f65249a23a1e2c8bc5247a0361e2c8184ca5996232942088ca6a48b40fc8c88ff1016a490e0c192419d8622e68db88b8a47f1b8c625428389b61384013801d002a0454141523d8956449291dd23b247a1b6c3668d92a47b48ec6cd86d51d0948ee36b86dd0da2364291cd239247639843698e68a4771b3c36c8e62a47336046c186cb1af948de588923584820b8a4e5c84f139548c60248492945b021c516522f908217ca916c1a316a948ae29b922980921242913c71905c52e365c6816ea44b010c248522184ce09ac3798292a42f1f443fd521385121ab28f0c5c902e10a0e016898905060f122c8c5070b22156a3e2c7c505124782907c3ef0b3a0552905c4431085482618982d493bf130c02989dea3ff111c55251f9904a210a8fbc7130e6547c62de84f909c92e5e0248b96a3ab135c3a9c7530c0a116442d503ba076292a8e5c7a10c96472a8cbc5bd232d47360d185c30bb9472e23a8811115d472626f85dca38f18fc5cf51c58a3a148c74451bf829604dc1e24b9f89f22e7a5cdcb9b118946ee0d081d1149546c632685df13ef137c39740d793ee035a8d6c8e512fd233e467897ea35708dc129519f92a225e28cbc4fb0c0d46361b28091231746f449c5175837e02428b9c4f30941433600d8080a16b17240f74ff79fee13924ffc1e113fd42ae0048066a13f198c39a5089a392094a5bac4b116e9421e2e3872309c942064728f18a0fb0c5c048507780a6120c26089c6a0cf0f3c3fe505186364702824c8dd11fa057a823c483097e271a81ec0b51f99114e417845310b540ee2288172a06b0c6c80cd1d716c93b7e021803109662d5c5d58edea0271d144de88e2a01f018c1ca828f04cd403631e85daa00b0a3c1274b0d872a093a158c2b1161904e60a681390789400e1f083a2867b0cf419f83c49ffb14847444337866a0cda0f1c1e303ca0f12286c50d0ab53fee0d280bb02e52dd63db80430a6e2dd27fbc17310620ffa7f9c0bd0a9e143a7e7c25f00593f360dd815e931719242ed453f80aa015c1e241dd83be077228bc5050a7e145c095898a9f933f240404fcb88a620bc1ff4b97972e057a7e4c2bf01553f1e11f83c49f8b007413641458ec61b7c3b34133828a04cc1e24f178a263c5a7ddc31b18b63d9e8da80909da7120c7694f59807648a279bc03d01020ad40554f3380ba0f12793c1b901193c6e05a80d29e3306fc0464f17823e034a787c0bb007614940a180f09df315142874ef786360242778c5290bc13ba63898b89810a2e22773c2410cc13b9614e91ec9dc3049402080649dbf04740324edd84fa0d0a76bc2df05c609f4227834893bf13d44ef4ed58622023a769c71316693b4647588d69d9f1a942514ecb8fc60f8c40e4e9d8a6e3a72764c32505bd3b0e0e180909d8303bc3f480f09d7f19342ef4e9f8d1a378274ec68d091d3a2638b87150f95368607780f1191b1fa410a4c6f8fce0802635c0b5030222e2633c2410d01318e133826b0cf60e8a62fc7a30e65316e1788b6498af14dc2484b65846e2d92629cb110f961c5c2724c4f8f261c4c5df4c478da2330a50ec71309ea1e4c50e4c3f96e222f40314c3b804e09aa58ccb19074530de24980f98d624702079c0f9002603ca619c5c10b862a92617c71905bd307e33d8673183d) (q (ReplayFast.packedGroup 6 0x268c3e54a31890a28c20bcc17920793c6e08e81791e3546ee3f08818880317248dd416b82d61002936c1bf0c3249b296ec4b316ad4b6e17e80888ecb085c23d475f8eca135c3af4b5d817605b202ec48300ba2d7296cc085158d4b5e2f4884481d71fa407590028447039411152d58fa21b4c969c3d90ff93c4e1ed8f12a5a30f6436c8802a59701e41644c43860244325d3c9c50f1d2e1603082a6960f310c5c28b0704064b2c5d34341889e0d02621cc43160d4b3e3e786d90ff9310e20a8c42a59b03940d452cb8842310a799c7d51e654b2615a826aa58f22fc8fc52af810a021c95752c588ae217a961c8250fd94b068f582d49ecf3d9c5b24a618d8e298295fd2b91f1d4af63208232905320a43f652bb8f2e47da1d2c3df0fce09841d252b989d644ca95ac7e32569011e022804711694ade1f183a2a56b0f8c40f52b387c61f8c10a52b189c61cca8d9d1b3049d4abe2278684844702140d48223255e06c25d1c2eb17454abe07284e107c20e8c3f485daa55b120c242905aa5570d9c8f78088a55321440ed860aa54f476c02486b116ad4a963a489bb0bdd49b693685f0a54723944cd52a180560b7a94fd18b06cd4a761808f9695430bec550529b846e474294cc58f24314a5e14b82fd06d54a460909290a52b01640165293846e0b5a924c2fb24914a4625d806aa51f2dc418b928aa51b0c4476a928ba3160d92944c4dd0ecd077e0ef80bb1fed29d6346831314e94a0e941914e873f0f841cf51e9846e0d948f4893aa4c70164931527ba4f6023a943c3f505ad4a160248b56a507139c89d5281a1ce0bd47cb527f81762da42e58b5524fb3b0429580f0951b003c546527b91c626f43a35279803a1204250527789661a342498969137a1d0a772c0331dc929d653a8492a4eb00f44d752738e8a24d649a89bea4e3014c250526f8cb21aaa936c99b11ca0232935c2df21cd01a65d58068a3db010c25991ed17562d5a0e5c4e7229d02fe05f81cb02dd49a61ef839ea4cf0ab411c8266a4cb19ec33987caa4c713dc4be8975137a23b42f985ef036a14d404d84a5061e1a1c3a452598436026a929c31b11b525561c3843d12a91a6613b86570d31493e3c58502a49b1c4c8f88adb09c9492622f836aa10348ac024908112d5124625880430a6e2ecc248524783260222922c4df0bc1124e0218492a48708ec16e523d8cee1cda91dc5bd0c7e176a91cc5fb192948de2de8948908b0404422451b8ba21f6428d4f33879e1ffa767c05d1d9d2db64088b6c80b7016c799519193c223428bcc9db100145de3188502a2e716f42798604944b0de45125117830e278287dc027002a03d2867c2a1216f07dc400507f847609ba839c247218941ae6cf913aa0cf233c28150618f1a140a59ac4831669417602c84f7093d11ee1f3847aa0b704242ad50558086315a818c6d903f1405e013826c9fdb070c09e4feb83323e0e18380889e2716043e987fe8bfb17f47894e538ab645cc2ac40518472136c270803d00a200b26bfd2631b061afc6bf4b9b80822e6c0334e2585ea0c3487d4dbb89d63aa264dc2f506020c3486e42839b760a0c64d4dbb9b720c3417b8f6a9b7332747c34dad9b5a37046db84071b7536b66d68db9082236ba6d6c40b083a36b26cec30321f9322e25b84b12245321e8928985895a44ca3ccc0eb1c49090612087990b86170482a822b130a27a2552ca030059236e02088db011d1e6612087990b4e2a941204b95990e322c7804799972a09041f7881f0f323e0c2e184df09aa3674370875d15c60b8a6cecf8309be3674588838f05c5367634e8ee6972b09043f08aa5843e178a141c3051939090680b84f10506170c120830f1b3a135426f81a71ca616f47f54241a02e2e541a68d9d04821eec26a84df0b86170414181a71ca616fc4f48ae3154a41543b383c1077e02a440286af018a277464e8feca02f36747eecfdd1f2d2e566ce84d509be170c14181a71ca616f45ca847506561e744558ae305c13fb60d385c30b7a13c42758fed20e640c48bc8f7d83863fba4f0d1b9237a27825cad05b1efa3f6c80b911320ba445c01a81c3061a2e5282dc4eb09d23e1a4bdc8ff12f5415657191ff1151367612082830f2a36743ef903f844a22ba80dc299072e096280ac66f16213fc646980889fdf00d45ca4feba036409405a906a8483090426f8f8305c53f762748f8c9fa304340164f838722496272ace551f453da627591369e5313c4738c4eb2275090626f85c30b820e3c55283391622090416f4e5386762ffc00e82de8507394c1414e5589d23ee25cacb95030223fc46b80889ca70cec2e184df05be0b8400e840116a138963f483a4993b0c0418390b699370c0c64cc2fb1ed10a0e14185c309be100417182e10722090458885e30fc208644c24c9389d644e22c2c5851926326c64a856d1931326e2ba856f1cb1324e2c28e531926161c72a45859c4a161464d8583193916162c485851ce138962b585710ae6327a6f0c8bf1339377e2758f8a9b6b35b46d9c4e91b3f13ac7cb4d7d8cca35f26b7c4e9225935b689d8d6189e23e32652c4eb1ef5322e2599122990f12ac25c8efe881f10a42078e248eb712d491e4283846611d42f192370a4614a43f287e91b3a0a0c3b487990eb6494c812475b8466321c2e185c123fe16f43ad91432492) (ReplayFast.packedGroup 6 0x4fe62749138a7ef13bc8b34e9d895e3a72939cb8b116e23640444c5f9ec613ac85d430ba4e62e2a17cc4d718bd0bce1798f6305f242b2179c30b05e63db29fac4e91ac14fce576824b16114fc601c818f072e03429f7c1090ab94fb618382f521594fae1cb8256a7d3402479580391ec5402601b803520110576480815ca7cf0ca461753e58ee22c7a2f9c8fd132617ca74fc7731d3d4f8e0be8f5a9ff3061c0cf8ff8a7c3192445553df883a337a9eec521017a03c2734cd7f1cd239943638d80a5df014c977420b88c618d4105504d830e064c82641cf834e073a85ad0b502e52ce615a803d04762ce493a53db8b7a181a9ecc2b305560f12854c193033e42a29ebc0530982020445d85baa7ab16042bd8dd8a7a702ec0d08172a50f08dc94352f18b7a069c9784e2b9cae220471553d18986127a77ccef90f952a960e1922e8cb706fc8f24327856a00f49e5808724ea08ec13393390fce19f424387c10cb62cf416f80bb064e2a929e7c44d0ec54f368da82d4a7934acc07a432f865e4f226f0c3931bc14ed626293b4a7970e341c88266a7930cc41e253c7a3821cf491851ab853a46aa9cbc38d272d4d963d29364a78b1ee4100506f833e061c83750cf87b2433a9e1c3bf0d65400e3f39002a783014c25153bf8d3e3b9a93ac2b524e94ef602d855509494eee2c08800a73f069c9cf4e318f8614ba18ec8651c61073e2e180bf034e00fc04285c316d202ec0e7408d8082234446a91bd11920234047831d00c94ee63f085a723f54ede4d88174a457237c4a8922a8c0f15242798606a76b2044388431d81fa110418e80a4a767176c0d7c523035d4ec602c849ea67b05ec0dd933e953b069499e4a5785ca295c54e53af8d0e1c329a7c61f269d035e005823501ad4eb630f8a64a757137c9d4c50f0e354e9e1fa92c0a74b06944ff53a38286278a9d0c1a3266509c62198270a73f192c29285e2a73b069c2f1531b8346170c98d5387827e14949c35181853e47b23bfc76f0efe46029cdc487047a00b26f0c38d01e90cee19d8b508fdb170c0ba46398fda378431c5399828614942dd47238e460b7a9cbc3dd07894e5611c823d0d654e4e31b8502a723205c2dc538f834608ca4e6c6410b7a27329c6c3f524114e2e27d81d90135183e2ad860ea7130fd47115387834e03c29acc4f726b14e160e6922ca70703ac2f153818f8621829bfc94709494df613e82c4a6f7112423c4a5b82fa04741cb8a5aa6ef06ec9bb5313836a282a47dc17d262623ec9a3535da3a224ac9ae53798fca14aa9bbc17d040d4dd6451847ca6e714dc5e2533b823e4cea49fc911127d4dc6226885e9df3147c77c536f8a6a48929b6c83108054dae2c788a4a6d305f4989c3f526254d9e40886490b693be605e8ef8a6cb2044384535fa6be1342855d0ab049d4d8e1fa8160a6c3117c9ae488f88ca2104447535f8a9212925b0cb6104154d7618982e906cd19a632b86690d2d4d6e2828270a6b312fc250535787ea0b524f1c03d098a278a9aac3c107860d0a9a9c1f705494be61c6839104d90706346932e817300ec09880b901e104663c692f8819711740e0820b01960832081c2b9055a0f12025c0b30096046429d8102a6a313147ac534f8a6e4cd26b5c35b06a235aa972c4c525c94d3601680b9066d4cb609880b90229042e085932ca68f06ec9a351218efa1db489051958ef61e2c8ca534b8c66140a99cc03d05724ce25b0c1b516c14d260138266a68f05f45325345928e00b29a1c3130e8d4d0600580d8a67f1194312820a9523213c548533d8b86178299dc18f041d4ce61cd8266a66f0ba40be83f52412240498952a590824a9299ac1bb0be14cce2e18170a663192499453078b924c1a997c3130e894cb6228816903d54cae232836aa653177c2f1852316214c9e0c9820a83bf170c0ef4ffb8b863fea992c46304154c8e0c9819920014c86041804d007a26227e7c2651f9d30ee0098c3aa63f05d41c980c31d114c7626f8732a63707340b85007a14e066c8035319836a17d298bc72f09be176a98ac37d04d14c4e0dd8160a6231c6419482e0a61f0e4c1c78172a61b042c083911c976f08ec59e49b18b9a26c259ec2e3176e0b7a0efc083141606940ef41cf839e017459e530b802e00ac133530989f6026a983c0bb02e94c1626b8734a5af1f9c10a52cf8f721f043404c678e320b8c9818c66a4fb043493e527f834249fa80dc03920353d9e18d8f66982f0bac60b52a98c8e4aa26cbc879259d322e0179246990f322c6434985896226126bfcd971afd090632682408ecb112c3b252678ac64b5a414c03d24cd10fe21f88288d331af434c520f8212483a77cc5c51df1079627d81e508ae026a981c71917753b9e3908ee68f330f843cc45918212164210ec7df04394c0626b873296332c6413452ff863606fc7b352fd8f4248f21c3c38707120bd416b4f0f834a3c3a97dc5c30346177a97cc46506cd4bde2248348a5eb1c64399527d821215342a9927ca5e71f9c33e49c78906271a1c5c38b070e058a0c4c1890eb94b2601e92c8a10f021c84352f18c821772977c4c11eb14bb608e80d09417069450552eb895a124a806c5bd20194ba601e82bb04764b9e33b826aa5cb04e404052e3816a490618b9240a5c313cc27252df81ba00b2823c7190e6140f602c90469347))))) (q (q (q (ReplayFast.packedGroup 6 0x35166ea8d450bce352a6eac5e90bd63752746c409084210647004e41a6b239047468e44a80f01649c580aea3a700cc14b91d2a7630a5c14f90c2a6b320fca1c532d90e250d2594d3b1280d01960f9806485570aac594477f8f0a1dfa8cac785232944863c29120809706f4025529b85ce4a6a11ec6730479461e1f49186a307165c8c1503b817640ea7f9c5c51fe502de27580b6939b076c4e6404f809e4cb26cbc05926b114361ec8d96821b04342864ff7810a3fdaa23c4df0bbd38ae7158e5aa0ab12c482a544592720d92a21c4af254d5106424875c9767070c30d8bb2a813012442784f9186f1d8c3ae830f0d0e30da4e5c4f91395019e019829700cd1a9e3379408847b08f43538660a87f1e8c98e8ebe838f24140e350898066422492d54198eea5062995c78926551ac63589228a87b1d5422b885a993b0c3464e543b9d1a3904747ce8d1d1d50e6a1d8e411d1a50e2a1dc86d10ea219c723445588aa0d22747c8811d1d3a3644388711d1950e643688651c853a3643e8e8ca86f21a471d543590ca21bc71e543386da0f949bd497192e227629becf8b00923c7a945d28b011d0dc61b8937c929b12c40219055175625324ddc9bb0e851d663ac82890cb942062549080a2e749ec2a4883f22e550c605080a4a5c31724042848325c1023646891bd16e20232a17c1d1245950b63f0881ea85707843055429805e0222984c04d26114d36142865f0d5d45e6041823b26992ece29b8bb32451255607e858912aa45e28c3c89f0de6206a03bc59b0212125c0aa850d0d5e01cc03b82850059460e11783e70212054a8b6c301060e42c269cd3010ec5349669c8d3510de34928b5d16b230a18548b8516b8c2e18848b550378c52461c8b6862b2305198638a8660973f163c2d2849e8f6b16f45cf87b512c1401e3bd91d91f6346b42814f359e6a401c7ad4f359e6a3ec40c690369e6b06440ca8f349f8b00f47e28080a84f061c1808088a84b50447545423888e20d2a10c05909ee1282a0fd1b517154a5629785da8723020c1c8839309064a52987c1a3261d507638991f0a83712e44995419a3a20c4c495c92b06c927ee43088a48e3f27ec28143b9a34a1c3a1c7c3bb07720e441c782dd05c61c7c1a45417846e4fae01c93eaa497492c756522787220e3c91354159d2212b47525413866613f438987970ec150462758e94a81f16ac0a9540d8b560552987c5c3261d502e07883e101ed502633a8c52959f12dc56754079e0612d478453b1897212dc8a24afb80b213dc241808315f54d1614e806a95f74ec493c93448d3f1e942aa854f0d3e1a9457d53e987ea4382409c8af1156204c42883c4a72b06d49ca4afb88e218fc57d87cb109622aa9cac377140d48e627b923927614d9e08885588cbb197435652eb8fce1f2a80ac1b5080e081a052c0a500ca47b2052d09100cb0294275809f00ca3b1a1f9c67520290296032809f1e0101a6165926f090209aa032c0a500d2019427584ad1f2a1dcc64a895109ce25e47c885030c66188c7c78fdd1f25019605280691b6613ac032838789ce3e42032c7a100ca0c6697a8f6c80cb12b497e8f6300660bbc0328f8f0c661edc46388c51192477c4b1897917164bac39e850280cb0bbc01984ad0086149454e8f3d07ea4a4c49788b7119225444be8065244a470c08b853526ce3e6a059c4e91f2d02960528d6d01662f3c87040a580d235b405280b2823713542f040a58e720d34122803f1f1a029424484a7096644e415b87a10cee09ac9ca870a814b010c01782f51916236446888d5116e258c4648387192a124c03287ef0d2a046c052831907e60b527eec52520193b7e2738f048ea712b477540b3816642ea034cfdd1f1a3f7404f80691e0115160f0809a80d301a47ee9091203a3b7c89c44d789ae18f42a2875280d301a47ee84f125fa44ea96ec7a30e6d4a1e3d18d609fbb027c27591ed1fba3b1c7ca8edf1e553f76275806925fa3f728f6c4eb1ea935863249317238a1cba64ac04325b917ce0dd85f302f11ec64cc86670f6220f25bac4fb246d01a662f93e9013e36d46b08043016612b42758f2b1eaa047403480651f2a231446588c90f42258c4888979244a139c29a8f9123863e6c5ba8649102222bc22d818f041e081c31181b5232e3e4a5bacf551e560474256848902a213247c7863316ea325431f8f92a38718dc3bb85029ac3027c52dcf01130f13ac76349678a6e41544208967053726542f7425785de4a1a059c09f1e0242446b0913b1f1a0a4489c87a101660a6c89980b70a4a027c78092f504ad0a6e04f8f0100661edc5ba88c7226e234c2779135274a41940bd8f828167358489d809f1e0242447c68043203a0a6c05980b68537424480e818d1e020474019848902a21324899898514261edc5ba88c7226e13bc46984fb226a022491b82f121c10a4601991ec84af438417882572386322a12bd0e1153a4a4c1fa9064816f13bc89a40b38b9e15840c6811d00663aac1838c8b072e236446a88d7123a256446488e91222018c52d93f101b60a4414d9065001602dc05985110b86095c4c587db227e14542318987040e255421651ed853a47b2034c4b300860a740348b56a80b0f64150540389d63e62a00c4f12275072e27481caa7ff13b489d490192022d6a9fec4eb1ec54fee8ae84ed2299) (ReplayFast.packedGroup 6 0x516a47ac13f02761342478c8f5162a23c45c84d119a221b1436e8cbe9a2332ec3638d109b1f01cc53d4d738a1e20d43e54d45889a4e5a615c38d0eca085c23882392591304e2248289272d2fde7348d7f1d0e1b246cd41e799ae079a5ebc44b08d22d745634b879a2a330c3648d3294f708bca0649ad844203940a74831935a2e1c73386cb1cc91fb607281b28cff198c53d88308cbf06cc3f681a889c73d2c0be8f5c89b30bdc7b6409389b2024c792818b1e61024e0c1809289b306647fc4413882632dc66284151969104e3048adf1a8a10ac2098d72865732ec3698d1484f70e8c3de80c4825f03ac1f0838d073e4b5c95980e504f6006401184e1160e17841958379055e080c96c837508d20a34097432b81d609ec1cf80e509c217841f092d7160e138c26c82150f761ef495986b5071a0cac1bd836d235e4f3c8ce432b81ca03ac15792d9045e04fc95f867f0da61b546158bf717ae158ca2e8c12855f29a43698a3a84f70f8410a87bb073e4acc96b86b5021609ec1bc82af0d5e1ab4241832b0cbe09fc24d837f118134be6978d8f1d021b5c7414d8f8d8a1b047424d2f9cc6397c35f8e60970f1b343688e8684f70f841cf80dd01d24acc96b810b170e09ec14282ae9a4733fc682886f1a11340621584131c4d335e85a816c908f34bc680841519ad0a161428846970f0de41bf883114f62e1c5848415188929ee36986cb15b120c656e8c5d0d9e3102157c37f0407363c8d08e851b223a0a0b4c3e10649042e101844702160e7c1f08215272e1ee41ff823f055e05a4192c22b08ed0abe1f0838d0906016c13f4169888e0f840858215272e1ee41ff823f064a47fc1cf8203071a05a4157840102aa280c41845d78bae17545f442afa72e08fc11580e507c20e340aa8a03013e09fc0f784db149505a622383e1021608549cb87b907fe08fc19291ff073e080c09f8169055e0b7a423c28b04fd0abe07284dd09be09fc02b81ef149505a6223810b073e04fc23d83e1042a4e5c3dc83ff047e0c948ff80e525664b5c10185c9149605a415787a50e120a2c418c27f09ba0b7a391cf910e4313ac89a41698c860e7c95980eb06fe229430185b10286132a085c44707c20e34115810b07fe3b8c0b48a030bf7015c0534287a80a1f3c3914169a43a080c1f0844702160ffc771822b08ee348c143868502d21ee41d180e900ba09cc1c693d910621f047e5816b08f64854075827f051a134c2f087210ec6517c2fd47218f4a1e749378b188bf70f8423b84d3071a4f641a6847b10c6091407587630d56519458c86e30bf607bc04f8a7b0ac21c845fe8ae118d21f4ca02872383ee1fea390c72128ce29aa390c7cf0ff6273c4eb88bf086a50145588ad9125a2b922fdc8a50bca190c2fd815500be1c8c39094670f9e211c7d48ac5178215c40fc4fa98bae159c7d481932149519e2158b12908f30745978ac918220f64423546588ee4f643708b18a43b0f84223822b1df30dcc23b472197fa30645708c690fa61c82391ca59147a29545378a6b0fb21c862b381f882170f84223822b08ee48540858ee3064a1c8a085c3e1088e08ac23b921525920e74691828704060e349cb8a31064a042c13f921d14061c8477c8a7a9fef11dc1bc8b189a470f8449380e50f721f9c0a7927507fd0a1e69183e1088e48541018ff707fe1a143dc828707453fde69183e1088e08ac23b921504060c949648723050e47fa691c447272d32ce1b9921c99570c3441d8cde850f292c26a84db09be09fc7fb8287243932a66548cab1a3e17b46954cab8bd617a46914ca9995632a42f38cb2a8c75184885876d21fd51863c2876f2279517e35a86aaa8bb125c2ad529d86064a72a2dccd519be174466952dfa33212842af52c987c20e8c0a787e72591042e2239215042e07bc085847700ae027c016803f029d485611c92149d9f3f3c96b427f81d24b7a13dc27f04f5115613e809508a9271e408870e8e3b1c7427246078a6a1a1c9e041db8a92271c30381db1d9d4e46020926ca37f14949784c37809230da767cecf00b646fc9c8507d837e41f2195c32b13d109ee13d802c908f1cfc43684430ffa07fc423545990562162a2bc79f2769480e3cf9452863f480c18f51e3810613f48f150ab8c9a178a49ec033127624f448b88c92155515638c82e0a8a71ccc74486750e6d0966019806284a309640028250967b20cc59e54518cca4532a27c4830999513687283f520d151261f4881ea35700cc8d54d938f7251226c8c6c31b25363e6c7944d1b221ae46ca544d8da61b1c7404d8f8db21afc3658d8ea8971bbc1f554498f821a0aa1cc739234512764a3802d093a044c2ae54358e7e507e4218791236f27144f7465f850a197c1214ff78d0a0ffc05d85cd1fed467e1df83b3058540361888ed505ce507a53ac77514e936de18d8df883ab07540ed810298d731ac8db8fec9b5f467c2814d638a464032212c719176d106e20d8d63085610947054d63883637042148dae8837107c211841b1b6d160e2c1850125a2358c3c8516b8f821f0c2af83c30d650b2e37582ca9c031b2c90b4dfd871a0f7c1e24cf98b3a47ea678ccf1081a109c2128d0699e333e4678842b1c0133e620a841319f1375621384151bf9374e11884769a97226c42f46298bca18a48b54d459a8a374c6a385ed1bb9)) (q (ReplayFast.packedGroup 6 0x42c1f0838d01ba2d740b9821703ce135426d85c90b96027c0ee9199050a015c25284ca906f04bc028822b106d0aae0c982aa908b0f849c1822f281d19c65ae816d18760e7a097c37f025d0b7611f82dc844708e4135412f871a0f841bc884525ae19c43f3812f162205140bb80eb00f6088a271d04d09c504be1f08379108a1f9c1d1817702162f5c0a2837907c221143f383a300f608ac08580dd02ee17740979396908b05141f0838d108a1c243f192b30b5e2c647658a39847211c2422c5dd028a042c1f0822b00f6053c42280dd02ee0f841c68ac7014e2d740b981dd09b60a12422c3e1028a01ec53d81772705197e14284708bbb0f84075814509c205dc115807b25b2088e53d85dc828b0514111810b11e105161bf8144864f09d486741ed84ea50141ec87d3216d06de44f8292828b014408580eb028a1f8c3f381b7073e03940f68ffb0cbe0c9a34dccd319fa105468e432786f21c4419390c28cbf178c117883706f21c42101c5ed108907b60a287e7036e0e7c07280dd0fc60144085838d04560de41b987110e6e430c19381ed16ba05cc3b2844b03ce136c26f847104060b84142942117ce197c7ca8e252152373441d94508cbf34046e443278e6e211c1938cdf19b61c9c8ae432784923304394915c83d72ca489c41b7828a1f9c3f1839d036e014408583e1045607d40a78711167230ec615809f0cbe3cd40b6869a836f014408583e1045607d40a78711167230ec615809f0cbe2d5441b869a828b08ac1f0821503d60adc0758927036e0c9c0aa83a301ba0e341b980a7028a178a41cc17d1e790aae0c39044828b16b42cb86490e221c3c82e847b0ce20efc22686b3162213f49d4814483d7249c0db83e1064e05542b083a302163fec10a824500a20d340f585ad0b2e192423d844d08920de441b80a7055641745f341eb81d6249c0db83e1064e07ac1d1810b01ba03a410a8051165a47245dd883917ce01746a2848306e61d8c053927900b209fa41ccffb06e620dc67d8cd119ce389451c469ba0d242647f2944d16a10c9e02883e10746042c0db8ffb124e0854075869b106e07ac19389ca8d370f840a18839056a0e3438886710d3520e640e88a10bc507ae1f083a3021606dc7fd821500a24bf40f58837906e4f8c7a44837830e064c825431fa0d2061c7ca41eb87c2085497e892726060e8c7fd89ca836f0f841d1821500a207ac1bc81b702863b2c18f92610cee1c4218fc10b124e11ec1f083a317ae050c765844d106d06de0f5837908f611341f083a3042a249c08581b717ae0c7c3888677106d0a1e41c84151a0a338c1438cb6907332d46648cdd050f09d414348379492296441c8837229d296669b8d3b10da34fa524d15322ca32ac7cd47eb9a4a1fac43f88671a551fae69d88851a511aa617a830d21cd0c7e085892703d611ec1f083a3089a2f5c0aa8765241e16b46548609063d160e04d80a6871713ac7d7432da7561d8a18fc31f016e3eba18fd09722b620e43178d2883db07b4825818b214d06de1f0881b06f211ec224844d0862042c1d189270eca2d7410a8051022e2f5c19686a9069a116c92181b720f20fd487a41b78bf61aa42c1820f121a23f40db84ef1e9106de1c581b719d6292466e41b78fd629646608cdb19d232b413a83d9059e06e40db831e94b321b46708cef149313bc51cc2cf1ee91aa66818d0510da34222fdd04b21163d6c1fa86a88b0718443178d2320960fd4845432da31e13bc7df42ab9a2632ec6738d151a3209d44368bf683d70f8410a838d08d64f64235886307c20e8c06e80e9124e0854028834d02160e34238823900ba17ec51c809f065a015c0aa82ab04fe134c26d8a3114ce29445228a3d013605cc5f381eb28ca190c4258a6b14ba29cc39f8582947317ec1f08215071a11c411c846b07460374493810b01d6079c66b80a7028601bc1b9827f24864ab45288a411492291451c8a5514b20b3c2b2908520b206e47eb4bf79a2a344c65d92d103ee50125f3cf09225612b489c4b518372329a4e5d0e51f2a5134354c2f5199917ee1f08215071a11c411c846b074603740748927021609ac0978203813e080a0f6c19702fa41e2097c0a7158e015c0b984db1d9d014635a81ed256a0f843f183a3028648cc09783e103da1f8c1d180e9071a1ad41498471047211ac9ec826b256a11d40a185fb0cb2014433e45fb86e64f642fd921a8a1f345c67d841519a107b61f0837904560dfc0f683a3029e1f9c03d88c08407335c56341ed81d20de41bf86b5025e07b41ce820301ba0e346c842038d6a230443b828a83db04bc1bc837f07c2143c07481ed040619cc072839d01d60e3434dcb110bc1080e35a820304d62f9c240450f87461f9c39b41ed86fe08ac1bc812f071a03a406e80e5198623040f6805105172fdc7348d7f0d8a1b746ca41eda5b207b2028c12f0ce60394074839d01ba0dfc1b986b5021603ac1c6828b1896014414284db02e50a2e034805d0d5907b6534869b147501a6354871309ea35143b140518ce60dfc1b9822b00d2312c38983bf051611ec4e581eb16a207b48d393ef00a2143c3e588491a71330e35a8d90997f330c6988cbf0d7e3302698c6d91a61330e6618d350d8634ca0f3c44b03cd364603d8373045648cc26580a700ba281c2388764972346148788fad05ea) (ReplayFast.packedGroup 6 0x15840aa41ff99be338443285eb0af207fa09fd2b3048a0f843f183a301d628fc66f8cd319c2290466487d9027e32d412d827f00e20b24377870119b2336c39d82790e4e19a209fc35719b6227c17b406f8036088408d81690472351408580eb07c2211c34d87e725ae0e8c921806f045e11b49ce813f028a3b2c186857904f604bc5c8406f82160f8496b87e70746098412f80eb0236006c11088f102d2112c6a2805108fa0a1c45085e300de20442ce860919523edc277918880df03ac1f087e707464b5c12f806f02a90a1e028847d048a03ac085811b0036088434d88f102d2112c21882391a8a0f8419582870ac2055406e830d00e615f4287430d9a0a34ec20a8cdc850f218c1cf8327050e34ec662830d19bd0a1e4318287087e328c6708cb50bd60d5c5428cd4887f10541a78cb6873f338c676841519910c9e0ff832719c61054676432b8fa61f6469d432783fe0c9c68284151a750c9e3fd830d139e32dc66388bf087d07fe66f8ce119ba4b0c0ff87fa84430884966430d869e0c9a142ce211cb610546e3427b8ba246140fac87b10d234f20b8cd29196217ac69f414599fe0514694414f9a222e1a072c0e50daa311a072cd2d0dba32f200dc1690896042c00d84df02e205d4110892701ca1f9c1cf81f51875006e075801b0442053c2ee87ec82a7139c877414f80a2006c1f080e50442054c49387e70fc611f445185ab0c921cbc0fa871111824fea00dc051029e006c0cbc22f26e9006e0cb814f021605a4225817109aa05b400d83e116ba0e8c3f380c323c2014413d92df050a19c217bc22b08f90b863fd81ff087d0b761958d0e850b0f8437592ca84f70f841d187e301d616c41158152832f042c0b4844b07c22d7403d8844829f08e40858169089605c426a816d00360f845ae83a30fce1f8c3dd85c31a8a01443b1872f045611f40a988a50b56165c24f86b30e0e090c9fd411b82d2112c11c8d4500a2042c1f08177029e08bc23e88a31142046c5ae816d02e20e8c8c181530036135426f85c30f761f9c2d587630e5e127c3598707032d090e4188d2e832f07d4460819704f6429a08dc0eb021601446a28239029e08bc23e88a302ee2b1c922811b0ec61ccc27182e10485053e0bb81690896042c075822b029e2d742f18ac68487090c142817d030e3d42142cf3903264102121c2f7050a0b741218f3b0326410a16ecf4d0326413a142c2f702fa061c7a98f5f04871dbc1898da880df01bc06ec39d01ba03a41c6827f2736136c26e92ad1ae5053e028822b02d2112c11c810b07c20e8c3f1814f0f7a054c075807b0b62090c8cd8a07015509ee0c7902b09d240e20cbc19d032e3ffa121c17727064784049416980a205a211cc05107c21124192421787c20e7c10a827f0f76090a0f3c3e101ba09ea0eec629206d01461bf8050828b105466a412f90de34fa082cd271a5221946954051828a07b41b98105042e08e41c6847103ba04bc028810b05ba272a082c23903ce4acc0a285ab114a166c2b083e1042a0e34238846b0f724b5c32f8217025e01441a680eb057a4d943518861020a0a1452f8a6b135a28f41248a408473197c0f392b3042e04bc0a2876512be16ac2cd813f08f611343f58ca90c12456a0f6c07b234d079e0a2807b03ce15848d341e7848a197c10b812f028a01441a680eb0a2e4afc0a181e7090626b415b84ca83cf07b43b2865f257e04fc08580dd042e079c04185fb071a28e413f41ed8bf6197c95f81450b3616ac28b87f3048a037410b81dd025e01441a6810b01d60f841c68379135a290c3af8373106e09fc767823903da3514654860914920bd418690f90f421cda524cf471ee60fd42388d231f791d7e1b9875e9487021c11d827e8ebf03ac1a68051025e085c12285170216051432f92bf0bf60de44d6859b0b561fcc921883704fe08e40f68d45195218247db82f521ed17ee1bc8a8d06e6197c95f8143027e05142cd85ab0a2e091410b81dd025e01441a6810b01d607b452183bf08961134654860924860dfc0538a07247e1d7c52485fb22d201948c94a498cee1aa472a4a438cbe4afc0a1813f014e015c9cb49ad947a29544d687d31826433c13b8a6283db32d466981ed199126b65228a3d03da295228bc51712bf051411583e100f6055228bc65f042e04bc0a28051021603ac2d5859b0b5e346c4d68d450a2e1f6c66e93971a5a349c6908d3d0bce341422584490c12490c67582cf21ee3dcc33b86a88a2f085c09781450b5e16ac693859b1a4226b46a28d3d0bce042c68280eb1a3604fc06381dd1486112c2248caf0c12490c080926712be145c4c7862f13e210fa521d397135b04bc0858217028a16bc5358a6901d6346c2cd8d210b56349c09f80dd018e08e413f805703ce32bc08085e91a761f642e885168cbf0f8432f88458456053a41bca5314d228ec0f68a428cbf01ec0a24217828a01ec1f089ac83bb02140a2810b07c20e340ee80dd01ca2d740b98765042e112c0f384d509b617242e5809f2332055432f84cb08e20af402b82851d9e4d9232fc38d00b2197c25245dd8b86176a0eec3e103ba051403d814e83bb0f841d187e7073e042c1c68469042e08842ee412f828a014408583e1071a05dc097883703ba0e7c1d18c2b108a3cd43f384690bbb4f6433841dd906e04bc2ee8177028a))) (q (q (ReplayFast.packedGroup 6 0x1f9457e4b918bb603b42ef4393843a4882061c393018649925c3ca3b18961d725aac0b71f192d462e292649673171c9324b2996523c0425d91329633442c583c9271fd12b6e7b48f9295a713ac7cd4ac789d644fa546c67724c1084e225821308ed0dee1f2837b11852a16224837314f708ac5144a69990215ec2c38dd094c72d1c43e8b4287ef0f6c1a383f694c3172427d942a94bf1b8c93743f78fa64eea195c50506560fdc28c4a598f9e21ec3ff436d88920db423f465f86da197a1d3c3db074d294e3ef9186949f16f42ef4a4980b6129229fc53f0135291e11591ce94870a241e24a3f8dea131a51dc75d05121d8a51cce2f1cd6102c71149a3a10e268a4f8d34d0d5e121c01649e98e261e4c3ae49cb88c20ba49ae49ad8f3e1cda4c7c79f0e5d259e3d192870e664c7433d8e890a3a262a4afc2fd05ce3db2335c66b0f5a19b2495d10706224392493c311062e43a23e8c41119951dbe3e8876e91df16cc47785b8917b28c458891e289c313848f148b9853220c243bc313163d08ce0ec823290df39d473b887d1c71211675f879f1089211e1168080908b0fcc8d848378f2647da418c2fd062247a2400c4eb030241920edc64b0b7a076a3f9ce7d1cfe21f471f47ed91924a423f5c3b7076607ba3e8c7d11b8221946df47d190e221ac6f3476f9bd6370c43e8de889c316fc27084d50d4d1d9626e8487090a134c33c86e328821f2a19ac23f066a30ba287c2e70a1d1d7e14b8033092d1d2e25c93448e93189455246018c024d9a037c57b00dd1c0622581ee840715a410146ef88c20bec1b3469b82de024a338c05309860202334c2f91291125617f82970929197e1f2827d058518e645c8fec8c5f3fb40e180b5209118a627590908bf723f40b0459b89be3bc47fe4517862e21043a4450f86260c2a271c79f0e65126e495929a892f010492d88bd23b112563b7928e88f712d4281447589f21e545234471807e45e2037c5d103fa21a4037446b87d2206a196c3e911420cb221fc44d15b5104e1f187e316324aca1f7c5a52375080e2f6844504064b0c4c789f0842f0fbc10b43fd8fc64ada0f4c167012a07a21cfc16707f90dd63e885891001044e0898fd0865b1f842d0881c865703fc2b4812886531f8494c43278a0e394a192d4590e650c36177929285bb187416e42f78652281a170c5d90a550b762588966858b11d49f042afa6b250ec7254287844a11da13fd4111d7909ee27d864103b2286212dc4f700b2417437484a48473316c8da8bee845f35e4569886b10fa220c73e4221805e460210bc5ad1039085618b928a83ff1b1462041eda382118494f41e78c061164088885d0f86157a0dbc62b0c5e42420cdc48709ba1a04341879f02d1065e24285df0a61065641a8a3082d31ccc341414588920dd423f411ba58e273a085c7e70d0503ae226889708fd03a65ca8be681cb21ec4348de881bb1c448d7870680ef451489c84a9225501d603a8f2b1f2206447aa407580ea06540c6902080eb3ffc0cd909480e73b147c2829d1ec101c6389873480a3137439a401b87c2014400d83bf064901be41285eb088a18e2034c5eb088a4b0a00dc051021603ac1f08d4502d2112c08d801b044201bc35a80690fc60a4c95a8cf9036e0e8c45085af0286178c164850f08261b6c0ff8cda80d301bc00d822103ce046c02880690d6a0f84162920d00ea01c403f826104b601cc03b86d114d629a4016407794be2c1c0164073949e2944016406980de006c110811b00a201a407282dd00f60512034c01b044203ac028806900de1ad40f3811b1a8a042c1f0807701d2065c06e8073028903761f087e707464b5c132825f01d60e3476780dd2736136c26e859b1ae5065e5348a611475053e2699288828b08ac05740e98fce0e34625865923ea120c24d84970e963b3c2708d7280ef1f9c028806f0d6a006c110811b029e21dc8fa8d9905ed01a6037801b0442046c11c83e100ee1f9c03492d680ef046c00d822100de32fc35a82391a8a014408583e1118203a403b8215028a1eec6c786ad0d5e120c4f4821680ef046c00d822100de03a44608cbf0d6a05a4225823900a20f8403b83a30f761abc50381ed098202a203bc06f0d6a006c0f382391a8a014408580eb07c2051411785ab1b1e01da074c2af160d01de1ce80e907c20e3406e939b00564d342408077092a0cb20a2c8a505ed01a635a8261197e312c32c86ad00d221da09fc73f241501be00d8221023605a422582391a8a0144085806f0cc60e7c09f8145045e065c23e873710c609ec6838cdf1a6e0b3c39490dd248636e213dc27b0e5a3e1c6dc9243193509ee6708cdb0e7e24b40b8c727236e1e3a0a2c0eb0d361f6c1cf86630bc605140b885d11f02417c13d8ca319c233342f583f504fe435c66e9243256509ee39682f52236515486b417187c2341c69f817119be09fc1678d3b0fc64acc9218f6b21b2436c64d86090e6e1e7c2ce881c827f042c11c811b00360884028839f01d61a6c09f830305d20c041a9834f03fe065c2f1814504f61744662822b00f202ba13fc57910de0b8213dcfb328aa3dc20ffcd37082a340a09fc06f01d6042c08d801b044201446a282390d361f6c1cf8169089610c41f08cdf1946338409f830d10ca07fc66a822f032e336c496835713da32d44e98079242e) (ReplayFast.packedGroup 6 0x183468e81850812441c0a7875503ce426419e8a63168e0d4458b4a638c1a34740a78755030a102488381e721320cf465b8883059e331c7f2892b14c608740284cc7803e134c241809d24b234b40748bc8867b0614204848316460b3c4958fe5013a34b40748b98859f137495041e7a2723ae4241912b196e119431b8bb9059e2c8c5d282791a5a2e6407484a9091601e48a28ba1141e162c2ca85f903ce2e745da893715061f641ed895516ed053e0c2860d1a3a44e43b4832b0812441c75b8cb7003e00a40a7827d0592312404e833d2132119431b8bbd17722e94432807900fa02545da8cc70b2a0452624c30f090644ac8838fe50092023c471894108c20da251fcb47169221945a1460d830a10248838cb715c218342308abc8c1b28fc1958185081232dc68e860d0eaa2b9443482311599183675b84dd0056007c558828d0c1a3f9416f892a960f2b5426e802b003e134c224844d0896111c5588ae5029e026c1728741160d28fe0c28409220e32dc84c846508fa2af23fcc87915b90cae34381850812441c65b832b08c20b3a23fc4870056005c2418c5118822c4c35583eb0ea22b741358b4304920d3c85843cb8e9e1aaa195c48709061fd435742cf890e120c5d683eb1579061668283cb030a1ad42048cb7090e120c684832b0d561abc3a782cf08fe1b4c6228865189111fe1df83b5196e31a4636886b10d22ed4616823108fd1b5636a86dd18810b3e1e584830d6a121c20481851a0a342419586ab0e9e1abc65b82cf18d231b443587f517690b3e26e802b09061ad42438409030a0f2c6828d0906561aac3a882df0d5e1d3c65b87f514c61dbc1a790d1059e34823fac3bf076a11e2195c6b5196e120c6288ce918aa1fe43fb87f50da61b74432887b18722f4462c8c25147e11342d584cb0b3e164c513805f17e23034118832b08fe03341ee8b629a1334141e581850d6a102465b8d0918a233a462a8ad510ca21ec1f28c59184a08c44614d09890e120c68486aa9a47121c2418c3907d62b42684c48709060fac3a78add15c221945724d0589ba120c68289450e69341e570886b15c934160c28c5507961ad426e8d05175a294c39a4d05852610745b14cc18b2a17e42ab485d98a21b2c61c43cb881232dc42e86b5030a10242438483189a1abc1da83bf1a0a0f2c23c8bb090bb1e243c390fe830b061466e47dd9982341c62e46bd8d862af21e6c6b70d7a2b621e5c45b19ae32da1bdc3ed1a09051626e84d306f60f940a2876683ff0f2c0ff8bcc87971aec684436d96be2fb45118c09079a2e3a0c2c0510d0e061435a8d1119fe102424380170052120c3d4836d0d024b3c3e687e70fca0f2c363885516d62fe4265807b048e28bc07a87dc87971a1c35a8cb709062b8456e8cef156a2b14432887b0d8a1fe43fb8ae5159a0f2c226885d0bf2132c03d8ac900be28045c7c0cd0655215636386c917b10db633d8687030a1ad46888cff284a102465b8487090a0db490f814f0742499442a8cef14c61b1c1a78b8f059e434242ac855261610241ee847899fb174452e436d830a4c2c35a8d11081232dc3aa836d07ba4dea1b6ccef0d8e31a467e8c6c830b1a1c65b84dd09a608746918d2706da1a1c35a8d2d1a0206146958ce686db1d9c35a8cb7090634b469280e90d8a0ae46348c6d10d621a45da8c2d04620db2680cd0115f134b6241807d0995349e2418d272246120c6ef4d2788121ad41638d23043a1a1c65b84dd09a6349c3b394330ede01f46928d2b8d8a346a694d16d1ef20bec7b14d278d6a0b1c26e802b0eaa061416f8d27095601f46734d278d6a0b1c87f90bb21c20b9c680807d15f134965ec8bdd10ca2f82691c6b51a3b10243d44a6394c62c8a670c48322161a3487e440999ba0df466e805119c232dc688837f081234746908af510fa2c5a690c487090a348c5c98bb9083221c45b78d2118e1348e2438485084e10844328b4f16ee2ef4690c7e70741347668d8b1299df33bc5704d1b98d210845da4d1589063e2c3468f989a23121c01580172442343e3ef86809a131ae45ec4d078d8e2b62682c4dd10361f7c3974d0397b21b645604ce999d23152680cb130d8a2c2a67fcb1316161b1c55643cb95f22b045ec8b5317a21b1c1e54cfd90d62ed2677cabd10fa2b72674cc5110fa2eb2673cb9917b221f45ee41b7836e44d431b909499af335c6308c5d10fa2ec2671ccdb1e0933863d08cdd89ba1cca66dc483226a12b48934c87990e3bfc78184a91e01336658d8b0f10da2c4a66bccd7177221e45da4cd7910e22046344cd3910e30b2663c017003e47f42998080998b0bfc5844205802e007c7e441fd83fa2a4c1028a82998746f44b193c691b700bc46d4cc18d7e1b0c56e4cbd85021aca65bcad3227d32be3f48200995b2d3c2088b76995730f456886d918811026655840908162c5a655caf5082a2ee20fec1fd03f62e92578caf115da2dbc20a8b4a95e332ac5788427172532ae2068411162d329e55e835d15e92efe26e8bbe994700ac00b92e69937002c1274c819792158c2bd8c47978a4ab45094c2b8fa61fea2c3cbe917f215b624284830b0e15b450b905b17c91c7627d80830b8e1c72609c3370a7d2fde07f83db0aea0d1c3ff480f876e203a5f3c05327a12f5e66593df199d2eee04285c31da52a3654692ce972b)) (q (ReplayFast.packedGroup 6 0x15ec616456d8ac2287c2b68a2e8ad334cc50d8569142d34ce69985690ade2fa2699cc050af62f92698c4db090a134c24185570ab604443054d2f819a2fda109c485090604442af417389b600a40ba821302e534ae1ed87fe9a4f0f6c1e98bb48ad315a42b18a1e80ef120c03b4d25868a113c9814d21a2be44bc255913c9a3b07fc6918bd10da23142688d251224501fe2d7807f289d343e26e84870fbe1ccc33e4409830a2c5c2048b0e830b0614395872918891c065bd841116a5041e083870098db17a460e41f787b207da59dc73d18b1270e39d8b3a9383270c4e089d3117e14345a1892d18d92d2e20e82a788162d2a0aac3c3076a05520fbc2a703ee14320b8c6b501d6218c243848323461b8439c8bcd02e2210a684cab5083a2af2124c24915f1341e61e86c3187134162438d0e99df110ca1a44d78b7e135a674c4df23a9334e1de8cd2832b11340ca49278fbe249a640c5611901161e2b085868adb15e42b64a758e2e263a108c2e9271907a610881e8896712cc53a4ce788423752663c875198d0516368814480d321a40344cd98c7a4f6a22ac36f08a9335e2268d4a8c03142c300408d805e023226bc7c309ad334e1db93bc998f1da4747419183223c5a3dac63f0f69330601892ec839f4c3c0e74cb389be4c7a655c2fb2035328e2438483289516ae24185ab00f6132237bc483098d093637b8ad1156a09345564a5d8462089452e419589ba136c2238194968f12145a34c49890a120c2fc85930aad0fbe37f83ee97272e4c40081831e792e4e7fa81871e552d7e2458c24968f168c4da42ab855620e47aa4b19a84a28c2566c48725e503ae0758db48de7121c3ef86f30cf92ac62038b9294c7298c6698c2894c7222c4448c5c94a7120c37f85a9098d291e5b78419162d28fe2458c4c934f0b8c76e4945890e091c1248b6f02163112495c35f0e524422493c4870cfa1a0c37d930a91ef111c3428cb308f1219e2148b668d5308c42ef460d85e61834873467f89ba134c22493ce8c1b0bbc86244d98e564a0a204c72716110f2e115808086eb121c24183ca83cf4a0435484d8830b30f43968c60829f19fc65540eb830a49844338cdd0f260dd42048cb709ba00ac23e80eb07ba11e49bd844d088e079c172837b147d03ae20483750fea33743c9942509ba00ac02886f5124e053c1a480eb05be0dec593414f89ba136c242844d088e20d415140eb924e337402886f501d60a3c0a7840906ea1fd43c9860d09ba00ac00b801f08f20d241f382df01020dec47b82fb15d1249e028867519ba1bd4075828f029e10241ba87f508fa219c3c9860d196e1374243802b090a079c224834305c602741d08d2511ee0bec58b8b1310ca2c6a47bc483217242ec2568eee918711241a1486799ba0dd4529805086eb10241ba8af501d60a3c4338ca31a51219e1ba80eb0c1a2bd41ae8bb1051e061465b84dd0056005c17d82e921864394910826b05c62ed41f88d208ff3017c2644751890e120c3a891a28eab4fa4832460d8c1a014237bd3f3048e09245af460d88123a840c29107090a0a8c24190fd06ea03ac65b860d0dee2ee43aa86f30dbe43fc5da8ce9095a12a43e7827703f11d565dc8cb7090a120c66b8bb1128a21fc4338bad174a2ef42458cc117411bde26e8733081203ac1478185220e1fe4253848321fa137426d8017003e43fc2568efd01020f9c52388c3284518362048185220e19d465b8487090a18345ee8cdd0de6349457c83a1082a2dea306c409030a441c26e86f50e650dd6075828f030a102465b845b06ea441c30680510ff21bdc3aa8cd711021be45ee47f9a1fe120c87e84ad09523bf41b491008eab1bdc66b86f917a91bde37a86f319cd1836204832b196d150e27590fe86eb118465b4369802e007c77a42cf8ace30120a7c02b002e19dc136414587b60dd2075c145029e03aa10bc4eb1ef103ae16780eb028a06143928cb7090e120c55e8ae119de341c4408883234a2b645668ad50f261bfca1e86f30bfa4b1456087b915a229dc2f285f9042e1f5c32b8ac91402199c24581010ae6269c77d8542859f03ac0a28409196e007c2698369157a2ac41678ae11a0e22044418ad9159a1e4c2fe809b06f72c641bd8927063643421bdcfd306263f621b4c14f02890cae23084632119053e26e87330dee0142075c0eb07ca0514204814f08f104b626e812c829f32dc204844d0892111c00f844b09a6026c0a784dd0e6219dc37d8d2919b1053e26e802b05ca121c2418793091a053c5858b1b15d21d0458c414f9a520aec05440eb828a102465b8ae101d61e4c0a78add10ca2b94226885b105e2ae447b83dd08222ad20a7c145196e102407584dd0de61cd2075cae115b221e4433887f15ba2b9456683e9046203aa0a2ccb7028a053c1b4845b07d20f9419587f915c10da665b8cd706f62b6455e888115c10cae56c83e51761053e0a7805106560874688432b996e06142049107028a0cac67783df08c20cf65a7842715e90cae2308bb8829f05141f283e915ba32dc570886515ca0f740c28409220e00ac00b8051155a099c86192cf05ce50f416790e4828b1374399832b030a102465b87690c1a34740a78145067a09f4164809d18910cf622d84832256441c0f38fe500920b3c872892b1daa462c1b441e7803e134c10c809a829f) (q (ReplayFast.packedGroup 6 0x7dc8d1835716391b3e0758487090a229c1d08c9916de2ac45dc432d81d613742698483065a22549dc86e10eba1ec43678c1918e20aa462a47b189062d8c5ac82a916e51b3e20e8a4c8a1b156c24282a70a5e092400b801f0a1a2d040408bdd136a039c5a9842914a1156e153824301d61374241872f0ab62304a128a31225a451c0888bc50a6e455c31f877e8ab713743978409080d0446075848509a6120c2ab855b0222212c50a42a78492090c07584dd090a120c3f287e10e5e0a9c0ff80771b521c443da80790aae101c2eb857309d244ca2ebc5d71465101e2419147225a12a489d42a78fc21fa43f287cd0b9e03ac4318bd517ba2f344608b5317b21b2c6b889d713a226a43d8424984921f943f086ce8493090c6208487090a09241d08b7b01d62f7429784db0a1a225c44a8b991722101c1534249988250945188b2318ca1ad412486e10a1909261218c4101d62f7441185cf10c61b3c5e688c119461f5c560883d13ca256c124866a964731045f084dd09a62f443ae8bd50e762f7426e89eb0e66458a286c243284a28c4242852f17ee2f645ea85cf01d6218c4118bdd0f9e20f44f289d30a1a2b0435f8b230ffa35c41ed8b53168e284a620c483190d2fde5ea89eb17b92c8e07584db090e12145ee88a517221c061d087008d9f1b3c2418c8711832f345ea872717b91b3e12180eb09ba1cbc2428483225a3c2c8a384b117b22f345ea86cb22ba36a43da855726e6455a121c4dd0906366c69e872f048610248968f0b228e12c4329cbdd05832d4c2138af88487121429587e109ba366c3978d3d0056005c00f84830486020413688c10e22416c861914522ba2d9c6208c090ae22f32121c4850a561f8429680eb002e00a403c8ec1048622bc452837907ca089422684768487366c29684850a561f8400b802900f23b04113865305821c1c121860fa272139c8a642c18a5a12142958017005201e476082270fc203ac243848307d61abc16082bf109e229c3078476899b01f438284cc877b212c2ad83bd14610f3659183cd189a1b3c56a4a7f848e2d8a537c04924d929765fc85d118d129563e78bf694830eb4094498390960a8a4a2cb17128a2b822c3c0170052161c4c145d794561c9c51145d38bae2ff453785d31861175e2eb8cfd14a928d626e837f0e65260e00b8029130603d24e0c0eb10c628f45338a7314de291452089c10e7e1e3a307c3c10896183a4fcc3b714fd01be22d84db0052089410c816f0126352c52e8a3500de27e235cc0eb113e005c01483fd01e2089435c4b239a0e2b4235cc3e90056005c0148de101ea1f8c66e92b318da06547fb406f94e601bc5374587844a03c20a7c48709061ae41f5814e8adb121424182cf0b0e15b4616856320b63052561cac316462b641af8abc98db121c37c867c966f0ef42af47038e0634b2591c35b069e2c8a523cbb506b62b723bfc4db09a6212c302433d867a291c2108c9c8d9b2cfc59b86cd0efd29365dc8b4f08522932520ca6f14821cac53347a586fa1e943d18c3582ae2b34985433d867a2ee2580c487090a1f94298819b2662192415c88a9044a065423b420396362c5c5808a0514f2080c57e4aa9914e22941f28dd28c1f136c24284d30906190c3074a7b89ba121c2698483150a28a43b193c2915b365463446d586ae2ba20a2cbb51742283c07f83db068e05122bcc579115a32da368c9d901fe2c9409441ff890e120c35a86d503fe347469183eb0da22b720d6c1ad186a31b455441ad835a2a4c2f38a8e835b17ac2f68c0482e70f9c53d80e70782111c0ca91a902e6148c0d64da98e221abc3834d9185621c4236bc48709061ad436e86c50dae364456c4d9b890a4de26cacc5d0e562c4a6c8c3eb189935fe26d8d7e9b1f1f9c26e84870e6605a433e82610e1d35fe3f281969af30a3409c4d73912603aa623c48709061ce439d91a317a11ace243848509060edc1da855f109e1aca436cbd917aa2f8443686bf188e2e641bc823107ca2f743e787fd139e22fc4968b27089211da623cbd917aa2f844368cb708b6229a35fc48709061ad435f83eb17a1298e3f38261033527ae3958af88b032e642c08bdc910b03ac43187cf090e12144f589ed1332274c3ff856717821f9429592110b9e1c9441e458188422be2170c4850fca0b822b3c5670b02311a2bac487090615d22bcca63174a2ed44428bb0859f15842b68587255a15e41674bbd9742179c5de4d4b802e00a452a80f10125319624384831a661aaa59dcd4b167631926a5c73f0e8231323bfcd4b222a1dfc8bf4d4ba32a448488f4d4589061e7c2634d3f99c2441a69ec4850fd214aa69ccbfd0e4e2fd2684cd0915c11f763ee8ad5189a1b646284d37888e0ffa5b3cd3504962d9c3938b6e9a6b2b843938ad89a67137400b8025003e134c0148483147627c43ae4d058df23412085c487021534be26e8487081209843f38168997b121c242838d25d532b65078b4f176a2e846978b9c993b2bd420e8aec99332d2c656485d993a32646dc46fb98ba30445158b671a5e2fd235cc6fb18ba1bec62686b918791bee42e86b70d7e3102378c6fb1a1d15ee2bd831706263f522bdc57b1fb51abe2438483197915ee18d90d48aeb0a0437886ae8ae715d45ec8573182915d62ba858917890b261db83c3059115b62c3856d0b02) (ReplayFast.packedGroup 6 0x2f742ea8a5101da03ac89b8619212208940d08b9911562b8c5a5419781d61dfc425936a82e70404073856101d6218c41181730b4219242d18bd9226a284c5ee87cf1a5627444cc84e9107905ce0808bd501ce05cc091d13501d609248a887730ef61db48a691030246453a0b9c10117922f5407380eb090e1214241852517ba09240b988110b1e1aac5e2877f17a2065c5f08897074207de5cc840b16f5065e2f3873b22b105ce0808bdd01d6121c24288af114a07c43804123902228d4457410181ce03ac24181012246048c324814589ce449a091c4830202039c07581972246204426e81230fca148c457872f1b521c44893912d15220de489490fd0c2a1e1461441238906040407380eb032e448c4088ea51462051409185b902e6212c45241738906423c242801f09a6084c2af9129076e0f043118a1f152607f40df8fdf1df2026a091c101090605148478ea51462039c0758197224620442c8817302461dfc357912f2252188c6148c250ef61cf487e836f1665051607380eb032e20440a2822b115d051607380eb032e20442dc814501ce03ac0cb88110b72120c0808ea506d20d1c1588242832f120c08080e7090e005c00f912b03ee065c89180e9211e0524051808121fa0fac3c58cdd189a484435d8c3c83ef120c080912b01ce121c2d081ff19ba48420cbc483020244ac36b8ea501ce03ac89181070fc2163c5188cdd0efe44b4894877d0c4630a2083cc5d0a0230b2080c0e701d6136c2438029090604042d385a30b2207dc0748149028601e4a1288af114a20fc17087b90efe092441781970d56041c088828b02ea44e484c902322aa41a428085f285c3039c08081f7284a169c26e8a310fca1cbc0ff82e083ef04040fb942502e7039c2d387110fca168c24180eb09ba121c01580171462048c57f83c3115e006c1338168820f08ac083809f02e507de080848500f207dca29810100f207dc241859106ae0cb4204412381d6134c4248122865b121c3f286830dca28c415b8111054e518a091c9d5150a15e2080c0e701d600ac00b84830202048c07488110b720cb43f287e9115e22946d487070e221a8c359837904de0b0a1abcf0b095a44ea196c1010246039c075848301d220442dc814583ee28c407380eb090603a44088487090a22bc452832d0742212c6d4916b028a1c3a0fbc483282a3aa20a2c37907ca1214241855f07860b0c1308af08247040407380eb090e121400f814503ee49744f18123068e1a0ca129452868f039c07588111b520cb60758485090609245488b371461048e07381450a46149c09142e1881245720fbc4ab19ba4fe48ae414589ba121c75481f7028a0ac439992108563039c293801f090e12149d194530d050a9e07584dd09a621243ae86e51a650926075884914da34ca0fbc101002e007c04084dd03ee3e34121872f2801090e0758d7f0de240fa0fbcea901d6051437887e503ed051626e872f0289040607380eb09ba121432481010a621f943978123028b102489d4123890a14c43f284dd0e5e072a080c0e701d6193ca1286490c86162c2d0856110c6137426985271462090c89a913705621ce442487631a661ad40808145024628bc5158a01143628dc1ec88030bda275c12489fc82473c0484880eb10c601840918ad915ba2b2457288030bda275c53b8249938a02543c8834d0159051626e84d301d62124699875d0dca29d49ff410181d6039c32794250a4e28c44248d330d6a1374269875d0ec61ce441180c70b1616842b0801f00be3d644a584bd04921b940808973054e051447c8d910cfe0cb2158c0eb01ce190c1219137018e162c2d0856110c6007c170805f1eb21abc1588c1514361b5c1ed880312e212f2158c0eb10c6122c29d8c51144e1b5c15842e181ce03ac1218649226a5094242848301d213b4a29913a8487039c0758649095a090c76f42b187b60d1c401424381ce03ac32794250a4e28c4063858b0b421584243801f09a6120c7ac824307d61abc4a586e513aa212415380dd0cfe229a153c01f0052045404a8204828b007c0738f59057e03ac32794250a4e28c441180c70b1616842b08863145e28ac5118a371c02273c45f8843086210e415889f90289040607d80ff02021f144fe424981d6218c60a8a1b183a0f6c40189cf13b222fc5928a411085090e25584ad01d6218c26e84d30222090c60a8a1b181a0f6c40189cf13b222fc592812901f603f45479441104603ac4318455165e04fc39e8c1d22be21341584243895612b407588630916314451383db0da2200a088ca3f1821039e28680e701df120c9258ea881cf156c24282a70a5e031c1248243002e007c518811101ce0b840778a6718c230441ab8081136a219a1abcc6100be03ac43186f100f2317452a8a2a81cf03ac12182a70ab61214297824909b6005c00f85df01ce069c04086f103ef22bc0ca8379160503be153855b090a14bc12484dd090e005c01482e103ee01e4077826102d10cb62b98d27025107de2ad82e104860a9c518811101d61434242852f0492017c26e8017003e134c0408141136a04c419686cf032a226c1e28273147607dc6348b6f18322b8436b87d50ae244cc8a4877b03f107de0fb8357085229aa1abc0eb10c61b5c6b889cf085222fc5428a45125a29ca0fbc48709062dac55a87b10dae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac26e84db002e007c0148483100e204440a85ad0b2a225451880e918ca34cc41a8081027e04ac13e8455089e1e6a03bc077257d037624384830d6a1b5c36086db18a20fac56e40778202039c242848300ee037482d80ef17f2162450b40ef8afa15fc51740dd81ba15f42b28c1481bb2fe42b88be480ef01bc08080e701d6137424188a1112a0374077807717fa2e746008be5087220940838ca318ca1b8456286b50e5e2fb41b08d39225a12a40758863090e120c677941f28722caa083cc0109ba134c241875d05522fc203bc565183213740918077020e1b843978c090e4e101a083cc1d09ba134c3ae8c0d0e76041a077cbf50aca304206ec0eb00de225408080e709ba005c242801f09a6120c82d8c410246020403b8ca30de204b415f875d080e518c2eb857f17e901be0378101024601dc07780e701d612140b880dd0ada44cc2808c3124062c14395840681bb01bc080812300ee03ac40280dc8247120c3ad8d1081bb039c080806f02e2136c2ed80ef188203ac26e8017090a007c2418a3101ba212c4248557020e048c203872f168202048fd86e102e606542bb856b17c90656602856517d105ce2419133224a14045af8c0482e3136c2ed8bf5185231842bb81f68247120ca31876d0146027c8999123226a44dc8488fe10a6e29ba06ec4d3020201bc07780eb09ba22ac1f4881f02e2101c06e810702e61d7206ec0eb115601bc1f4881f01ba0404203812302e71b842044123950a04aa083c483225e4524254913c81bb01bc69884d30202310407384dd002e007c24180810ad2328c0969133224a1d7420381110eda4522037c0eb284a041c4038a3100de21340ca88aa80df0374243848301ce134ca1280eb020e201c51882490d56040409f80e909ba00ac00b8485003e01bc09583a110960b9409185b30102084c3788cdd013605cc1bd86cc82e7120c15a84090c1a44b489d8e9f22b9048e015801f00f235e2037c0dd090e120c073942501d6041c4038a3104921aac40a810109b6262c0b988ab02460dcc2c3806f08ed05cea1280eb020e201c51882490906040406e80e909ba121c0158017090a007c1d08173027202041b789a682e750940758107100e28c424380dd09060924355810101d2005c00f827d0102048e66e867d0245041e241810101ba03a407580e7284a121c0158485003e16c42dd88af114a466c084814d00f2214442783c50d562a1414640dd81d6039c2699425090a007c24188110b6216ec45788a5233604241f3822b10a2180c1e280dd0b06121c24191a504fa1c3a06ec0e70202509407584db1316204408388a5090a120c2d8919b109628c43e688510b76042445783e7078a09cc06e82a30d6a15842438079077205ca083c107185a297489a417380f208ac1f3805f09ba00ac23b834d03f22ab416f81e682572cec0958b3e827f120c690412b9676270c5a44123890603ac40880e90b3a01e41e69139225645748af876d02210406073812b17b20404167812317922f0426d81fc8203039c5e0812b17b21f4c5ea8173020203ac43184dd090e121426984830486159c75691250ff628c44e78823117e2f741588b7b07422f8409f8b27188e45248fc8c37088a3f8c04a8a8685632f7407584dd09b60fc441a889b08162e62121cbdd17aa04ac0b980eb0c92183c12184d915f1090ea128171890a514a095c0eb02e220440918d0f0255048e5e4810117aa509451880e7178203ac26d8bdd13161744091417181ce2f0426d8171179232040fecbdd0bb607de2e8914082e32f540758863114222545cc8be117ba10e40958b4115820d840b88bd10e761b0c8fc89ef13d62e9a0b8c6e118c904ae0758bdd112a2f8441288a1173210e45ea84dd09a61cbc5e68727025645740fb8ca315820d840b88b270ec61cfc8b141f797c22f5426e84d317a21d740cbc73b22c504ae5ea86b5025504065ea80e7178203ac26e8101100a201c3ef8bdd0e5e2f340cb87271902457444a812b8d6e31945e8410181ce2f045ec81010ac2159a080cbd502e62f643e680eb10c604ac3fd83cf02022d4c3f3819682572f540b98bd90f721f3407588630ffe04048a2812b203e065c65e867916a60e5c85e419797ba2f5426e872f179a1c9c8a3412b81d6218c5ec87cd0ffe04045ea8173228a274409580e71782005c24280290906031c28c8505178a2f742ab905b0a3603d45e487e70bf221b4388410193a204ac4eb89a917aa05cc3e680e71782005c0148101018e14643d98505178a2f7428d8bc90b2e03d43f38bcd0e4e199a080cbd5020205ce5ec86bf1a0504064eb89a917ba0b045ee87cd17aa13743f3872f179a1c9c336915d048a49a438840e781d6218c26e80e70ac204045ea81730f9a201c3f287e90a4e2f745ec872f179a2d4c1e787ff0e4e1b2c4eb902513520e5c33641738202039ca1280eb146205cc0cb864303ee07f4273913683ef03ac243848511360e840fb8bdc83fb040407381970b46284c2d08bd907b6162c5e280eb0c9e2f54a128a31104615844318017003e2f8443685ed01022b0454392d1139e22fc09f8b27188e025442180ad08720dcc5cc419782022f245ea80e7284a28c40b980eb17ba09242ea8a51032e07f43168615212e45641128773181645520fec0e7020250945188197090a05cc2e785311792) (ReplayFast.packedGroup 6 0x2b466e87030f4a1e545708ce101de1a043f38427156903be985842108562af451e8b0707ba0a1a056c6b500de34b461a406f80de03ac07780ad113e1602056c0ef01f60a3c05686b500de121c241848d1a3a041c32940ef80de121c24180fb091a0a3c05686b501d603bc44c889302223472077c06f01f60df424180ef015a12ac35a8487091a03ac26e802b002e134c080889d07da048c094906b0f4e1d9c1b8826f09b6120c1fe8d9d17222c5c41d912682530144091c0eb00de040444f80fb0223041c19e410181f601bc14780ad0d6a121c241848d1a3a0404083ca6301d5040608080ad090603ec35a80ef095603a403c8123002e00a407a85250289040607d806f051e02b435a84870906123468e80ef095603a4091837d284a03ac26d8b011316051207dc0fb020e040405681110dba2154628411195ba1b1456a4107890603ac03780ad020207fc35a926f0f2a30d2080c0ad0d6a01bc075886309062b045ec885507b21b4c5e88bcd0ea20dd49378b2717c21ce43ca8443159a2f745a9882523f227b444289d30ac23cca07dc06f01d6227c2c080eb00de22746b980ef015a1ad4a1284dd09b6005c00f84d3090603a409184ab0102201c7ac81490b4e33e4518898b0c0a20d489391290ba606b40b381aa81df03bc87f8483224602b435a806f01d6121c07d906b0f2a44f4355868d17a22c2c0808ad50dba0d6c628889f175904062419123015a03ac03780fb20d61e5489e868d0d6a121c3558b0b09ba1cd407790ff02020bec85d410198aa09842138b6281f703bc87f8483015a1ad403784870e4a03ec61a86f3091a0c0c68040fb815a03bc87f80fb0d6a01bc24180eb090e00ac00b826b051e123468e889f0b02040435d8b0b0e5a3152080c303161103ee39286b502ae42ec3328cc481df120c89180ad0d6a01bc07584870056005c3ce87a30f4a0df489e86ab20d609ac34690bb0cca30e2056c0ad00de03ac89c879f1b69039e10f85de81bb0f6c40140ad80de36cc075879f24bd01de273914a80df040403b80eb00de190c327864901de0374083853509a6084c00f80fb013615840738597015a04a44eb896f022204ac096914d040a3c12096c10100ee1584075806f0c86193c32480ef01ba041c29a80e70b2e02b409489d712de134c109801f01f6026c27381108257120c66d84ad2252423c9c88fde822344d48489137097a4e447f040fb80ee040407780dd00de041c242848301d6190c2af83c3076e1924088836f01f6017c66d80e905862efc9ff8483095a35ba094c0eb10c630ac40183db142d03ee080807701d601bc32780ef01ba041c2cb84850906190c2af811106de03ec51589f9141e0dbc0578a05003e0d7c69489e3220d03ee073810100ee1584075806f0c9e509407780dd020e165c24284830c86157c07d80ad02220dbc095821310c60f6c40189d9164a04a40968a8b03f627e45ce412d818e040407780dd015a01dc2b080eb01ce01bc3279425020e165c24284830c86157c07d811106de04ac10984dd019a04b44fc8171150629f41d28731152e24ac53c417180de03ac03b864f090a120c321810101de0374083855f02220dbc056856110c60f6c401821301ce50942cb80fb025604b44fc89d7135213740fd8b4f074a1cc45d48af50e52442417d866a825b2a7c0fd89f9176104ae07588630906423c8488171095a2fd451583a71e2504460568485090603ac03780770c86040407780dd020e157c1e182130b2e193c2b080e7090e005c00f808101d21c3c57f91a5025a03ac0888373114d044639c812b02222a7c53b835d14f1044606e80eb10c6044450b8a37185611144e788bf23f228ca088c12b03f627e46538bb0815b121424180eb00de01dc321810101de0374083855f0786084c2cb94250c9e005c00f8aa3145e02b40ca808115ba0444074806115fe3bac1998172832b28bc62e836f02e205ce0fd89f9176905c626e84852122426484687850ef6426c84e872f054e0a8a056c07700de040407780dd020e165c51780eb0c86084c55184850906157c1e0801f09a6026c08880ad03f62ed444d8379155102b6080807701d601bc32780ef0c86037408382131546165c51784d3003e026c08880ad1686317484c82bf211a0d4c58940ad890602b41bc8bb503f604b684787532121044603b806f020203bc06e81070b2e28bc075864304262a8c3278017003e020456e80611dd63c1c0df8ecc81bb1b5c06e8c5c820f040403b806f01d619240888ce324c2041c44d80ef0c9e121c241812d234a1c1c6c7833c825b03ac44d812d027f0d34057412d89ba1ccc0958381025a13b41ab412d89ba1ccc241912d1a5e0cf2095c4831dfa43fc25690fc8223041c077926100ee039c2db807901d64ed40a1806f1136400c19e410780ee03bc075806f0c9e229c083811106f202ba088c48300ee040408380e901de039c2db80eb114e01bc32784dd090e00ac387871102222bfc8d183c3077e006c5148af1146a4c2c16f8d9307fd044626e84d3150a1d8a083c0ef01d6229c03b80e70b6e50940808017003e01e408386b50e1e0444351867f25c9044603b814300f203bc07588a700de192432784870906468c53d834d036601d44e041078906319469987dd027e44e4895812b02220dcc3bd910681df01dca12806f0202)) (q (ReplayFast.packedGroup 6 0x30a46188727184103fe1c680510fc628c4411845b00de03ac26d8487090a120c95a85a50b5216642ed88ab0efe09241d086ab02021fc407f912b1d6a457c8a691550a7214ec0838c2517061a543498270820f185489c40ff80de01442d285a90b3204043f8848709061aac26d85db01fe45448978ebb22b214e429d81070c2a44f2083cc2517061a44345827081ff01bc02885a50b52166408087f1090e120c35584db0bb616bc083868d0d121a3c7519129224e042c5c18a1f17d210cc07f935a8217120c30a9122820f136c2ed8c55189a30945f8876b0ba233748a74101890e120c35584db0bb630645f28c05181a1744893914d0d1a454207dc6f90dfe03be408872f0812451a056c45b067901a600f805100de01a43dc8c6d015a451490083cc815b007c03480ad00de01443dc8c6d002e00a424185a50b5e03d41b680ef00fa3c2c7848f0d1dfe3b642eb8d390d1a03345b140ef8056005c13683cd22ba2d9c86140ad81d61374269944080d3014403780eb004a201c6368a311d223adc03e83cc804b014403784d1228a3ab403e83cd0fbe28c200fc05100de03ac2438017004a007c014848318ca27c435583bb109228c440384c680a301bc075886309ba120c0568069284a014407785ab01f61cbc4538a5f0dc6312442484cb098e28c465e805f0ac2167c3e68cad169a04040838a2f16d62e3c5fc410780a2137405680fb0e5e03ac03488a7090601bc52f8849197a03bc2d588630dc6131c2cf84cb00be3124a128a310f9a32b45a686fb0ac215d43ff81070db23422083c9d7138a273c08087f100a2137405680fb0e5e03ac03488a7090601bc52f8849197a03bc2d588630dc6131c2cf84cb00be3124a128a310f9a32b45a686fb0c9e213c39c923f04e61c948aa912b1d6a42643c7853b08ba2f8a080c06f01de01a407580fb114e3124241805109ba02b439786e3098e167ca128a5f109228c43e685ab0996017c4318cbd0df6158491f82730aea2b2460a8123206103ee02880ad01d6121c24187950f3e1aaa077c05100d202b407588af11521e7c1ba405180a201a45d68c5508422c2a034c0ad01d6137403488990e6501a6056806f01d6120c03485ab00f622943cf84ca80d302b407584dd09c602b40758487090601a4355879518c901a6034805118aa2d8c2138b0a80d301bc24184c70ac202b451a805101d6218c24383dd19ba1e5445186ab18a2315462c8a27184a1f3c69589cf117e01a454d844b043211da056c0ad01de1d4400b8029003e01bc3748025090627c4028870320d603ac24386ab0f3a040407d873906ea218c088847f155a2ba458d8b0908864b5408d8b1681f741ac037870309ba00ac00b82ff05da044416f8223215903be0568051161601bc381906b09ba00ac00b811101dd02b6028806f015a03ec37e8575189a2c2c61c872920d503ee056805100de041c37180fb189a2b54585810b0e563152085c06f0dc63134585835d094e03ac26e802b090644b4884810b0eca458ca188fe7009248c44b588e5011e4144187926a8217042c53f90c4820f02b4075802b002e1c241358409218a093409483dd020e22940a79109025a11246e9412d89ba00ac16f812d21cd053e26e802b09a60dcc16f876321ce458c1778b0f16361cfc574410787ba43144a280eb09ba136c243802b0906469444d82df21ce323417785db15fa041c582412d85ce2c3c36a8aac82531024056870901d6121c24188a7234a2b0c1c09108815b04a461a8409015904a6696806e820f17448a740ad829e4572028cdb5025a02b403780eb10c61374243848302522c4c58b80510e66041c3e786f50fce2ab4265868104ee0f64969805f048a4d4a0a2c4eb1f1d04b60968db500de03ac26e80170052120c02887330dea1c0c265930b00f6066c3f280f4825b02b403780eb090636d4094812b0e061e7c265902300f62bb4028930b140a066c0668b94825733746da4129815a1a1c0378cdd0e0633fa091cac906c22e82080c4e921fd02b603784dd0056005c056805120d6061438180ef84d60bcc16f837724ad02b603780eb09ba136c24380ef051e02b408087331b321e9437a8d451a7e291c4518c2d02461a043f287e7131629745b58247217d048e26e873301d601bc37a8d990f4a34fc09183011a29048e33d84dd0e6601bc37a9425151a28c2080c0ad01de09dc36383d900de03ac43184dd09061ccc3d286f51a8a132c883856100be200c4eb8435054a0bf47ca40ad820203bc14780fb186a044403780eb015a31741ae8d1b115a44243b2837322c61cf45a140ad81de0a3c61a81010cf2091408880ad04ee03ac43183d90246247c4948b7913b61ff43d687cf0d2e1374243802b090a318439d8c7107420b8c0f34123a53a0a82080c111015a03bc13b80eb10c61374243802b1b261a0c08587cd02024b4c4eb8435067a2bc422383ff05be0dcc09182fb06064312091d40506124422080c8ad20e62daa07dc487002e1efc9e5868281df01bc26e8487002e03ec077811102021efc75b81690dfa4f2a088c06f0e061bd461a410180de040437e8d2c820303bc56c8ae10e5630d403780eb090e12142138415156a2ae43f3810b07421d940cb8ae481df03ec34384dd0e6601bc07587030f4a1bd4570910701de0bec86140fb8d0e01bc07584870d6a) (ReplayFast.packedGroup 6 0x2947bc91ed00963e647c78f9500de188c7c9406f8ef65044281897712f201b448b88c9004a032c29285231e563b1c26280cd0cc601ba066cf2b06ae3e6c195847d05c1032e7c98ec7098a393c726879f1f3621042328e5119ae38a2025c0a51ef23e3c7ca877b0a2202941c391ed28223e4c311850312fa25e44bf89651192244c0128ec7009a131402583f30cea262c7cd884108ca22442f08177267e083c0de83f7018e0334100824a809714443bd91ed1f26188c28189791192009476384c512fe244c4be896512823a4c74b838728220d5c1a38f9b1a520cac23e8f2b1082223c08c9249112238b4065804b0fae0c5414a832086af1e7c6b043478ef647b41a38fab0c464d1c54e8f42868f4d441479248867b3d8c19e8f1f1f2e08141a383539f3202947bc434789523e643bd934b12ee477c94d8f6c867b3e3c78f9411010613ec7cb8f95066716f40cb82cf9ac60b04167432d8e261cba181c7930c920c0a184cd6107e6262a181cd6114da19bc1f98849035e262a143c4ad1dc2233c14342718ef609c217fc649058220443cf84ff115e3584452844d270207f2179c45f26750bb631188fa85cb16f427d819685c308041cb8e0285bf19243d1931d0e660b468e285da80cf019c3bd9066859f135c74442c18c7a48ec3cf8811114a14744c18d60856347948e081b5061e05d401389e6855306d4984406f80720bec03742a789524d2a152c04920190a863f787f1091d01be0c7806e850f12b4143428d80264332143c6330f6e140c66188c4850313e47c942738d3a1982138d1db062e09be4718941154109364a09248849711f470142498b7a02b20b9c04902e5005e00b871c848f005c4d14113802e044a121c01723c5088e00b849c8427005c7744205802e2dd2101c017283907fe00b847083fb005c35341fb802e3f3a0fcc0172641077e00b81de83ef005c62941e9802e48da0f3c0172499078e00b8a2c8397005c4c441b3802e47c20d6c017171106ae00b89488337005c3a64197802e1392016c01700590656024928c830b13144e3417386362cc20b8c017009a08ec90f933908e105a61778b6482cf19d410040ef802e1e4c0774165862204b20aec4a90c3636bc62b412d87ea070c76188dd11fa477c0968164829f1c4c3ca940882630c4417483f5279a2fca096c00b05a104ae59e82e28253057416b41239066100a08dc21107ea2402088c2ef2069042e2f49224820f0bbca0b410183c614fa07fc5bd238d03ee230836a81df1c4c270872e81d716ec03b85b8803704c400d40e786260a5c173849a81b71c6417240d585021b9462540ad802e19a203fc787272501ee0e185f71326266c47e88e502ca001c60d40778fca2a62037c39726824faa034c0db00060352028d1ad20f900ae5ae8b690b9a34da014c3df04c24b5a012c4ad23a5007e25c924e802f120c00b802b01d601bc028812b0dfe1c0c5298893098e169400f8d050f4a00a4133401f803e009462287db17f9009600f87d90fae2fb200fc05100de03ac26e848509a6120c00f8561004a227444a84c70df21bb4397875d00ee17942ab8069225a458c29b8c11181a1cec60e407781d60144012889d09ba01bc241801f0ac2131c37c872f00d2455c89d863f039501a60758051004a22740378483003e158426386f90811009600f856100fe014403780eb09ba02b437c86ff100a1cbc07780fb00d201dc073915700f604042b084850ade158c2eb89b51a720092073c4dd00a201bc05686ff003e1be439784db090603fc29b912d020215bc309861f0bae449c073908e81ff03ac02880ad100a007c03786f90ac203bc07d80691462208c37686ff0d6a218c6088c19180a302460686130e4e195c41e866712b62792034c56100fe005c241838d1d4a4be47598e9b0a6e01a207dc56101de03ac3bf8b1881df03ac24284830aae0ef469840ad803e158437b806e80ff01440378483099901de028806f01d61374015801709061be4402872f04da28c43bf8077218a42e4860853700f7304460c8727181101de028806f0df20932034cb591812092c56440259842158c5f6401f80a201bc07584dd01f601dc028806f01d613740158017090601ec03f801f07d2225c6328d33004a16942cc86b90e66249c034840904de44b48ae916305224312012c051103e1ee4012401f80ee01fc0378bb1015a13448a2801f00fa1af45d640ad80ee2ee403f805100de03ac26d8487090a120c2d285a9100e16642ed8b9d174a22ac5d085050ba20e843f88515224e3ac4757914d16ee260451888271392092434586ab175901fe028806f01d6136c269848314a6227c44984c7174a2ee42d285990bb62e745de86050ba2452a03dc05100de16bc03d84d080ef014403784dd00ee0f441e983c901de02b43818ca300fe1bc439984091456288c51386b722b902b602880ad00dd03be028806f01d6137437c87050dfe20443978ad11a6a451a056ca01156a16bc95a407780a201bc07580ad01de1bfc529889301fe41ac3d1802989b6134c028806f256a166430285a50bb616bc26e838d0fc628c441a802b002e00a41fe80f1020e0b7c0f481ad00ee44da083c4db09a618140758863073e06b410190e305d2441207fc05100de1c0c39286f300a200ac20940ef815a014403780eb09ba03fc37c80ee8203))) (q (q (ReplayFast.packedGroup 6 0x18843ca8f9a832b00940378291280501be273806e829f3e4c0a78f9a80df13ac7638db309d60cec0de8f91032a0b9c01282ff0f0e022c275802509563e6c0a7806f014647b217fc19505ce1e5c24480250d6a158402484eb095605742638f9317a6080a173c4eb004a0b9c3b98f9885cf0654024815d09d600942558f990d1a4a140b9895105fe09220cac4eb004a0f7402484eb004a05741738f7900ce0a640ca42e789d600947bc94431f3106f66d981bd05ce00943b984eb25763e62173c0250f16085a0dec33b1b6613ac1f282e70f2e0f3c8f68f9100920094255836d09d63e3c7c9863d0406053c0de8c26879f028c173c025009213ac2558f790532065417391ed06da019c7c842e789d63de47c880250532065427583cf00cf3e4c0338f6c832b0b9c0ca43cf804a0a642758f8f02920f3c7b6895f03290f3e32580250532012427584ab07da3e6c310850312fa25d44a091bd079e116c694836a87db192c3ca832d04824e7c2ef86631e5605dc0d18cab1e7a278448a43e5804a0cec6d984eb09563e643469285254e05cc4b4896b12a23de44de88e512f21d0c8f285030bd6028c8f6807f1f2209267b68f9304923e6a1e4c3f515dd0cee275833b1b6613ac01283e507920f763c58f78879313ac01284ab079247b478f8f790532020c3898f9103660f747c943eb9eda257c8f443e589d600941f287730f163e221f2cdb309d600941e491ed1f323c7c7bc868d0a1e0f941f3cf911eda08147c943e5804a0a6425583dd8c460cf428143c989d60ef604e8f1e81ff258407f81b50a6a1ac48f2433b813e3c7a100c4ab0c3636bc74e410d83460432056c04d06750096930802527f9012e05a818301b100961ee83bd091213ac0258025079202b46d98387095a017c244864104020f947c784c91f323e6c1018631178d0f960a78f98840350941608f991f362734101880b057a0082056c3c907ba0ef4012848909d6012c1008db3070e1e8402184ad00be12242de8641015a3e3a17fc97922ed02b626481111eda02b417f8f9a840313ac1c3848909d6012c1ee864507920ef402184ad004a50946d987a11ac60b048df82011f363cac08883970eee3db47088e0d208e308c37c82251c2e222470443dd86ea13ac7c983c9077a1224275804b07ba12b47c7894d0c362ecc2488f2b26263cf21eec3d11e7a4e7c7958b930c5d0f4632592fa879f479460d81b5271e3cf2085d1bd12c6042c8f243cd8b82065a1e4c4eb1e3e1224275804b014200921dec4eb1d8e009424484eb0146012a17fc6310eee395a109c397033201a2033c0870405009610b84eb042612240258f63070e3e647ca877b00ce3e3c2748f9705fe00941ddc09d1d8d00962548043004a057429a89531f250bfe254877b09123c7c9be91db062e401c47186110c62250493d8f9b1a520d9c41f879f08b622aa033cf9909d23e5c0338ec7013a3e643bd8e9509123c7c8ed831711ba238c8ef894125363db404382ff0dde3e6a033c77b095a010c03380250ebe039c29a8f1f1eda254c38c8f930c420ee62718f9a87434dbc4a94025804a2eac912421389d63e5410983871e3e3a5407780b2842713ac7ca84eb07420dd4244804b1f1e3de42748f97074e3e4c1018213010e3cf40988f6c874f12a4024815d17661e3479e8f9b074b170c0d18ebe874313ac1ba839f0912012c74a8f79029213a47cb871306061e4c7cd878d08c20e843108f93040627347798a25175d0e863258e390c963a541128c230e5d0e7e04580a886fb1c4c23a40db846a036a1bac4eb070d0dc634e8ee686df1ddc885436d9e32188c7d843698c42140a086d42f0c8207448f0810d1f9618220bcc62302f225ec281435f8c460d7c0bc43618f1a45da1afc97b249d0d760dc83f502fa05821a3c2ef23550cf6126897c82af055c6be43338b8e065a195c77b1ef10c8627d8544862b0d3c6f742e189f60cca143c0bb1f964eda138c97d049725049b040d7800a035a066c79f1d9501be7c990811e3d012e02584e91f2a20dc7cb404b89d20e1c8f6804b00de3e5c7cc8f631f2a033431980490952401c8408f791f263b1c3d085bd057e092c8e18f9b015a04447b6424b92ea25fc8de891323ce47948e08f3d036a0c3c5058f2b0702116c99d40cd80660a1a037cf97070e3e6402591ed28223d8c7ca82711ef23e3c03780cc837b18dc7cd40cd8f42012404584ff02223db4065d04707e606aa037c7a1059e1cca025c38723da3d8c19e804b1f3201bc7bc80a51e3d01be254877b269625fc489897511da258c4be89410c663e4c29b934f091e3cf42e182f315423cac3a081a52632292a025d1ed070e0cf47b18f971e3e0e1c7cc91ed282202947bc804b095a3e3c7ca80cd1f263b1c311804d00de1c6406585250a46138c7cd84651e5611f4100818f072e33cc2ec8e0681973e4c3bd9411019606147c98f9b10821194795847d072e38dc70293c510b1033628884ad1f263b1c02680cd1f3606163cf8308819b11944208623095a3b1c74b877b1a52032c795818f072e046449c890b12ae27cc066411991da253c2f7848b0e850336216842f02324924448933f041e1f6418a829512a9032e3118f0f26a23cf41479347127e4922037c77b1eda257c94d83130a1e47ac343893902320d947cd828f0f3e0612025c3871f32) (ReplayFast.packedGroup 6 0x9c4057801f04a23c02140c08923de03ea128c2c9048a13bc140801f0e260a5c128835f058e1224267913901d244cc54a8abf118a06cc4b19055226d0d7e2778281284a03bc0544251859213bc140801f04a24e7c16482fd09de0a0400f9139203a2a5405488c70486234c2e1835e84a30a5c17e87130f264e7c80e8397033250a446c891d04a2198c39742c9803e3c04057836909de0a0400f871322660b2489c8a95118a258c82a9137116606ca1b4c4ef0502007c9cf82c909de0a0400f91392176407454a88c711a602a44c8824321c2170c175835f900250a2164c2c917bd0d4e0cc8ba321c10bb62778280859319dc85d42a5854a438215bc6171f4d0a9e9158c1a8503007c89a4271803e43fa125c2fd05d642ba124c01f2271080687082a5217507be3b7835b1c8e50dc72441c1810a02ec0164173970e1cba07dc78901f5057678093b1222a0a748594119a1c20ba487f4073a76201ca085c10b1ef1005e121801716a1043e00f8fe08217257c7b140ff877e312c0c4406f803e3e32001c00302c500969d388d0803f13ac274801f021e009497e8f96804b3e5c085926101fe01bc0248387004a1a343b98b5702e60db44a8824912f201fa087c06f0116150401240ff821e3e62037cf1f09d20574087802503e6007c7cb8f991f2602947bc877b01fe04640378f8f1d8e0a9c974897d04963db208cc01f0cee043c7cc8f790ef60094311838728220d5c7cd8281108225f428184ad1d8e04649748939021b4d847b640ff821e3e6401281f3014a3de43bd862301060e1ca08801f02163e5428180ff12fa3b1c4de803d009a07047b6810d04764c0c38c8f2b005a1cd41af8f3d07f6030a0aec4e91e3e05741c385e5021e173c01281f31f2e3e644d98f8f06a60f9c254877b04e2140a0bcc5291ff90576087838728223c7c2de80831f2e13ec6b181971d12135c28e923a821f043c059414f9b323e6a087d2bb004a07cc0878131811602aa087c10f003e313c7ca410fa576007c1c3814f004a07cc098810f1e3e3e4c7bc8f3d13220bb47b6410f8e2602142e181a5141602ec0cb8243207607bc087930d03f64c120a7c3dd004a0e1c25581311f263c7c12185c31e5605e479e413183e616f412180aa821b05c47b6406b90a62ada012c4e91f2e01ac95d802480d73de42748f97021a12a40358387004a47b41d381310402053a086d411021a01ac0459222821b01ac1c3802523da007c7c78ec7189e042c7ca878b021a46f44ba850302ba3e6c3108f93040627344058103004105766cc8024821b043400f406b89d20e1c0128f97056e010c7bc82c900d63c7c04182031f2605743c5926080d73e5c1c3802505923c7c03583618106080c7c942c98e26007c33b8bda80d70adc1c38f97282200948f68f8f1e3e192c12185c10b7e3e5402f848909961794256801f0f160a7c93283331f3618841738e571af625e416488c90abe01ac08b88ee86671e5419642b79d8e0ef48f6420192ea0d82098c02523da007c8de8963238247945f99229061e06d429a921f15ee3dca086cbf306664702012c0b31f3200948f6801f021a19dc1c3836900be12b40218131056e1e845e19047135a3c7c00f8677282212247b68f9b06361ddc0b9927b0d0e21043858f93059e1322098d1ed004a04341c38369095a007c33b8f1f040204c21b4c01f25fa007c33b8f1f00923b1c01e82bb25d204c425384a91ef23db47c7877b23b205244718fc5051a26f49c3932f07fa4eba098c0491ef23db41bd877b23b2401c46f861124f6254441f92290a6a179c7c9860903a204c479e410d804a47b40869261008612b400f868d0ee63c7c598817306670c3c195d21f1ed9043608680a31d8d04367ca8f7909564a9c78f410b89563e52012cf99070e12248f6810b01420094256805f066601bc2648f8f06d20cac2e784890a063e4c1f38631040a09ec0868f9b15c63cf43cf938886d312b44ba896307423e4a037c4ad06d20cac037436992ea258c82a8f8e86670e1c8f6810b01420094041941105c23e4ca08801f0cee0d5c2568f791f361dec3109061050225f217fc013202d0a064de8f791f36080443b8f6c84031c6439a41bd8e2e0cca085c02523da042c9304195834e3afa085c38701fe3e643b98f9324ee20fc13d40ff9f32010c2569411003e1a343b982011f1e49dc5988841061e3e6c90f89671eda12cc7bc406f8a06186c7c74025877647b200fc4eb1ec613ac01284ab00de13a41488ee5118a23248de896312f2489429a82ff23ca06d408584e7003e3f047dc8fb301fe2bdc0de401f8216007c012806f1dca23148de82ff23820c3c255896309261a1c27581950e261e5c1408760821700940378ee5118a46f417f91c1061e47940da88c70956258c2498687119225e448b84e900660a7414884eb09ce3fb432d82e7021647b428187690d6e3e647cb87130ec213547cd83691d7e068c79e43699e8a2da4798839704aa08d411b8c2f1ee10cee3c3917685ff007c0ca802500de3b9425588c512c6124c34384e909d63e5ca098f1e85cf1e1c1b4401f89d213ac00f8f96837b47b403f8fc2803f139c037805f004a1ad4163819509560a742758489003e132c7c88f93157e080a00fc06f00be009435a82c7032a3b944648979053a13ac255848909963de43c5801f1b02)) (q (ReplayFast.packedGroup 6 0x38ea099c2b702663ed215bc19f030e41ea158c2b11f42067479742b1833e066481540bfa0de02fc7d042af816e3e9a151cfa1056e3e8a139c37516a905be4d8816e83c7078c7c6418b99e2337c3e88ccc8267062c7a7404f807e01741e2805b24fa127c08a804f02661342101c2031b5a339c705840d1c3d09c668b8cd10842342a126d359055e390466388791c910906120824d1c2a106471e424d884e108470342419b62376c20e8dbc8407116c7468dac82cb0ba40b241e780b250842c984a4831306246ba40ef80b24d7ca10406780ce42ec033806f224620dc03380ef1f1906b68328fe121fe44dc0c39191284d03ee3f688d481df019c183803701de2eec0d68f012272419414e92bb21fe509c46c894101f60d7a0c4cd8b10d636320a7c30f17fd03be5aa806780ce4ff203dc1bf032606ca039c4610c421c7c1b5406780ce06b44c34067856213ac1ba9411035a1c4c27a8bbb00ce1e4c07786a113d2062441f81e7010e006401184a50a6a02a41018f931e3e3cf47b683f500f5019e275824100ce4aec6944067835a13ac03392bb00e63e54126894112fa0b9c0a7424d9ef203ec0a7406789d6019c120c4b91f29019e12084eb06ea06b405487971e3e3e54033829d065a08dc177866321110906275836106e9079e389819703ce0fcc199420389ea1e5c50e86a1066227a466984a510a60af4197854f05461c24139880c835b0da4164824d035a020c101827106ba277c120809f20ca44dc87f90bb227205ec0dd803705fa0a6404488d911a2250448e91b92656057c89f800b16fa0cca1b4c2411f190d760d68241013a4242164c24116a909361b88241a7fa13ac0d680830482080c1c342418562277c7ca82c9035a09041588f930c463cf404f8f79009a1e2c14c835d0982283429a9335049a265a1aec2990f160da47c742c9835a02747aa4241835a13ac1388386835b06b412082c907922eec1be8a80835b06b41be8fe0835b0b2427a83c9035a07a41208bbb06fa41947c690e127da0d7408741ad86fa42ec1be8fe105920f245dd837d20ca3e3489b830713c206b21e4c37d16a909061be824121210df62758f1f09d60b241ba83cf20ee0f245dd85e51e7a3e3c03381b902fa0fd42fd88dd121a0244105830f06fa3e6a1e7c2c906ea0f245dd883917763cf47c981b913c2242c0d9814e879313ac1208f54877713ac78f43a7807607021d0c7eb0dcd0e3e22f932686e301bc891436d876a11da1b4c4b5067a4d2a1aec8d123720d721a9c75b22550c0e7ef90fd21be418c0b2912884830b241818bbb0482277c0518d9921763e3489c9065227e43fc6948037030e1e24230829915ae0222181cb55048313ac78f82c906ea2eec4ef80a31b32090483b939f09d63e546948f9b1f262e4c7b18f3d1ef2278414c893901f5090616484f506ea028c5dd89df09d634a47b18f951e7a3e3c7bc829904823e4c0338203139a07a418142418f1612d40e1861b231a493c188897d1eda25040d580fb04823e6a19dc4b506750c0e34283c884d70e5c0cc826a85db377c89142c980de448c158c06f1bbd0a9e037837522450a069fb8f9c84a3030c0d1825084e3170c121426b99360362128c5c31719078e17a90e08367189499241ad91a2043e0448037217501be95d806e817f062c7a0406f80de12241768271036606b414081e3021e170c0d180bf0aba313c180801f0912131c8999137227214dc2578dc4821f0b24087825104e20b240d6828103c60a9c00f92e90741078e164801f1fc20bb40d98281273e192c138801f0e26078c04285c3261e068c0cb8c1f04d60d4c80e426b8e26487c3ab873083c70124140825105da00f40d682c904e2007c158830103c609aa158cba3054b41940c0901c84d743bc82b8f7d2021078e11d921f071e4bd418787690eae4a2c0f1828f0b7e1704932826a85030b2400f8fe104a20bb413881b3059206b415882a5003e0a0417e90ba8503007c24482a70b86068c05f8ebf0aba0a0401d813b13ea49fc89984c72376086c2c24281803e0a9c0d185c31d7e0a041b483030a6e44da1b4c8d112720da401a819901110da6805902f20660a6407d4303803e258c1b692288503431c8b7902922e200dc14c819905010a9e00f913320ca0db489b8049054d0a9600f8489226e42ec8998fe10a6e01241529425226644dc1808303203a00ec09d81a727ba211489f861d06d241942e18ffb1de20fec3e582a306e10da67f0913719ee306c95185f0860744cc89b830320ca170c0d180bf1d7e157489f819908c2187468682311a3d0c0e67b8fee856306cc13882ed003e0ac489c90bb05320bf401b939f203a066404488d91282247407d8cab06d244fa158c1b305da06b41648271003e4e7c80483a7060244dc85d8fe1284a4074181913f08c206641cb808911b223444ac91bd13c210b483283f10b860ac21d3c2c904e2007c85d82a51fc106b6164827105da007c38984f9035a07a41d0cfe120ca43840c38ba286d3198c19942c98366027412841b3815609c412882ed003e1c4c04182430366170c1b481f913220b24848913720ca438489f862511f50da6138801f06d20bb21b6c4af22710da612185c3284a424485d906501de00dc17e817b2272022414c88d912824cac1afcd99227d0b2612185c1066619cc33d88bc84a3) (q (ReplayFast.packedGroup 6 0x11a402d92b10e6e19ec339931d00224dc4049826504be07c411581c100423a243e588f71069024e007835f009f11a423792b10e6e19ec339930106e60864112921f02de013c049868503150396235867b0e6d006606780e506e1003e00893010e6e19cc33d800f025600648ce802924e213040f74019807a0f2440c81dd0ca20cbc886838b025e00646de83591b4d04be029834524264dfc4ee412b8152003e39b867b0022003c45d807180520abc1268bfb0405003e05192b10e6e19ec339931d00220e049629213001e0ecc227881b049a080c132825f07464f4c0999161051632fc47a84d1044e01c407685b5093200b2007c0110e6e19cc1c09213258a19ec98083691032206c1f183b50696288400784a50b32128208ac4530205044e10f82270b6a07741974103849a03fe898801f227d03d612e82b3233a4f641318113149100ae0d0802a81c307e40b840d5a3e60a8a067c87f0659030626f812a817b13dc0f34087897e076a037c779139501ae3bc851680cf0f5c5c24023854e0c0a008c067189e0042010c0bd0a3e07ec07a401180de008c13f8010803335ac18a8d74802f344c68588751a3100460118713019e13e407087130e6a019c0678017257604bc00880cf004601bc08191310156006404380670cf619cc01e80230e2601ac01084c7079501ae27c82ad01aa08a4035876710ae0302008c0cf09f2008c389801101c31e544278172818303043e5407181c206c2008c07100460044263812f00de040c898807d004100460678067002e019c011806f2262040c008821d04c224940bf8202802303fc3cb8067025e008c037913102060044055410380ce033c27c871306fa065a008c03d0032211c00840ff8292019c06784f90e26008c5c3885324ca03fc097814d01830ae4156810303aa280c0a38551018204520a6c06f0046019c06784f90e260df40cb9131070600848f9412f80e2019c06780170479033e6cc80ce81cb11841998e43126e21a472240cf850a019c38987350ce619ec11782852576033c03387130e6a19ec33980ab16220d82067c71300de008c95d828500ce1cd4140913123ee03940678611002204bc230814d054e370443d8dbe829b1c4c981921f06721d5c6198196825f1c4c39a867b0ce647dc58885db07de0532067c71300de008c95d828500ce1cd4898867b0ce647dc07280ab0312033c10d864b098e09c40fa89371622080c9d0819b04c204ba0fac71300de008c0338735050244c433d867323ee1dbc49281f50eae2c440cb40cf819e0adc588819a83131c4c037802300ce1cd414091310cf619cc8fb803d052608748f98b111052080c0108a210c96066c1a08353067e06220b6c3dd05fe05b20cec1050726067401583e515be3c840e18f3e87cb067c275916687bb0bfc88e419d856213ac7cf819d1e590d4e6ee8dbd10d6376a19fcd6b06290cce2308332854f0a9c17483011edd0a9e7bd82f521a50a9641687cb0a1614242db428580460a9a140cca5221d09c61a99122829b19ec01e8293043a47cc40d814d15120202072c71301ca1cd2121c4eb0549039603380e5257602a433d8673045f2c44121416d82da024a0f7c65103ba0902072c71301ca1cd2091c2c90501039603780232576019c898812301d2132c05480af1322090c0f7843f046209c41b8822f01ca3732138ce5d1cb6219472c41ef8e26008c0338673257602a44c882430cf601bc07489b1067e02bc89881230996080c13081ef105a4994285850904e2194411685b684e316c40ee828483df09c411381ee867f13f449b8833080a0efc19f8ab282474aec033867b0ce61c4c05482431362048c1a7c29308d6080a011c067189e509401192bb069e366423e434f84e6008c1a78361844a1aa21a7c71304e60f7403340239b320f9404187130292008c39a4149a57602aa011c0670cf60f9495d802304e613d40a480670cf6206495d802304e62eec8fb808709ea04bc130807d24e21d3c4928360825f021c1a783e7025e2c54579840b15dd0f9e067822711e10d3e57192af124a0d3c8864149810e014c01e864b02920f249eb8b9f019e09841b0c12f06c22baa1f2c06704e61c4c59a83dd8b8216fc932873486b7085c87f434f869e0d6c5558351155d0d6e1ad835515cd0d3e5798abb069e2c82011c02300e108f695d80a8804709cca1292bb00ce19ec11e8b1100450a8e149853304d108be11782a305d643bc30b90ec879f320c9ea8dce8793014c2608eec8727357c6ae88651ab50d7673a835d1ced0e2e71c8dd706b6361a1bec5c51671008e12180a8802300440118393019d08be315862121e60bac7d741ef8ede0adc117837103de0d6c996887b1c950dc61b886170c56444a1b8d1190c4244421b4c24d055d054e0a990f286c32bcc20e8b148247048c4198bb686bf004c9a4435d90ca39e2199ce1b1c121044721431d866633941a78cb883eb0d74719831d03e90d761a881f510e237d2199c35119d621f467642bd857a103c6ff84171c1d0cc666f8ccd0816333a197c86f065e39ec4438e3c865f220443f88791c750cb644588731c950af668b8cfb082233d2138c27102661dbc215841f1c6507d66fb83511c6904be8868c430579041608281f5025e34ea164c6210c560e2a157c375055d0af61748f76856f1fcc9968e7b10d6) (ReplayFast.packedGroup 6 0x25041b383011f1904ce0998ad3028e085c0994147828e191c09981712822004404e818920ee13cc0b2817f03163e640a68f1f02e60c5c7c885bd03d24aa497d8f6d068a1a1479e83f51bd9062e1ba85bd03290596279864702c90626099801f1f1605fe275813282e7173c2968f2b1f1e144c3138e6e82e304cc6cf84e9026704cc87f416589862f9c0b2927082673e346b6814704e604cc89f416f89e607a2099c09d0c824bec2de8ebf034e04cc27981e90602004480e906521c21d541bd803502db4b0446894268267419480e80350022509c46891bd026505962aa86a5131a204a099d13d0266448a0a9c42306cd052e2e78272828f054c7bc814702a636d4008814b282209cc7cd8f991f2621140bb81a703463cac79e80b5013a490478f414b828e054c6da80111d323e9c7d18fa504e621140bb81a703463cbc7a092e3013a3c8a0a3c1531ef2054c0a38db50022052c7cd8f991f263e5404e8f8f096a186c78f924f062e25d48de8ec31e7a0e94139415389d6052a0a6c77b0f16457a0a5c09d1b6a44fc87f82731fc244dc32692fb25ea41940b290e082930a640e1918c828f32dc6da81491ef2193c0088147273e4bec04e8f991f263cac78f8b9325c63cf20a3c387028d05262758147a1fe3e3489b864f060209cc9cf92fb013a40748328f7d1fc104de07d89fa826743fc8ed8fe0825f15ec80c4123843e332a089c61f268d043e15d867081f722bc22688a481eb007c7c540eb85e600d47f8890c81cb0a7c07d942880df13dc02c905d28422e7c2c58b450cb201bc07540cb87b2200a049c4bf026e15345b6406f8b16229441582a5032d006600c91370126006600c814900de003c4318011227a43fc420877908ca04ba05ec5350d0e128a00cc14900de218c0078273002244f44208463019619540728019021e027c08980bd09024f9c0f180f4821f3f840df812281cb004489e9425021e020c05281472245032e037814910c6003c3128273002244f44208463284a039400c810f014a448c27b81330196078a087cf8d03263f8403d890d11a64bf485d8307021d0526037800f2121051e02c84f7097e127c2a381fd0e6d04ce1928ddc825f11f41928e4481ff516442c882d032d01be007806f069a1e3400891ed0156007c4319403108203fc32a84eb025d04ae4dd85ee822b166c0cb40ff8c42218c07f406f89d63de4008800f09d63e6408a8863025601bc0528655025f21043108f8b022202f42818687094e1d0c82e89b90a6a0a6a095c011001e13ac7cc8115108218844318f1f1eaa06fc23180e50247048c9b885fd1aa5048e6b283a11c89045627580110eee3e62037c62110c601bc7cc884101ff118c072406f90c6427442083251cf1016e1468174801f003c89b8093001f004443180bf1082003c3bc80ff08c2016c1a6831300de4b1472287f5069a0b3418988c31bf5044e26580e91cda2fec9b88a38801f03fc00780a121fd04463bb86211082498a07fc00f10c6004407f885f258a075c5038105803e377a07fc0ff017e1ddc31088411cf208c42308e448207007c87e40ff89d63de4050800e81eb0c946f240bf81da01f60089402801f01f4007913680df37ec9b88df0805700ac94d400f81ea01bc3bc884100fa218ca128fe1001e0c5c85d80bf0e8d01be03e806f21fd03d603e80ed802244f203ec07d012713ac7c9407d8022500c03e809309d6033c78f40e59cf24dc471c40cf862e1ddc58f80bf937e250c377409380de085a03ec8632822003c9fe406f80de3e34037801104e601f40518f931f32188478f8ec70052010479e81110b863db498081aa80fb01bc4319425001e3d8a038ced1042501be0518863284a003c2758fe1002242ec89e8f010472016e97a90e0809f0c6c62d802b926a1d1a014cfed00474a8c552402194d20f3a00cd1390ee244f2007d23d001d005e26f85c10b7e4994397400f802e003c98e8360802f32dc00b8011064a093200bc00f25ea1cdc399867b069e1c5c1ff845126da282c128400f801e005c00c87f500224bdc90f823104320894115802100224dc407f8105009e00ac158801f02460672010c0a9007a1fd400892f7243e4dc490283e9052611ac23c87bd0cf61f8407f83c1088e157c2d9807d04da05b411a8ca9190a054c1b882c900de45ea00cc011002e003c39b867b24de11ac1bc80a309960a2c00c4017801e005c39b8011004200a408a82028043003c010801700221cdc937867b0ce6016c42f8bfb08b2216496283c10766319c3e180ff0abe080c1d1828700e2008c00f80bf197e0cc418e910680e303b4089405b801e005c08140218e6e028c2658017002249bc00c807105150066124912a802f1cdc33d931d00220a4c06a821d10360ed41d9814b002e004439b867b10360ecc42f821d05260354054803d04ce007404085a901fe0064120401790be0d7c051838101d2132c1a58a21007e0abc010822704361a6c00b40219c56033c71788831cd5003e0108011001e039498087370ce619ec02993710146086411882250fea47d493884a5098201f44a3816f009e04cc65f9160809f041405f8adf063e18843c3835c80431cdc3399301001e00440109207256211a407a402181521cdc9808011001e4ac4237846900b6008426884a1093e49e4111894704ca013a010c00f08de))))) (q (q (q (ReplayFast.packedGroup 6 0x5044022834d015e0dd427b81ab0b8606047c980451f2a0a7c25c8011029a0d3406082c71a523d8c0398f9b0c9a041c26881491f1d041e02c84f7273e3cac1cb893d06ca0c3c5038bff03ae041c994417f808a0d341cf817e830305bc139417f9b3e0dd41dd8719282213dc0d583f30e6905c623092968127024c0b841798ef6500a0b9c46102c905c6352879f10222634457416b84fa14fa0b3d303243e26bc83f8335089e37f20afc2ef25fd04a61fa81b90bf623747938009000e04a2097c12f185d05563d192f482a3069c490407784f601dc4a941498c3635ea0a3c4a50dd2127a08ac5c301df069408a8a9c80ef16f427d8083032e1c540de82050022501c2a784571d12216c76e834324760a243f0807701de1e7c384413b807e487c83f839b03fd04d690f812f86ee4bd2022c045042d030611d9303035603041fc8c32808b01144c340b38c4648ba037c8b704ad01162758045002202ca022c4e7284a0114275806e820713dc067c2f7262205ac0d5406f9f223e640508f55014a4fd47c58f9700de3e5425c8773019e3e4c311850312ee044448b8f9b0f464bd47b681031ac2259c33183471ec5040e7ca84b91eaa3e643b98f930c46140c4bc88c91f1e13440928afb192e1d2c0a8803f1ec5033e27b80830b7a03bc0de81970e2a1d6432e8a07019e18f42a481af247633a2067cf9509723d547c789b309a20554092923880df3e6405093f51f2e02947c580830f42033c00c8f9b020612fc18483570a4601ba081c0a11eaa3e3c0928f9927ea3e5c3d080cf00323e6c97e8f6300663e4c0528f8b025e3db427b82ef02063cf40ef8f2b02a20e5c97e92dd02ce31fa081c623037605f408140cf9eaa4fd47cb80a51f1604bc27b80830b7a40f40cb8f8f136612dc09280cf0eee3e6c31f923b25fa3d8c0bc81511eda0bbc64140cf814a3e2c81e89b31eaa4fd47cb812f1eda140c4bb897f23be244c81e8f8f0b7a033c7cd8463041e083499d817702fa06d47958a4b1e79033e3d0863f25fa293c73b8f6302ee033a022c4e7284a13ac022412d836a3362022cf91014e007c7c58f1f00823e64059812d1f1e192c0228f9509721dcc9cf8f2b006204d47b1804712ce023c7cd91bd12ea0b9c8b98f92826b3e643b984b9003e3e2c020829d12662e6c46288c9036a46f44bc8cd9011e2fbc2818f93061e3db431094551f362fec3d182c4808b1e848e58087008904b600f8f8b096e04b47ca813502ee068c0d38f3d1e5602d401881210c72494c7c9816f1ed904d6020813528363d8c023808f287e46f47cd8975067504d64648979067650fc7cd412d896e1e840968f2b024204bc01892531ed904be3d0816f0e3200641dc412d834e21147cd80190c621ddc2de864109e64bc4613811480e30474038411b83a24e82087cc2f004e48b2083c7c11701040e0928209121a243c47e88c902be001c56740cf85de0c345c5840b16c1011e187831b0655011600c8f9a8057060c08d400f801e3de42a1800f813a00ac1398045019e007c6ef8047001d033e007804504e63e347f08103227a00ac06790e11b6a1e7c89f82eb062e1da40238172808b09cc015803d001e03b43268107003e043c7c58f1f028e3e640228317068a3db497d82e91e7a04b41fa8f930b7a13cc95486851b45043e275810784e6003c076864d005600f47c68fe1020644f4022831721c24bec17590650eaa061c10892c11262234447f8003284d040e0088d6c819f4ba46da404789860aec01e83c9021e08b409a821f008e1b7c9c18268808f014c93893c1064e2cb2022c23b284a03b43d3864d0e32487c39a8ed71a4a0d2433d867314420ed45888b9118c500ae00780cf0276011c0858f63013a3a4c74b8f6d09121da478f8311025e3e544ef8f992536143c0158f67206a0fac4978277088a0114147829512320ebc0818a111e561a64083412f846e3e3414c84e9283241ac027c0111f31011e04e84eb0276033c007876903e6092c87090bb1d4e3aac0a48fe113be20c4188913d051e0a5462d8db5009e3eec60b810323be04bc3cf8445203a26dc0228047227e060458f81c6827704ec067809d09d63f84100912282933f8489c90e1117242ea067c09d019d04ee07a8f8c819f09cc0078133027604140a481711ec63c7c7cc8db502de1e7c7c980cf1f3503461cb819901a105260078273026604ec082876901da1e9c326816f25f634a42758f631e3e3e6479e8f951f260c5c0a4417189d604ee139800f21763e347f08133227a36d43b482fd02e21e7c89f817f02de0c5c01b81ad08c20f440b2813b203905fe7f0913d062e05ce0f6912282e33f8418b876901da44e4326829925f608548c69065009233dc0b791228277130c029803b0276069c4a581031b421bac4a393c0828f00446d94133802236d2011c0231d85040e01d813b0ce103b63d580110f51003e07681031b6a0044099800f013a41dc27982730c8207a487f836f068a13ac7c48f1d1efe3dac3188db681db040c6da80110266003c04e907709e603b43c682730c8207a41a2837b1bf218c40a240ed820636d4099800f09e6027400880ed0ef209cc32085bd03d20d142bd84611be208942ef40ed81da36d2081c1470206051c87f4165860200d40cc92aa828f041404e8fe1026636d423080ed0ef2448c18b91db11c6) (ReplayFast.packedGroup 6 0x296a05ec0a314b5023e04781eb18be062452d812103be0d6a047c1eb011e062400f862918be3ca43d08a5b024208e4022904718de0c1c0cc8397024631fa059c0b1016a48b4086408f83d6317c6da80b30342007c01b817f02be010411c84bb053a0a4449981831736023c46281b502de46f40c091dd03860c3c0878398816707ac62f801f03e202cc05e812103de234446a91bd11d204f406881b5025507c60f58c5f003e296c02084bb1266231c46981ef806e3faa068c03701a104ae05880b5245a04aa0f5c1eb001e013a0f6c963023107ae00f80a30c51079e9f690ad06364d5a0f1c44906d9077e0198041052e30fa094c10d025201120eecb2903d5076e1e186ad24a905f695a8b411441035e08f80d6825305f40944119895e4a12000c00102310576000815c83af00043aa41d580024c8a0e3c00119ed06ee0008fa4836300047ab41af80023d020d6c0011f4d0686000902e833b000431d419b800243220cac00109790646000917c831700047f04189800240720c1c00120210606000902c82ff000476d417980023cba0b4c0012065057e0009000828b000489e412b800241c2088c0012145043600090648217000482940f5800241d2066c00120d902f60008f108167000485040ab800243aa047c001204d01fe0008f1480fb000486540758002420a039c001201501b60008f6480471874011405189e616f40cb404f80024242022c00121c1007e7c6800189d6013c2758273008a02ac1a6800f0ef6014403684c5000236cca0880111e3e3d5404182e1003e3e4c7c5862309ee2f9ca1085350a8e1a1c0fe83571f362104095406d870e05e40368045011e027c0288f790ef6007c7c584c309ee5084343807f00a201147bc801f1f162f9c7c98073001e36cca088719035616fc2e183f30c02117c2ac8f3d131e203c0dd810a80db05e46d98045011e027c02882051ef23db43bd8313003e3e2c26194210d0e01f2028c4eb009e13ac1ba8051015601d40478f55003e1dec1a680451f2a3e2c83b84c11f265084343806d00ff3db4189807da65e01fc4df894300f901b6311801f1f1613dc1a68db300da06ac7b185c31a520a6479e845f06d624fc9a340ab808a023c04f8f78811f000478f407580020ef4022406d818236ca028c4eb06ea01d4028834d00da0114007877b1f2a06544be894100fb000478f801f1f1613dc3bd8db30182043203ac051069a01b4022800f0ef63d8c7ca8111032901b6022800f1ea9014610b8045013e0eec000c4eb1b6600440008f98808f1c2c066870c8003000403e8182800313ac6d9805125fa01146d9808b030603d40298051008e0ad40f994110302000483b84c125de3e4c79b8623037e045c04888e311c226f44888209163e01d44b38f9a800301146d98f950302060c07a805300a2011c0f98f8f032a25dc4ba806d23be46f404780910012000400381b5037206fc79e8f9301563e440c88f2b074e4c1c11d83f105b23db2055c5c9008a36cc15a816f25c23db416c83f1196605d433d8c3a8127003c098405189d6013c13984eb030607cc04580ab1ec601443bb877303063e540598f9a80a313ac028804e80fb022c2a0404f809e36ca028c4eb00a201f40c1804501ea41dc260809280a30dd4275807d030601147b180f500a2130c05e8092821719546a8407383e618cc03940939ef2024c7c940bd808a014c2618db300fa022c008816f09e60dec250868700ff042c0bf405180fe01448839155062e09bc83e405180fe07cc7bc819500a23e4a03fc1f302d206547ca407d80fe01f46d9407f89d636cc0c180451ec601fc3d080f50986014c1ba80b31f360064279816f09423db4343831b05de05fa059c0451b6603d42618053282205140aa8f9302be3db203fc07f03160e1a03fc04503123e6c31b8f9501ea014c83b84c11f2606fc42080bd00fe02cc4c989971336245c4de896511ca1d0c78c86c90d761b14004800104aa094c213888c817b25f44ba89bd11da02f20c5c1891f3618dc7ca81f31f1e06543fb897d12ca05a47c9884108c622420b4c97723be03d46d9816f02d23db20c4cf95070e07cc0c58189032b26cc23d8f8e831736cc0aa8f6d063625f44ba89bd237a1d1c77b883f036a06fc17c8a151f2506266d9941105bd060e2758178830336cc0088f990ee63e520bcc1791ea905fe6d980111ec63db41858f9882f301140a6c0a3001d05261cb804a828b13cc250869f093d044614c833c817b1d0c05e85f4820b09e445a40e7856a00f493a90031441024e311804520fa06fc18b88e311c226f44ca87450c0e17c203bc4811d9247d2022c4e9020a01144c34073a286188c8494045808a0d3405480e700e650446cf8011280601dc0a68045069a05240888093015d044625c92608127011418984eb1f2a0a7c049897d12820ba41b2409389d60c4c28182730c224bec79e82e9274e511203bc011280619dc0a68045069a01dc0a480af062604446cb84bf0d0e024c82e853509d63e4c7cd86212549044608884b7028904462758f8f1f26186c281897d022226f47cd93430f3e20fc2738f91131e193426f83611155024e3278092829b00440bc804480ef01141a680af00ee09ca073c0731b3e0114008940327fa1dec073814989d63db2039cd9f00e60114083c34d073d01ce2758f1f02fe)) (q (ReplayFast.packedGroup 6 0x403c660400d801a007a00ec0ab04220332006c4ef0e4200a4077801d1fba003200ec133028a02dc014801d01de024c15a92ef01463c3c176810d009e479c0dc88dd11fa3ca409a8048803b024c07780290146022c00e9077020e317c7948037012603bc0518f0f284a006416f82ab01ea030c0c8401d8126028c314805301de00a4049926102320afc2628f5927ea0074097906a80a703bc0148f0f0126028c31482ed021a3ca408c868d23ce06e40bd815511c21e0465b8b97132a129c3a480b1022a2b6a020c03725b5003604580a91ed2296c0208fed11c2244446e91df016e014c07780d5001a021c039939f09e2079c03a819b02aa01ec03e40879ed2296c0208fed11ba234c183818728510106020810c80a7014c7b4804114b63ca490f9303061e0fc48ee88dd11fa04340e1818702c1014e020810d1ed2296c7f681c311ba23f4024c1df0089010607780b70052149454e4029801a0622011cd631d110036006808b064604cc0a28023001a18a2011cf29284a003401a80c706b6010462f802905da0124011804501f21c6446c88d1123a46f48e0830f185e08d4183909f27d500a60208c5f0052296c0c680ef001a00d402984c120ee2b6c0df8fbb008a1c640d0808711ba024478c830f001230bca2a8015011a2364468891d13c204341fc8139060e0e5c8028080811b003401a80c701f1021e01a80c711a603e2020c1f1031a00d4043804105da470446e88d301120bd497a8044808300a452d818d01de003401a80c70116014c260907700822b6c022917505ea300a043c1f10052296c077800d018e022c3b487a30f4232dc9308463010e0bb402984c100820ddc1bf804505ea3692043d1c10d1a404a020c0e71e6d00a6006808b1595008e18d91d718b5003601192b91e5213bc0068029017a509439182ed0c96021c56d8c6b25f60432006c133017a022c244800d0bca31ac27f8723021a192c0d194470109003605e800d11aa237c8ee80d503e207bc62f400d91d200340148133006a50943918adb021a192c16082cf03a2473465b80b30a22066405f80d9072e317a006c8e901aa00a409980bd008200d405a800d046a023425394250e462b6c32582c1059e32dc05f8c5f04720e5c06881ef008a012c08b88d10a2216cc2dd91bd0a96205c5b8810f06b502fe06a802903e22f0c0af835a811b00d405e8041016a00341c4895101aa00a409982a10e462b6c05f9425059e023205fc2390ebe011409e835a811b1ad40468c5f284e2f0c1ad402980520c3c05e80351e52035418d9261008a07c46178c5f046a0a740f78307072e46ca014c4f11ce202fc01484ef19261c8c05e91dd11be254464a88e3137a2374469819928520bd41ad82ed008a05bc0aa8adb27ca32da014c0bd017e2dc446e88d3033200a20afc77902e5050e1808c8a82772b6c0229337021904c63bc817081b70d8c127830f01b5015601f813b00aa059a094c4f1024700448354115828600ec31e852527924e62083c43b25dd03be95f802380460356099814481870c1c88b8c0e810b02142e18196814f170c04280ee80f3333c664807906aa32d2047c55727de4f7203bd01502e9011e11a81c08047011c0118130808f022c0238023014d011e083814b003e011c97e8f28808f007c6498077003e1c84022801f27ea39c40f8808f05da014c023856103260bd409480c301aa32dc3b887f71bc60ddc6d540c3810a509401e87a305f24b7439981150e2e06240618035005a022411a8bea811f007c9fa8e7103e2023a03bc01f00ee4ba47944077803e1c8400f8c930ac249d401e817d056a08ec00f873927ea39c438c8155185e01dc5638377051600640b784c6820f09cc091810724c24fd4835813d8e321e84399410784e6041c091c01f008e046662f8045006e3eec62d82f1036a06e445b810d11b2282c044818d0311041e6da810702de055401185610caa1ad4023808b0e722b6c65b861f037e1fdc42081c706ee51545fd8e7d1abe1fac4104107803e011c0c98c5f006e0c1c091808881f307547c1408f81f20462035c5cb0b9a49944fb4047809e008e0a5802280530c04a144023829a07cc045801f011e36d4083872315b6509452d802f03e2477446f895120aa0bb4014835b02be49840238189034e073c422810d004632da023c1f30116023c6da802f02be498433b810715b607c48ee88df1192238c4de8041284a15840908c6b027a018c08684a7051e068c4228cb700d61a1c0238268805307cc0458a5b020e2b6c6da808f03e2477446f895120aa0bb42b092fd03ba04f40c481a7287e32dc30e8029039e04320f8c30f0636060690f8044820f053408381f30116007c047814d03020d6c97e8db483070c1c0c1410fa44e043a0f6c41b17ad077e0c39362838f179400c41a1847e3b220c1c03504d5040627d8100830313bc2b081dd14b61c8c0c081510311060609e830f063601140bfd21f1e51057e14f84bb092d04f609088da824723440f682ec821f1c646178ec91795023e139801f0c52048c047801f034e04f4087804118be150c24a82fd052e41aca128215108a1de465b413d8246023c00f94251e52069c3d0884502a204ae00c8cb68247023c00f81230c52158402f81dd18be0544649802f053a2e6c0da81c714160432091c01f0c5202f605e810f801e) (q (ReplayFast.packedGroup 6 0x3641f8828f053204340589261098a020400a814b0e46170c28e852302ea025c04a808514ae1c6c03e804480130e5c0c7803900d223ac46b82fb0112007a003c397031e00e417d8297023a001c034824f11d600244658062800f047448d891d11d623349f8800704b10096002801e80271e0c3bc8123028900160028013015e016c0128adb00260d6c0028a5b005e01d4094802910c600ec05b827b08a6046c0324029996e016c0128adb0026001452d802900760112014c35b0c8e01d401782cd00ca29847e5811b04e50096009835b007601149fa8123004a0c4c0a2402580521da401d80450bca41ac00c84ef196e0094391402980b600ec022801306b6001452d802f00ea019403584f10246051401484ef0082013c39181cd00a6068c658406b85d601ac16a840b082e4aaa035c8b723d6236449c81530111019602282eb021a075c0b6405b80760114009835b06260352020c03b008a004c1ad800514b613bc391831305d600bc03a8029009e009465b8b1f136e234c8ef808924120fc40ad931b02190096014804f00260d6c175800514b600bc855817703460224012810c807736d4020810d016e004c1ad8029009e0c040028a5b005e014c04488d91282068c01d405380ea067c0cc872313560622028d42500ea0a5c14f8c5f00a64982020c04104e5009e0138cb6808300440a2801306b6001452d8075008249841108775053e0bb427b8059002600a4027835b000a296c01780750602509c46c89410076053c1b24041802600a4027818706b6001452d802f284a0c04a1388d911a223544a0891d237223a401d81a7031202d45ad83f12606317c14b80d1072e036c0908461257e061465b403b80260d6c014804f002205140028a5b00ea42ac03c8cb70262317a014c01300760d6a009c00514b600bc03a80d500520434020804f014a05ec9fa82ed20d6004c62f805102060112028c17b05e2022403788d88083028403a402980ea00a4050804e805303549fa906b00ea019417684f70052033c0224029800a296c06a93f520d6064c0098c5f00ea0194176805909ee00a456d802f05e208dc04488d111ae47ac48882d3061e026c0da88e7257e02dc2e1898b036632da014c0d500ea0784050804f014a0bb417b8a07008a0c3c0148177031a27fc0c44029800a296c017802918be0bc493940299e52004e01d835b000a296c03a8055008a010465b801315b648ec13940138f460bd4a1488d511d2232446891b911b222dc03a81f30022051405282ed00b213dca129369021a01ac02881b501360c3c16982d50012002c11a83f102ea004c05d80290311014617a942911ae2444a1288e7257e0b7c05b4041800a296c03a803b00aa011417a942911ae24441ad81f30022051405282ed00822b6c00c9395036501060028a5b00ea00ec02a804505ea50a446b891106b607cc0088145014a0bb4a12804103123fcc13984f7010601440de8e8924ca0e7498a87368083118c0f9811d010e083c10392bf025a06da01dc1f3000a04fa016c01b08be0d8a00dc123028a41ac18783130301003600681c4801f00340e44005826609cc00f800f003605dc04581eb060200b401a808911b2250422f800506020514930877506d60d9c14c830f02fe317a007cf29003605dc04581eb060200b40028075040a003c95f80eb0c3e3da2007c00525d2131462f801b02ee022c0f58301005a00d404488d7122223644ac891d1282117c03a809f001e031c0d485c3000a0e5c21683f10bba036c308828f071e083c0da811700b500b603a809f001e013c00d802d03120694086402d80ea0134041809f001e006c0ac81a90076072c045845f012636d40028177003e2b6c070830118be00dc02088d911a2235c48e91b912223f340899377267a02c495f8117196e00b40c2808d05324982049c00500ea08146da4005800a0112046c235161a43ea00dc01b003d01e690f80990181009e07680188037022c00d8075013e003c002804f028a01140c4845f004e317c03c94610eea41ac974926080f30594187921f1b69009e00d8189072e09cc0458075013e003c027845f0602006c0ea8189006a022446c8959085a0fc446b89110bc618441798a65257e06d4324863d266632dc56d933d0219006e00f8075013e003c027808d021a05ec0458005008a006c0588027009a020c01d81cb0172117c139807901e6045c0a083370126317c02088d111ae46e44888fcd040e0aa456d4093803e024403a407980ea007c1ca807918be02460708f2880f301d404f800f009e117c00f830102f6010446c8959085a0fc492282e2803700ec07880f70036502c03a804d010600b404681cb0172022c002809f001e013c00f8045021a0cdc11d817b18be0bf403c408d80ea0134041803b039602e400283a70176502c13985c320763f1c022408b80ea027c1ad400580ea027c002835a810f18d499d4005828a021c00f8ac70626007c175877903d611941b3893b11a6477c8e88005248d021e13980870b86007c03a809f001e262c54e85db25720754308862905d603ac0c4408784e648ec00f8075013e003c31482cd0276051203ecc5f182e051203dc30100d90126024885a80eb00340c54055979e0d6a029c67700a900c6018805280e7137c1684053823a034a024c5c71056065a014c031023a) (ReplayFast.packedGroup 6 0x69c657403182120f84609402d801e008c27d81d904e6028400681e9000e191c50c820315c6068c0f6400f801e09ca006c273001a003e1128920801b13ec13981d90c8e28647e58023040600943cc8caf034e08ca003d25710b90006014802303b2191c4318133013a13ec0f985e50ac215242a580a1004a1644553858f005a1ad40008007001a200c4eb89d912de26840ce8d5718ea06540308d41233e003c6a8803107be353420c8d46806305ac1e2400f88e6197c29f400d8bca13ec0ec809d0266191c01185610052152c0508549004a1644553858f005a000443181f31ab631dc0ce899f12da00e44c68d55001a0b0c1ef8d4f08323522006cd590d6a00dc6a140078d6a218c0f983c7000e06744cf89d312da003463b803907ae0f4c4c682c31aed00363fd83db0f9e31e2003cc7507b6356a000c02d03b2191c27d80290a9200942c8858f0a962a9c05085610046218c09981f30bca001c1e383a90756003c482890913a625b44d2819d001a11b44c68c13191a00e40008f331b6100360068e3b07b6323a006c3d307aa327a003c031005a1ad40ec864709f600a42a480250b22152c05085610046218c0f985e50066200c4e789d913b6240c59289a10a7a067401d800d191e10dc2338c83000e01ea006c4fb0106179407e800f001a10c4222843d086e05646f78e3f1c3217fc01a8a08807707cc2368473044a304c64680011b62320c66a80c901fa049a019c1d90c8e13ec0148549004a16442c7854b0142158401181f30bca00cc01d8e3b08da11cc60980011bb100ee64f80fd086e003c48288f3024e031c6578e1308323762019c02d03b213ec0148549004a16442c7854b154e02842b0802310c604cc0f985e5033a267c4b68039131a00ca01cc6b5076a0efc609853f14863b74387879f0506372c6448d69006f01840ca4033805200942f288630ac207cc0ce899d120600c427d858f014204cc0418033001e10c4222843d086e37cc7248e1d068617fc01ac2db032d00ce0148549004a164432385e510c615840f9819d134a14f4016858f075a03f4648846700661e7c4574033a53a3222018c02d0d6a191c0148549004a16442c7854b154e02842b0802310c604cc04e81f30bca0c3c220938b00ae263401883ab01fa00cc4018c9f192206744d2853d08ce0d4464440338882218c4ec89db134214f40ce8c8f08ce0d446414031888200c44828909120e274c49189a512ba067401a8033019609d464f8e3b1cb20d54033403593a6467c6fe82c3078e200c7098e3b070a00d42338e7306b20b2c73a40358fde0412019cd8901ba31f2018c441001d00b604e8025005215242f281f310c6191c2b085910a962a9c2c780230142057416380e91b0631ec6bd83db033a267c4e98a591b09008e6da8029004a00b4018850704e6002ca1280228063141c2958151243100b60128029005a04cc27d87bf014236d401882730f5e07a41db83c107864d540804031803e358c05b402d804a00a42a48273005a00fc90c87e50fd236d427d85bd2552076450380a1026607a476e8268805b191c0ec84fb005204cc05082731432212c2de92a9140e1554012850701060e4401687cb0a5236d40f492fb0686031402e402d872213ec0148549014209cc2de92a903b2281c187855500b2009404e80830f764e6c90c80e301be100495e8a5b08e60d6c00f8c13005e0192014c1d90c8e465c139401580fe00240a681108027078c461400b81060b92004c1f30005001e18382fb1ef1000e00f800900060bd402240038006001c00a8c5e801309cc0018a5b005e013c004818d2852235408e80250a2223a401880691e36043400580b111ae244446c88b7000e317c2e1801305ae011400ac13f00ea01546da401387e201da004c189000e317c01f804f0006296c0998145004a01d40c9801306b602949fa82ed20d613dc02c8bcf008a0bd464588d911a2235c45b91b912220054187809b036a077c004810c802b4e9c16980470219004e02781930006296c017800718be0094180814311b2235c4a089111e521c9400d802d00a20194004c015016d000e0998007004a013c009818900ea317c048819300ea027c1ad8301028a0114139852500524afc9048931116e23fc48888d900120224001810c8027013c03a809f06b6001c62f803d026605140128511031a00d479487250036117c18081650112004c3ba88d911aa32dc93088b711d24ba433b82bb008a515c16980d7257d005603a852514164e9495f81b511ce2b6a003c01f016e01d4003835b013e296c01980250a22013c00f83070326322c46c88d511ae22dc4648911002a062429292bf0f6e0bb401b82f7036a082c65b81551b6900de022830d00530fc47fd81d6802b0c1c0388c8a800f001c0c48025009e09cc17d801f032600dc04488d7122223448dc88d91282117c1a6824500ea14942908529257e0024086811315b60054014820f024a296c984830f1542019410280ad28c641aa014c5bd00ea13ec00f8193284a184431a860b196e2b8c425884f0f9601f40228a712469005600f811315b616f403a84fb284a06d40ef82470089002603a8a0b274a06d49d68ada800f0bec027845f048a0094288942500ea00e40c78397000e296c0268009022e047c95f801f0112236446a891d12b223a421681830096)))) (q (q (ReplayFast.packedGroup 5 0x179401340218e5e4c5c38b87150a3a148c6dd87ca802b004495f8015004200c43dc867b026e4c5c404942c806300440028031006a512409b40358f86170494a40318022001445788ab103e0ec41d9801710c238c42ed402180221cdc96781370fbe207c1d983e9180d005600a81ad00b245840d680310332018200ec0210359003e0078003000204aa007c00f0c9a000a007c8a5115e03ec008800f26020072007c0050022000402a8a4f0076003c0d4803500b9017e02f84d0806b00d452d406380ca00e2030c0e50071006e00d803880b700b40ed4053800a090a028c221007101262598038808302f4001403f800a0622019c00502f100c60028168805300a401684a4800b00141768003026609cc6da939f034e00cc0008029005a00fca12814700a600c42a9804100a201249df81ab162214a401240539d161564922850b006d00fe01980010032509465b8273034e2112019c03304e500f6014802d00a61634252403380720024019403b80be00ea019c1eb007a00cc52d829f24c100f600282ec806700cc2b0803c8067007c01f804f029a13440ee830505fa00cc835403f80c207ac0ee84d11b6a00ce029802d00221f24053803b0002069c02d803f00da042c01981871975018612281eb006607742688d66800b000c1398005007b018c012400580c2053452d84b10912158401f8001034e023c26480251b6a00f40028026807b193429085290ac2069c01e8ebf0b82109420182bd073626d40338584802700040098f9280cf0e3495a884510390186139806127ea41ac002c00115b650940d3814d14b600444228145003e32dc00282dd00c7149495f40618072053452d8c5f052e122426580e9006649840308011028a088400f406182ae41aa009c0011ed1003e00780128017002c03a4027801e009a02ec32100e9016e57d8074801b003407f4059801e310a02bc25b00e90156102807480a7508403a4051801a07f2026d05d00e9012e9c280748093003c9aa4047801a07da020ca0700e900f64d580748077003c0574039801e0d6a01bc00d032d00d602680748067003c163403183a601d2016c4f700e900a602c807480472534176402180322b1a00ec00d10c220ac1e6400f80ea0284001400d810601d2003c7c70f7614ba000c075003e001c000813309f6020c006805903ca0122006c00d0142150a006c09d14b602dc79489530a6a0004099800708a64c6ca12809d02a20c04121942911b2234445b8963028a081400e8083244a03a41708984800f09ec1394001a84a008c0ec864709f600a40008273257e16f495480a1001a07a4003800f005a4acc01882330042) (ReplayFast.packedGroup 3 0x1602080090022001495f81210f3e000400f802d00ae00344a38025196e051456d804b168a210430e88011942089c63940058002010400f801124c2001402f802500620134745800700b50026004800f0026013a007c00f0bca0064027864d0039003e00a800f000a005c37c86ed262e169419480290ff2010200bc1c7000a00fc65b80250082204419492bf009a008a00ac039002200540dd803303624bec0d7802b063100560e3801124c2179400a8021004e36ec00b92cf026e201c3408659004a00f4018c14500820144176401780224bd4339867b002e1f0c023802d008a0514020804905d9005e00b93b2804f)) (q (ReplayFast.packedGroup 2 0x7c01b802d002200143cf803124c100160008009284a01cc01c801f005e00dc016800500221da42ef81772852000c01f8adb196e051417692fb1082010c08680b502e60c3c01c88d911a226f48dc88b12686058c11a8b7f008900160009425001618f40394001800600fc95f804100020014176894d15b5) (q (ReplayFast.packedGroup 1 0xbc00384250036018a003c01f0072010400285c300a60c04a1488d511d200bc01f8025021a317c2888148800b010401c801f06020004004942500e6) (ReplayFast.packedGroup 0 0x14b0e4636d400080050c96000a002c0050b86170400f87250082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32287 : (runProg 6 (evenMask 217) (s32287,get4 s32287 0) p32287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h30 h34 h38 h70 h72 h86 h94 h98 h104 h123 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32287 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3076,(R Z7194 u104 104),(R u1 Z3 1)⟩,⟨Z790,Z4060,Z790,Z790⟩,⟨(R Z1496 u94 94),Z4620,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2421,(R Z5596 u126 126),Z2421,Z2421⟩⟩,⟨⟨Z191,Z3279,Z7399,Z191⟩,⟨(R u91 Z971 91),Z4210,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1658 u94 94),(R Z4957 u86 86),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2591 u98 98),Z5853,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u27 Z531 27),Z3447,(R (R Z7645 u34 34) u98 98),(R u27 Z531 27)⟩,⟨(R u30 Z1109 30),(R Z4340 u86 86),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2028,Z5132,Z2028,Z2028⟩,⟨Z2691,(R (R (R Z6840 u34 34) u98 98) u104 104),Z2691,Z2691⟩⟩,⟨⟨Z676,Z3707,(R Z7813 u104 104),Z676⟩,⟨(R Z1249 u86 86),Z4486,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2239,Z5378,Z2239,Z2239⟩,⟨Z2873,(R Z6976 u70 70),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3103 u123 123),(R (R Z7251 u34 34) u98 98),(R u65 Z28 65)⟩,⟨Z815,Z4098,Z815,Z815⟩,⟨(R u30 Z1515 30),Z4652,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2443,Z5665,Z2443,Z2443⟩⟩,⟨⟨(R u72 Z387 72),Z3309,(R Z7464 u104 104),(R u72 Z387 72)⟩,⟨Z1011,Z4242,Z1011,Z1011⟩,⟨Z1814,Z5041,Z1814,Z1814⟩,⟨Z2626,(R (R Z6454 u34 34) u98 98),Z2626,Z2626⟩⟩,⟨⟨Z580,Z3509,Z7683,Z580⟩,⟨Z1170,Z4378,Z1170,Z1170⟩,⟨Z2150,Z5169,Z2150,Z2150⟩,⟨(R u101 Z2745 101),(R Z6892 u70 70),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z698,Z3762,Z698,Z698⟩,⟨(R Z1355 u94 94),Z4524,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2261,(R Z5417 u126 126),Z2261,Z2261⟩,⟨Z2898,(R (R Z7010 u70 70) u104 104),Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3219,Z7294,(R u1 Z89 1)⟩,⟨(R u65 Z875 65),(R Z4132 u86 86),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u27 Z1570 27),Z4684,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2465,Z5747,Z2465,Z2465⟩⟩,⟨⟨(R u65 Z447 65),Z3339,(R (R Z7526 u34 34) u98 98),(R u65 Z447 65)⟩,⟨Z1035,Z4276,Z1035,Z1035⟩,⟨Z1853,Z5084,Z1853,Z1853⟩,⟨Z2653,(R Z6715 u70 70),Z2653,Z2653⟩⟩,⟨⟨Z605,Z3550,(R (R Z7748 u34 34) u98 98),Z605⟩,⟨Z1195,Z4410,Z1195,Z1195⟩,⟨Z2194,Z5201,Z2194,Z2194⟩,⟨Z2824,(R (R Z6924 u70 70) u104 104),Z2824,Z2824⟩⟩,⟨⟨Z734,Z3826,Z734,Z734⟩,⟨(R u91 Z1388 91),Z4556,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2310 101),(R (R Z5462 u86 86) u126 126),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2939 121),(R Z7034 u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨Z161,(R Z3263 u123 123),Z7340,Z161⟩,⟨Z924,Z4170,Z924,Z924⟩,⟨(R u30 Z1621 30),(R Z4716 u126 126),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2537,Z5775,Z2537,Z2537⟩⟩,⟨⟨Z491,Z3386,(R (R (R Z7589 u34 34) u98 98) u104 104),Z491⟩,⟨(R Z1092 u86 86),(R Z4308 u126 126),(R Z1092 u86 86),(R Z1092 u86 86)⟩,⟨(R u101 Z1902 101),(R Z5101 u86 86),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2675,Z6760,Z2675,Z2675⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3620,(R (R Z7765 u34 34) u98 98),(R (R Z642 u5 5) u45 45)⟩,⟨Z1219,Z4450,Z1219,Z1219⟩,⟨Z2223,Z5303,Z2223,Z2223⟩,⟨Z2855,(R Z6947 u70 70),Z2855,Z2855⟩⟩,⟨⟨Z765,Z3874,Z765,Z765⟩,⟨(R u91 Z1423 91),Z4588,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2380 u102 102) u126 126),(R Z5499 u86 86),(R (R Z2380 u102 102) u126 126),(R (R Z2380 u102 102) u126 126)⟩,⟨(R u121 Z2975 121),(R (R (R Z7129 u34 34) u98 98) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3091,(R (R Z7205 u34 34) u98 98),(R u1 Z10 1)⟩,⟨(R Z799 u8 8),Z4070,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u30 Z1502 30),Z4628,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2431,Z5604,Z2431,Z2431⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3283,Z7418,(R (R Z268 u5 5) u8 8)⟩,⟨(R u91 Z980 91),Z4218,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1765,(R Z4963 u86 86),Z1765,Z1765⟩,⟨Z2595,(R Z5869 u126 126),Z2595,Z2595⟩⟩,⟨⟨(R u91 Z548 91),Z3467,(R (R Z7649 u34 34) u98 98),(R u91 Z548 91)⟩,⟨(R u30 Z1113 30),(R Z4348 u86 86),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u121 Z2096 121),Z5137,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2695,(R (R Z6844 u34 34) u98 98),Z2695,Z2695⟩⟩,⟨⟨Z680,Z3716,Z7833,Z680⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4494,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2243,Z5400,Z2243,Z2243⟩,⟨Z2877,(R Z6980 u70 70),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z3118 57),(R Z7265 u104 104),(R u65 Z32 65)⟩,⟨Z819,Z4106,Z819,Z819⟩,⟨(R u30 Z1519 30),Z4660,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2447,Z5708,Z2447,Z2447⟩⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u104 104),(R Z3313 u126 126),Z7476,(R (R u72 (R Z402 u70 70) 72) u104 104)⟩,⟨Z1015,Z4252,Z1015,Z1015⟩,⟨Z1823,Z5065,Z1823,Z1823⟩,⟨Z2639,(R (R (R Z6538 u34 34) u98 98) u104 104),Z2639,Z2639⟩⟩,⟨⟨Z589,Z3515,(R (R Z7736 u34 34) u98 98),Z589⟩,⟨Z1177,Z4386,Z1177,Z1177⟩,⟨Z2162,(R Z5176 u126 126),Z2162,Z2162⟩,⟨Z2766,(R Z6905 u70 70),Z2766,Z2766⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z3776,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u27 Z1363 27),Z4532,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2266,(R Z5427 u86 86),Z2266,Z2266⟩,⟨(R Z2910 u104 104),(R Z7016 u70 70),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3239,Z7302,(R u1 Z101 1)⟩,⟨Z896,Z4144,Z896,Z896⟩,⟨(R u91 Z1584 91),Z4692,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2473,Z5751,Z2473,Z2473⟩⟩,⟨⟨Z471,Z3353,(R Z7543 u104 104),Z471⟩,⟨Z1040,Z4284,Z1040,Z1040⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5088 u86 86),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2657,(R Z6727 u70 70),Z2657,Z2657⟩⟩,⟨⟨Z609,Z3569,(R (R Z7752 u34 34) u98 98),Z609⟩,⟨Z1199,Z4420,Z1199,Z1199⟩,⟨Z2201,(R Z5219 u86 86),Z2201,Z2201⟩,⟨(R Z2831 u39 39),(R Z6928 u70 70),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z749,Z3833,Z749,Z749⟩,⟨(R u27 Z1395 27),Z4564,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2317 101),(R Z5467 u86 86),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2943 121),Z7047,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨Z165,Z3267,(R (R Z7358 u34 34) u98 98),Z165⟩,⟨(R Z931 u86 86),Z4178,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1640,(R Z4724 u126 126),Z1640,Z1640⟩,⟨Z2563,Z5783,Z2563,Z2563⟩⟩,⟨⟨Z499,Z3415,(R (R Z7595 u34 34) u98 98),Z499⟩,⟨(R u30 Z1097 30),(R Z4316 u86 86),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u38 (R u37 Z1908 37) 38),Z5111,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2679,Z6775,Z2679,Z2679⟩⟩,⟨⟨Z656,Z3649,Z7787,Z656⟩,⟨(R Z1226 u8 8),Z4458,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2227,(R Z5324 u86 86),Z2227,Z2227⟩,⟨Z2859,(R Z6956 u70 70),Z2859,Z2859⟩⟩,⟨⟨Z772,Z3881,Z772,Z772⟩,⟨(R u91 Z1427 91),Z4596,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2389,(R Z5507 u86 86),Z2389,Z2389⟩,⟨(R u121 Z2982 121),(R (R Z7135 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3095,(R Z7219 u104 104),(R u65 Z20 65)⟩,⟨(R u72 Z805 72),Z4082,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u30 Z1507 30),Z4636,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2435,Z5634,Z2435,Z2435⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3289,(R (R (R Z7445 u34 34) u98 98) u104 104),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z992,Z4226,Z992,Z992⟩,⟨(R (R Z1787 u33 33) u39 39),Z5009,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2604,(R (R Z5990 u34 34) u98 98),Z2604,Z2604⟩⟩,⟨⟨(R u91 Z557 91),Z3472,(R Z7661 u104 104),(R u91 Z557 91)⟩,⟨Z1151,(R Z4358 u86 86),Z1151,Z1151⟩,⟨Z2117,Z5152,Z2117,Z2117⟩,⟨Z2699,(R Z6859 u104 104),Z2699,Z2699⟩⟩,⟨⟨Z684,Z3750,Z7843,Z684⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4506 u126 126),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2253,Z5404,Z2253,Z2253⟩,⟨Z2884,(R (R (R Z6995 u34 34) u70 70) u98 98),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z3149 121),(R Z7269 u104 104),(R u1 Z37 1)⟩,⟨(R u72 Z823 72),(R Z4114 u126 126),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1553,(R Z4668 u126 126),Z1553,Z1553⟩,⟨Z2452,Z5714,Z2452,Z2452⟩⟩,⟨⟨Z406,Z3317,(R (R Z7502 u34 34) u98 98),Z406⟩,⟨Z1025,Z4260,Z1025,Z1025⟩,⟨Z1827,(R Z5071 u126 126),Z1827,Z1827⟩,⟨(R Z2645 u123 123),(R (R Z6546 u34 34) u98 98),(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨Z593,Z3522,(R (R Z7740 u34 34) u98 98),Z593⟩,⟨Z1183,Z4394,Z1183,Z1183⟩,⟨(R Z2168 u98 98),Z5183,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6911 u70 70),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z3786,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u91 Z1378 91),Z4540,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2270,(R Z5436 u86 86),Z2270,Z2270⟩,⟨(R u57 Z2923 57),(R Z7023 u70 70),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3247,Z7308,(R u65 Z117 65)⟩,⟨Z905,Z4152,Z905,Z905⟩,⟨(R u91 Z1591 91),Z4700,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2482 u104 104),Z5760,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z480,Z3372,(R (R Z7568 u34 34) u98 98),Z480⟩,⟨(R Z1063 u5 5),Z4292,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z5092 u86 86),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2661,Z6744,Z2661,Z2661⟩⟩,⟨⟨Z613,Z3577,(R (R Z7757 u34 34) u98 98),Z613⟩,⟨Z1203,Z4430,Z1203,Z1203⟩,⟨Z2209,Z5261,Z2209,Z2209⟩,⟨Z2839,(R Z6933 u70 70),Z2839,Z2839⟩⟩,⟨⟨Z754,Z3859,Z754,Z754⟩,⟨(R u27 Z1399 27),Z4572,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2341,(R Z5478 u86 86),Z2341,Z2341⟩,⟨(R u57 Z2948 57),Z7092,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨Z175,Z3271,(R Z7373 u104 104),Z175⟩,⟨(R Z935 u86 86),Z4186,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1650,(R Z4732 u126 126),Z1650,Z1650⟩,⟨Z2571,Z5820,Z2571,Z2571⟩⟩,⟨⟨Z507,Z3433,Z7617,Z507⟩,⟨Z1101,(R Z4324 u86 86),Z1101,Z1101⟩,⟨(R u38 (R u37 Z1915 37) 38),Z5115,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨Z2683,Z6802,Z2683,Z2683⟩⟩,⟨⟨Z668,Z3658,(R Z7802 u104 104),Z668⟩,⟨Z1234,Z4466,Z1234,Z1234⟩,⟨Z2231,Z5360,Z2231,Z2231⟩,⟨Z2864,(R Z6965 u70 70),Z2864,Z2864⟩⟩,⟨⟨Z776,Z3885,Z776,Z776⟩,⟨Z1447,Z4604,Z1447,Z1447⟩,⟨(R (R Z2404 u39 39) u45 45),Z5538,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7167,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3099 u123 123),Z7232,(R u65 Z24 65)⟩,⟨(R u72 Z811 72),Z4090,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u30 Z1511 30),(R Z4644 u126 126),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2439,Z5656,Z2439,Z2439⟩⟩,⟨⟨(R u72 Z336 72),Z3299,(R (R Z7449 u34 34) u98 98),(R u72 Z336 72)⟩,⟨Z1002,Z4234,Z1002,Z1002⟩,⟨Z1800,Z5018,Z1800,Z1800⟩,⟨Z2618,(R (R Z6070 u70 70) u104 104),Z2618,Z2618⟩⟩,⟨⟨Z566,Z3491,Z7673,Z566⟩,⟨Z1163,(R Z4366 u86 86),Z1163,Z1163⟩,⟨(R Z2141 u34 34),Z5156,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R u101 Z2736 101),Z6870,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R u30 Z688 30),Z3756,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1331,Z4516,Z1331,Z1331⟩,⟨Z2257,(R Z5410 u126 126),Z2257,Z2257⟩,⟨Z2890,(R (R (R Z6999 u34 34) u70 70) u98 98),Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u30 Z3174 30),Z7280,(R u1 Z43 1)⟩,⟨(R u65 Z859 65),Z4124,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1560 27),Z4676,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2458,Z5734,Z2458,Z2458⟩⟩,⟨⟨(R u65 Z434 65),Z3331,(R (R Z7522 u34 34) u98 98),(R u65 Z434 65)⟩,⟨Z1029,Z4268,Z1029,Z1029⟩,⟨Z1837,Z5077,Z1837,Z1837⟩,⟨Z2649,(R (R Z6555 u34 34) u98 98),Z2649,Z2649⟩⟩,⟨⟨Z600,Z3545,(R (R (R Z7744 u34 34) u98 98) u104 104),Z600⟩,⟨Z1189,Z4402,Z1189,Z1189⟩,⟨Z2181,Z5189,Z2181,Z2181⟩,⟨Z2806,(R Z6919 u70 70),Z2806,Z2806⟩⟩,⟨⟨Z726,Z3822,Z726,Z726⟩,⟨(R u91 Z1383 91),(R Z4548 u126 126),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2274,(R Z5443 u86 86),Z2274,Z2274⟩,⟨(R u121 Z2931 121),(R Z7028 u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3258 u123 123),Z7325,(R u65 Z127 65)⟩,⟨Z909,Z4160,Z909,Z909⟩,⟨(R u91 Z1598 91),Z4708,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2516 121),Z5771,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z484,Z3378,Z7573,Z484⟩,⟨(R (R Z1068 u5 5) u53 53),Z4300,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R u101 Z1897 101),(R Z5097 u86 86),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2665,(R (R Z6754 u34 34) u98 98),Z2665,Z2665⟩⟩,⟨⟨Z618,Z3603,(R (R Z7761 u34 34) u98 98),Z618⟩,⟨Z1210,Z4440,Z1210,Z1210⟩,⟨(R Z2219 u123 123),Z5274,(R Z2219 u123 123),(R Z2219 u123 123)⟩,⟨Z2845,(R Z6940 u70 70),Z2845,Z2845⟩⟩,⟨⟨Z759,Z3863,Z759,Z759⟩,⟨(R u27 Z1403 27),Z4580,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2368,(R Z5491 u86 86),Z2368,Z2368⟩,⟨(R u57 Z2952 57),(R (R Z7108 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3275,Z7384,(R u72 Z184 72)⟩,⟨(R u27 Z954 27),(R Z4196 u86 86),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1654 u94 94),(R Z4935 u126 126),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2582,Z5849,Z2582,Z2582⟩⟩,⟨⟨Z511,Z3439,Z7624,Z511⟩,⟨Z1105,(R Z4332 u86 86),Z1105,Z1105⟩,⟨(R u101 Z1998 101),(R Z5125 u126 126),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2687,Z6813,Z2687,Z2687⟩⟩,⟨⟨Z672,Z3691,(R Z7809 u104 104),Z672⟩,⟨(R u72 Z1244 72),Z4474,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2235,Z5372,Z2235,Z2235⟩,⟨Z2868,(R (R (R Z6972 u34 34) u70 70) u98 98),Z2868,Z2868⟩⟩,⟨⟨Z781,Z4052,Z781,Z781⟩,⟨Z1487,Z4612,Z1487,Z1487⟩,⟨Z2414,Z5568,Z2414,Z2414⟩,⟨Z3070,Z7182,Z3070,Z3070⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3077,Z7196,(R u1 Z5 1)⟩,⟨Z793,(R Z4062 u86 86),Z793,Z793⟩,⟨(R Z1498 u94 94),Z4622,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2427,Z5598,Z2427,Z2427⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3280,(R Z7403 u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z973 91),Z4212,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4959 u86 86),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2592 u98 98),Z5854,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z534,Z3460,(R (R Z7646 u34 34) u98 98),Z534⟩,⟨(R u30 Z1110 30),(R Z4342 u86 86),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R (R Z2036 u8 8) u39 39),Z5134,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨Z2692,(R (R Z6841 u34 34) u98 98),Z2692,Z2692⟩⟩,⟨⟨(R u30 Z677 30),Z3708,Z7818,(R u30 Z677 30)⟩,⟨Z1254,Z4488,Z1254,Z1254⟩,⟨Z2240,Z5379,Z2240,Z2240⟩,⟨Z2874,(R Z6977 u70 70),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3105,(R (R Z7253 u34 34) u98 98),(R u65 Z29 65)⟩,⟨Z816,Z4100,Z816,Z816⟩,⟨(R u30 Z1516 30),Z4654,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2444,Z5668,Z2444,Z2444⟩⟩,⟨⟨(R u72 Z396 72),Z3310,(R Z7467 u104 104),(R u72 Z396 72)⟩,⟨Z1012,Z4244,Z1012,Z1012⟩,⟨Z1815,(R Z5058 u86 86),Z1815,Z1815⟩,⟨Z2627,(R (R Z6533 u34 34) u98 98),Z2627,Z2627⟩⟩,⟨⟨Z582,Z3510,(R (R (R Z7733 u34 34) u98 98) u104 104),Z582⟩,⟨Z1173,Z4380,Z1173,Z1173⟩,⟨Z2155,Z5171,Z2155,Z2155⟩,⟨(R u101 Z2746 101),(R (R Z6893 u70 70) u104 104),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z701,Z3763,Z701,Z701⟩,⟨(R Z1356 u94 94),Z4526,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2262,(R Z5419 u86 86),Z2262,Z2262⟩,⟨Z2900,(R (R Z7011 u70 70) u104 104),Z2900,Z2900⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3233,Z7295,(R u1 Z92 1)⟩,⟨Z878,Z4134,Z878,Z878⟩,⟨(R u27 Z1571 27),(R Z4686 u126 126),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2467,(R Z5748 u126 126),Z2467,Z2467⟩⟩,⟨⟨(R u65 Z450 65),Z3341,(R (R Z7527 u34 34) u98 98),(R u65 Z450 65)⟩,⟨Z1036,Z4278,Z1036,Z1036⟩,⟨Z1854,Z5085,Z1854,Z1854⟩,⟨Z2654,(R Z6717 u70 70),Z2654,Z2654⟩⟩,⟨⟨Z606,Z3551,(R (R Z7749 u34 34) u98 98),Z606⟩,⟨Z1196,Z4412,Z1196,Z1196⟩,⟨Z2195,Z5205,Z2195,Z2195⟩,⟨(R (R Z2827 u39 39) u53 53),(R Z6925 u70 70),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z739,Z3828,Z739,Z739⟩,⟨(R u91 Z1390 91),Z4558,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2311 101),(R Z5463 u86 86),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2940 121),(R Z7035 u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3264,(R (R Z7353 u34 34) u98 98),(R Z162 u8 8)⟩,⟨Z925,Z4172,Z925,Z925⟩,⟨(R u30 Z1622 30),Z4718,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2541,Z5776,Z2541,Z2541⟩⟩,⟨⟨Z492,Z3388,(R (R Z7592 u34 34) u98 98),Z492⟩,⟨(R Z1093 u86 86),Z4310,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u101 Z1903 101),Z5103,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2676,Z6766,Z2676,Z2676⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3642,(R (R Z7766 u34 34) u98 98),(R (R Z643 u5 5) u45 45)⟩,⟨(R Z1222 u8 8),Z4452,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2224,Z5307,Z2224,Z2224⟩,⟨Z2856,(R (R (R Z6949 u34 34) u70 70) u98 98),Z2856,Z2856⟩⟩,⟨⟨Z768,Z3875,Z768,Z768⟩,⟨(R u91 Z1424 91),Z4590,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z5503 u86 86),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨(R u121 Z2976 121),(R (R Z7130 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3092,(R Z7207 u104 104),(R u1 Z15 1)⟩,⟨(R Z801 u8 8),Z4074,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u30 Z1504 30),Z4630,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2432,(R Z5606 u126 126),Z2432,Z2432⟩⟩,⟨⟨Z300,Z3284,Z7419,Z300⟩,⟨(R u91 Z982 91),Z4220,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1773,(R (R Z4964 u86 86) u126 126),Z1773,Z1773⟩,⟨Z2597,Z5870,Z2597,Z2597⟩⟩,⟨⟨(R u91 Z550 91),Z3469,(R (R Z7650 u34 34) u98 98),(R u91 Z550 91)⟩,⟨Z1114,(R Z4352 u86 86),Z1114,Z1114⟩,⟨(R u121 Z2102 121),Z5138,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2696,(R (R Z6845 u34 34) u98 98),Z2696,Z2696⟩⟩,⟨⟨(R u30 Z681 30),Z3718,Z7835,(R u30 Z681 30)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4498,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2250,(R Z5401 u126 126),Z2250,Z2250⟩,⟨Z2878,(R (R (R Z6992 u34 34) u70 70) u98 98),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z3142 121),(R Z7266 u104 104),(R u65 Z33 65)⟩,⟨(R u72 Z820 72),Z4108,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u30 Z1520 30),Z4662,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2449,Z5710,Z2449,Z2449⟩⟩,⟨⟨(R (R u72 (R Z403 u70 70) 72) u104 104),(R Z3314 u126 126),Z7477,(R (R u72 (R Z403 u70 70) 72) u104 104)⟩,⟨Z1016,(R Z4254 u86 86),Z1016,Z1016⟩,⟨Z1824,Z5066,Z1824,Z1824⟩,⟨(R Z2641 u123 123),(R (R (R Z6539 u34 34) u98 98) u104 104),(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨Z590,Z3517,(R (R Z7737 u34 34) u98 98),Z590⟩,⟨Z1178,Z4388,Z1178,Z1178⟩,⟨(R Z2164 u98 98),Z5177,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨Z2768,(R (R (R Z6907 u34 34) u70 70) u98 98),Z2768,Z2768⟩⟩,⟨⟨(R Z719 u70 70),Z3778,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u27 Z1365 27),Z4534,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2267,(R Z5428 u86 86),Z2267,Z2267⟩,⟨(R Z2911 u104 104),(R Z7017 u70 70),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3240,Z7303,(R u1 Z103 1)⟩,⟨Z898,Z4146,Z898,Z898⟩,⟨(R u91 Z1585 91),Z4694,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2474,(R Z5752 u126 126),Z2474,Z2474⟩⟩,⟨⟨Z472,Z3355,(R Z7545 u104 104),Z472⟩,⟨Z1041,Z4286,Z1041,Z1041⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5089 u86 86),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2658,Z6731,Z2658,Z2658⟩⟩,⟨⟨Z610,Z3572,(R (R Z7754 u34 34) u98 98),Z610⟩,⟨Z1200,Z4424,Z1200,Z1200⟩,⟨Z2203,(R Z5221 u86 86),Z2203,Z2203⟩,⟨Z2833,(R Z6929 u70 70),Z2833,Z2833⟩⟩,⟨⟨Z751,Z3835,Z751,Z751⟩,⟨(R u27 Z1396 27),Z4566,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2320 101),(R Z5470 u86 86),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R u121 Z2945 121) u123 123),Z7049,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3268,(R (R Z7359 u34 34) u98 98),(R Z166 u8 8)⟩,⟨(R Z932 u86 86),Z4180,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1641,Z4726,Z1641,Z1641⟩,⟨(R Z2564 u34 34),(R Z5784 u126 126),(R Z2564 u34 34),(R Z2564 u34 34)⟩⟩,⟨⟨Z501,Z3417,(R Z7597 u104 104),Z501⟩,⟨Z1098,(R Z4318 u86 86),Z1098,Z1098⟩,⟨(R u38 (R u37 Z1909 37) 38),Z5112,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨Z2680,(R (R Z6783 u34 34) u98 98),Z2680,Z2680⟩⟩,⟨⟨Z660,Z3651,(R Z7797 u104 104),Z660⟩,⟨(R Z1227 u8 8),Z4460,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2228,Z5333,Z2228,Z2228⟩,⟨Z2860,(R Z6959 u70 70),Z2860,Z2860⟩⟩,⟨⟨Z773,Z3882,Z773,Z773⟩,⟨(R u91 Z1428 91),Z4598,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,(R (R Z5508 u86 86) u126 126),Z2392,Z2392⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7148 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3096,Z7221,(R u65 Z21 65)⟩,⟨Z806,Z4084,Z806,Z806⟩,⟨(R u30 Z1508 30),Z4638,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2436,Z5635,Z2436,Z2436⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3295,(R (R Z7446 u34 34) u98 98),(R (R Z326 u5 5) u39 39)⟩,⟨Z999,Z4228,Z999,Z999⟩,⟨(R (R Z1788 u33 33) u39 39),Z5013,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2606,(R (R (R Z6061 u34 34) u70 70) u98 98),Z2606,Z2606⟩⟩,⟨⟨(R u91 Z558 91),Z3475,(R Z7662 u104 104),(R u91 Z558 91)⟩,⟨Z1152,(R Z4360 u86 86),Z1152,Z1152⟩,⟨Z2130,Z5153,Z2130,Z2130⟩,⟨(R u101 Z2729 101),(R Z6861 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u30 Z685 30),Z3752,Z7844,(R u30 Z685 30)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4508 u126 126),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2254,Z5405,Z2254,Z2254⟩,⟨Z2886,(R (R (R Z6996 u34 34) u70 70) u98 98),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z3150 121),(R Z7271 u104 104),(R u1 Z38 1)⟩,⟨Z826,(R Z4116 u126 126),Z826,Z826⟩,⟨(R u27 Z1554 27),Z4670,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2453,(R Z5715 u126 126),Z2453,Z2453⟩⟩,⟨⟨(R u1 Z408 1),Z3320,(R Z7504 u104 104),(R u1 Z408 1)⟩,⟨Z1026,Z4262,Z1026,Z1026⟩,⟨Z1828,Z5072,Z1828,Z1828⟩,⟨(R Z2646 u123 123),(R (R Z6550 u34 34) u98 98),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z595,Z3524,(R (R (R Z7741 u34 34) u98 98) u104 104),Z595⟩,⟨Z1184,Z4396,Z1184,Z1184⟩,⟨(R Z2169 u98 98),Z5184,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u126 126),(R Z6912 u70 70),(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R (R Z2803 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z3789,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u91 Z1379 91),Z4542,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2271,(R Z5437 u86 86),Z2271,Z2271⟩,⟨(R u57 Z2926 57),(R Z7024 u70 70),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3251,(R Z7312 u104 104),(R u65 Z118 65)⟩,⟨Z906,Z4154,Z906,Z906⟩,⟨(R u91 Z1592 91),(R Z4702 u126 126),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2483 u104 104),Z5761,(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨Z481,Z3373,Z7569,Z481⟩,⟨(R (R Z1065 u5 5) u53 53),Z4294,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u101 Z1894 101),(R Z5093 u86 86),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2662,Z6748,Z2662,Z2662⟩⟩,⟨⟨Z614,Z3578,(R (R Z7758 u34 34) u98 98),Z614⟩,⟨Z1205,Z4432,Z1205,Z1205⟩,⟨Z2211,Z5264,Z2211,Z2211⟩,⟨Z2840,(R Z6934 u70 70),Z2840,Z2840⟩⟩,⟨⟨Z755,Z3860,Z755,Z755⟩,⟨(R u27 Z1400 27),Z4574,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2342,(R Z5481 u86 86),Z2342,Z2342⟩,⟨(R u57 Z2949 57),(R (R Z7097 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨Z176,Z3272,(R Z7374 u104 104),Z176⟩,⟨Z936,Z4188,Z936,Z936⟩,⟨Z1651,Z4920,Z1651,Z1651⟩,⟨Z2574,Z5844,Z2574,Z2574⟩⟩,⟨⟨Z508,Z3434,Z7618,Z508⟩,⟨Z1102,(R Z4326 u86 86),Z1102,Z1102⟩,⟨(R u101 Z1995 101),Z5116,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2684,Z6803,Z2684,Z2684⟩⟩,⟨⟨Z669,Z3660,(R Z7803 u104 104),Z669⟩,⟨(R u72 Z1235 72),Z4468,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2232,(R Z5361 u126 126),Z2232,Z2232⟩,⟨Z2865,(R Z6966 u70 70),Z2865,Z2865⟩⟩,⟨⟨Z777,Z3887,Z777,Z777⟩,⟨(R u30 Z1449 30),Z4606,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2406 u39 39) u45 45),Z5539,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3052,Z7173,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3100 u123 123),Z7235,(R u65 Z25 65)⟩,⟨(R u72 Z812 72),Z4092,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u30 Z1512 30),Z4646,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2440,Z5659,Z2440,Z2440⟩⟩,⟨⟨Z352,Z3300,(R (R Z7450 u34 34) u98 98),Z352⟩,⟨Z1003,Z4236,Z1003,Z1003⟩,⟨Z1801,Z5029,Z1801,Z1801⟩,⟨Z2619,(R (R Z6362 u34 34) u98 98),Z2619,Z2619⟩⟩,⟨⟨Z570,Z3493,Z7675,Z570⟩,⟨Z1164,(R Z4368 u86 86),Z1164,Z1164⟩,⟨(R Z2143 u34 34),Z5162,(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R u101 Z2738 101),Z6874,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z689,Z3757,Z689,Z689⟩,⟨Z1347,Z4518,Z1347,Z1347⟩,⟨Z2258,Z5412,Z2258,Z2258⟩,⟨Z2892,(R (R (R Z7000 u34 34) u70 70) u98 98),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u30 Z3178 30),Z7281,(R u65 Z63 65)⟩,⟨(R u65 Z862 65),Z4126,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u27 Z1564 27),Z4678,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2460,Z5735,Z2460,Z2460⟩⟩,⟨⟨(R u65 Z437 65),Z3333,(R (R (R Z7523 u34 34) u98 98) u104 104),(R u65 Z437 65)⟩,⟨Z1031,Z4270,Z1031,Z1031⟩,⟨Z1838,Z5078,Z1838,Z1838⟩,⟨Z2650,(R (R Z6561 u34 34) u98 98),Z2650,Z2650⟩⟩,⟨⟨Z602,Z3546,(R (R (R Z7745 u34 34) u98 98) u104 104),Z602⟩,⟨Z1190,Z4404,Z1190,Z1190⟩,⟨Z2188,(R Z5190 u126 126),Z2188,Z2188⟩,⟨Z2811,(R Z6920 u70 70),Z2811,Z2811⟩⟩,⟨⟨Z728,Z3823,Z728,Z728⟩,⟨(R u91 Z1384 91),Z4550,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2275,(R (R Z5452 u86 86) u126 126),Z2275,Z2275⟩,⟨(R u121 Z2932 121),(R Z7029 u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3259 u123 123),(R (R Z7333 u34 34) u98 98),(R u65 Z129 65)⟩,⟨Z911,Z4162,Z911,Z911⟩,⟨Z1606,Z4710,Z1606,Z1606⟩,⟨(R u121 Z2519 121),(R Z5772 u126 126),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z485,Z3382,Z7574,Z485⟩,⟨Z1083,Z4302,Z1083,Z1083⟩,⟨(R u101 Z1898 101),(R Z5098 u86 86),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2666,(R Z6756 u104 104),Z2666,Z2666⟩⟩,⟨⟨Z621,Z3613,(R (R Z7762 u34 34) u98 98),Z621⟩,⟨Z1212,Z4442,Z1212,Z1212⟩,⟨(R Z2220 u123 123),Z5295,(R Z2220 u123 123),(R Z2220 u123 123)⟩,⟨Z2850,(R Z6942 u70 70),Z2850,Z2850⟩⟩,⟨⟨Z760,Z3864,Z760,Z760⟩,⟨(R u27 Z1404 27),(R Z4582 u126 126),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2376 u102 102) u126 126),(R (R Z5492 u86 86) u126 126),(R (R Z2376 u102 102) u126 126),(R (R Z2376 u102 102) u126 126)⟩,⟨(R u57 Z2954 57),(R Z7110 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3276,Z7387,(R u72 Z185 72)⟩,⟨(R u91 Z964 91),Z4198,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1655 u94 94),Z4942,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2585,(R Z5850 u126 126),Z2585,Z2585⟩⟩,⟨⟨Z512,Z3441,Z7627,Z512⟩,⟨(R u30 Z1106 30),(R Z4334 u86 86),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u101 Z1999 101),Z5128,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2688,Z6815,Z2688,Z2688⟩⟩,⟨⟨Z673,Z3692,(R Z7810 u104 104),Z673⟩,⟨Z1245,Z4476,Z1245,Z1245⟩,⟨Z2236,Z5375,Z2236,Z2236⟩,⟨Z2869,(R Z6973 u70 70),Z2869,Z2869⟩⟩,⟨⟨Z783,Z4054,Z783,Z783⟩,⟨Z1493,(R Z4614 u126 126),Z1493,Z1493⟩,⟨Z2415,Z5583,Z2415,Z2415⟩,⟨Z3073,Z7183,Z3073,Z3073⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3089,Z7197,(R u1 Z6 1)⟩,⟨Z796,(R Z4064 u86 86),Z796,Z796⟩,⟨Z1499,Z4624,Z1499,Z1499⟩,⟨Z2429,Z5599,Z2429,Z2429⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3281,Z7416,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z977 91),Z4214,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4960 u86 86),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2593 u98 98),Z5857,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u91 Z541 91),Z3463,(R (R Z7647 u34 34) u98 98),(R u91 Z541 91)⟩,⟨Z1111,(R Z4344 u86 86),Z1111,Z1111⟩,⟨(R u57 Z2067 57),Z5135,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2693,(R (R Z6842 u34 34) u98 98),Z2693,Z2693⟩⟩,⟨⟨Z678,Z3713,Z7822,Z678⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4490,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2241,(R Z5380 u126 126),Z2241,Z2241⟩,⟨Z2875,(R Z6978 u70 70),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u57 Z3106 57),(R (R Z7254 u34 34) u98 98),(R u65 Z30 65)⟩,⟨(R u72 Z817 72),Z4102,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u30 Z1517 30),Z4656,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2445,(R Z5670 u126 126),Z2445,Z2445⟩⟩,⟨⟨(R u72 (R Z400 u70 70) 72),(R Z3311 u126 126),Z7468,(R u72 (R Z400 u70 70) 72)⟩,⟨Z1013,(R Z4246 u126 126),Z1013,Z1013⟩,⟨Z1817,Z5060,Z1817,Z1817⟩,⟨Z2630,(R (R Z6534 u34 34) u98 98),Z2630,Z2630⟩⟩,⟨⟨Z583,Z3512,(R (R Z7734 u34 34) u98 98),Z583⟩,⟨Z1175,Z4382,Z1175,Z1175⟩,⟨Z2156,Z5174,Z2156,Z2156⟩,⟨Z2753,(R Z6901 u70 70),Z2753,Z2753⟩⟩,⟨⟨Z704,Z3764,Z704,Z704⟩,⟨Z1357,Z4528,Z1357,Z1357⟩,⟨Z2263,(R Z5420 u86 86),Z2263,Z2263⟩,⟨Z2903,(R (R Z7014 u70 70) u104 104),Z2903,Z2903⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3234,(R (R Z7297 u34 34) u98 98),(R u1 Z99 1)⟩,⟨Z883,Z4136,Z883,Z883⟩,⟨(R u27 Z1572 27),(R Z4688 u126 126),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2468,Z5749,Z2468,Z2468⟩⟩,⟨⟨Z455,Z3351,(R (R Z7528 u34 34) u98 98),Z455⟩,⟨Z1037,Z4280,Z1037,Z1037⟩,⟨Z1864,(R Z5086 u126 126),Z1864,Z1864⟩,⟨Z2655,(R Z6719 u70 70),Z2655,Z2655⟩⟩,⟨⟨Z607,Z3563,(R (R Z7750 u34 34) u98 98),Z607⟩,⟨Z1197,(R Z4414 u126 126),Z1197,Z1197⟩,⟨Z2197,(R Z5214 u86 86),Z2197,Z2197⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z6926 u70 70),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z746,Z3829,Z746,Z746⟩,⟨(R (R u91 Z1393 91) u123 123),Z4560,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u101 Z2313 101),(R Z5465 u86 86),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2941 121),Z7037,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3265,(R (R (R Z7354 u34 34) u98 98) u104 104),(R Z163 u8 8)⟩,⟨Z929,Z4174,Z929,Z929⟩,⟨Z1626,Z4720,Z1626,Z1626⟩,⟨Z2554,Z5779,Z2554,Z2554⟩⟩,⟨⟨Z497,Z3390,(R (R Z7593 u34 34) u98 98),Z497⟩,⟨Z1094,Z4312,Z1094,Z1094⟩,⟨(R (R u101 Z1904 101) u102 102),Z5104,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2677,(R (R Z6769 u34 34) u98 98),Z2677,Z2677⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3645,(R (R Z7767 u34 34) u98 98),(R (R Z644 u5 5) u45 45)⟩,⟨(R Z1224 u8 8),Z4454,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2225,Z5309,Z2225,Z2225⟩,⟨Z2857,(R (R Z6951 u70 70) u104 104),Z2857,Z2857⟩⟩,⟨⟨Z770,Z3876,Z770,Z770⟩,⟨(R u91 Z1425 91),Z4592,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2382,(R Z5505 u86 86),Z2382,Z2382⟩,⟨(R u121 Z2980 121),(R (R Z7133 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3093,Z7209,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R Z802 u8 8),Z4078,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u30 Z1505 30),Z4632,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2433,Z5613,Z2433,Z2433⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3285,(R (R Z7424 u34 34) u98 98),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z985,Z4222,Z985,Z985⟩,⟨Z1774,Z4988,Z1774,Z1774⟩,⟨Z2600,(R Z5871 u126 126),Z2600,Z2600⟩⟩,⟨⟨(R u91 Z554 91),Z3470,(R (R Z7651 u34 34) u98 98),(R u91 Z554 91)⟩,⟨(R u30 Z1115 30),(R Z4354 u86 86),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u121 Z2106 121),Z5140,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2697,(R (R Z6846 u34 34) u98 98),Z2697,Z2697⟩⟩,⟨⟨Z682,Z3721,Z7836,Z682⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4502,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2251,Z5402,Z2251,Z2251⟩,⟨Z2879,(R (R (R (R Z6993 u34 34) u70 70) u98 98) u104 104),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u121 Z3143 121),(R Z7267 u104 104),(R u65 Z34 65)⟩,⟨(R u72 Z821 72),Z4110,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u30 Z1521 30),Z4664,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2450,Z5711,Z2450,Z2450⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z3315,(R (R Z7491 u34 34) u98 98),(R (R u72 Z404 72) u104 104)⟩,⟨Z1018,(R Z4256 u86 86),Z1018,Z1018⟩,⟨Z1825,Z5069,Z1825,Z1825⟩,⟨(R Z2642 u123 123),(R (R Z6542 u34 34) u98 98),(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨Z591,Z3519,(R (R Z7738 u34 34) u98 98),Z591⟩,⟨Z1180,Z4390,Z1180,Z1180⟩,⟨(R Z2165 u98 98),Z5180,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨Z2771,(R Z6908 u70 70),Z2771,Z2771⟩⟩,⟨⟨(R Z720 u94 94),Z3780,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u27 Z1372 27),Z4536,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2268,(R Z5431 u86 86),Z2268,Z2268⟩,⟨(R u57 Z2916 57),(R Z7021 u70 70),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3241,Z7304,(R u65 Z115 65)⟩,⟨Z901,Z4148,Z901,Z901⟩,⟨(R u91 Z1586 91),Z4696,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2477,Z5754,Z2477,Z2477⟩⟩,⟨⟨Z475,Z3357,Z7553,Z475⟩,⟨Z1042,Z4288,Z1042,Z1042⟩,⟨(R Z1868 u98 98),(R Z5090 u86 86),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2659,(R (R Z6738 u34 34) u98 98),Z2659,Z2659⟩⟩,⟨⟨Z611,Z3574,(R (R Z7755 u34 34) u98 98),Z611⟩,⟨Z1201,Z4426,Z1201,Z1201⟩,⟨Z2205,Z5240,Z2205,Z2205⟩,⟨Z2834,(R Z6930 u70 70),Z2834,Z2834⟩⟩,⟨⟨Z752,Z3854,Z752,Z752⟩,⟨(R u27 Z1397 27),Z4568,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2322 101),(R (R Z5471 u86 86) u126 126),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2946,Z7076,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3269,(R Z7362 u104 104),(R Z167 u8 8)⟩,⟨Z933,(R Z4182 u126 126),Z933,Z933⟩,⟨Z1642,Z4728,Z1642,Z1642⟩,⟨(R Z2567 u34 34),Z5785,(R Z2567 u34 34),(R Z2567 u34 34)⟩⟩,⟨⟨Z504,Z3425,(R Z7606 u104 104),Z504⟩,⟨Z1099,(R Z4320 u86 86),Z1099,Z1099⟩,⟨(R u38 (R u37 Z1913 37) 38),(R Z5113 u126 126),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2681,Z6793,Z2681,Z2681⟩⟩,⟨⟨Z665,Z3654,(R Z7798 u104 104),Z665⟩,⟨Z1232,(R Z4462 u126 126),Z1232,Z1232⟩,⟨Z2229,Z5358,Z2229,Z2229⟩,⟨Z2862,(R (R (R Z6961 u34 34) u70 70) u98 98),Z2862,Z2862⟩⟩,⟨⟨Z774,Z3883,Z774,Z774⟩,⟨(R u91 Z1429 91),Z4600,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2401,Z5528,Z2401,Z2401⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7149 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3097,(R (R Z7228 u34 34) u98 98),(R u65 Z22 65)⟩,⟨(R u72 Z808 72),Z4086,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u30 Z1509 30),Z4640,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2437,(R Z5636 u126 126),Z2437,Z2437⟩⟩,⟨⟨(R u72 Z334 72),Z3296,(R (R Z7447 u34 34) u98 98),(R u72 Z334 72)⟩,⟨Z1000,Z4230,Z1000,Z1000⟩,⟨Z1797,Z5014,Z1797,Z1797⟩,⟨Z2613,(R (R (R Z6062 u34 34) u70 70) u98 98),Z2613,Z2613⟩⟩,⟨⟨Z560,Z3488,(R Z7663 u104 104),Z560⟩,⟨Z1155,(R (R Z4362 u86 86) u126 126),Z1155,Z1155⟩,⟨(R Z2138 u34 34),Z5154,(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R u101 Z2732 101),(R Z6862 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z686,Z3754,Z7849,Z686⟩,⟨Z1307,Z4510,Z1307,Z1307⟩,⟨Z2255,Z5408,Z2255,Z2255⟩,⟨Z2887,(R (R (R Z6997 u34 34) u70 70) u98 98),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3155 u126 126),Z7278,(R u1 Z40 1)⟩,⟨Z830,Z4118,Z830,Z830⟩,⟨(R u27 Z1558 27),Z4672,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2454,Z5716,Z2454,Z2454⟩⟩,⟨⟨(R u1 Z411 1),Z3321,Z7508,(R u1 Z411 1)⟩,⟨Z1027,Z4264,Z1027,Z1027⟩,⟨Z1835,(R Z5073 u86 86),Z1835,Z1835⟩,⟨Z2647,(R (R Z6553 u34 34) u98 98),Z2647,Z2647⟩⟩,⟨⟨Z596,Z3525,(R (R (R Z7742 u34 34) u98 98) u104 104),Z596⟩,⟨Z1186,Z4398,Z1186,Z1186⟩,⟨Z2170,Z5187,Z2170,Z2170⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),(R Z6913 u70 70),(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z724,Z3818,Z724,Z724⟩,⟨(R u91 Z1380 91),Z4544,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2272,(R Z5439 u86 86),Z2272,Z2272⟩,⟨(R u57 Z2927 57),(R Z7026 u70 70),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3252,Z7317,(R u65 Z125 65)⟩,⟨Z907,Z4156,Z907,Z907⟩,⟨(R u91 Z1596 91),(R Z4704 u126 126),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2486 u104 104),Z5765,(R Z2486 u104 104),(R Z2486 u104 104)⟩⟩,⟨⟨Z482,Z3375,(R Z7570 u104 104),Z482⟩,⟨(R (R Z1066 u5 5) u53 53),Z4296,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u101 Z1895 101),(R Z5095 u86 86),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2663,Z6749,Z2663,Z2663⟩⟩,⟨⟨Z616,Z3579,(R (R Z7759 u34 34) u98 98),Z616⟩,⟨Z1206,Z4434,Z1206,Z1206⟩,⟨Z2214,Z5265,Z2214,Z2214⟩,⟨Z2841,(R (R (R Z6936 u34 34) u70 70) u98 98),Z2841,Z2841⟩⟩,⟨⟨Z757,Z3861,Z757,Z757⟩,⟨(R u27 Z1401 27),Z4576,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2345,(R Z5487 u86 86),Z2345,Z2345⟩,⟨(R u57 Z2950 57),(R Z7099 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨Z181,Z3273,(R Z7376 u104 104),Z181⟩,⟨(R u27 Z941 27),Z4190,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1652,Z4930,Z1652,Z1652⟩,⟨Z2578,Z5847,Z2578,Z2578⟩⟩,⟨⟨Z509,Z3436,Z7619,Z509⟩,⟨(R u30 Z1103 30),(R Z4328 u86 86),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u101 Z1996 101),Z5117,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2685,(R (R Z6808 u34 34) u98 98),Z2685,Z2685⟩⟩,⟨⟨Z670,Z3689,(R Z7807 u104 104),Z670⟩,⟨Z1236,Z4470,Z1236,Z1236⟩,⟨Z2233,Z5366,Z2233,Z2233⟩,⟨Z2866,(R Z6967 u70 70),Z2866,Z2866⟩⟩,⟨⟨Z778,Z3891,Z778,Z778⟩,⟨(R u30 Z1455 30),Z4608,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2407 u39 39),Z5548,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3063,(R (R Z7178 u34 34) u98 98),Z3063,Z3063⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3101 u123 123),(R (R (R Z7249 u34 34) u98 98) u104 104),(R u65 Z26 65)⟩,⟨Z813,Z4094,Z813,Z813⟩,⟨(R u30 Z1513 30),Z4648,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2441,Z5660,Z2441,Z2441⟩⟩,⟨⟨(R u72 Z384 72),Z3307,(R (R Z7451 u34 34) u98 98),(R u72 Z384 72)⟩,⟨Z1005,Z4238,Z1005,Z1005⟩,⟨Z1811,Z5033,Z1811,Z1811⟩,⟨Z2621,(R Z6370 u104 104),Z2621,Z2621⟩⟩,⟨⟨Z576,Z3495,Z7679,Z576⟩,⟨Z1167,Z4372,Z1167,Z1167⟩,⟨Z2144,(R Z5163 u126 126),Z2144,Z2144⟩,⟨(R u101 Z2740 101),(R Z6889 u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u30 Z690 30),Z3758,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1353,Z4520,Z1353,Z1353⟩,⟨Z2259,(R Z5413 u126 126),Z2259,Z2259⟩,⟨Z2894,(R (R Z7001 u70 70) u104 104),Z2894,Z2894⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3179,Z7283,(R u65 Z64 65)⟩,⟨(R u65 Z866 65),Z4128,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),Z4680,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2462,(R Z5736 u126 126),Z2462,Z2462⟩⟩,⟨⟨(R u65 Z441 65),Z3335,(R (R Z7524 u34 34) u98 98),(R u65 Z441 65)⟩,⟨Z1033,Z4272,Z1033,Z1033⟩,⟨(R Z1844 u34 34),Z5082,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2651,(R Z6570 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z603,Z3547,(R (R (R Z7746 u34 34) u98 98) u104 104),Z603⟩,⟨Z1193,Z4406,Z1193,Z1193⟩,⟨Z2191,Z5191,Z2191,Z2191⟩,⟨Z2813,(R (R (R Z6922 u34 34) u70 70) u98 98),Z2813,Z2813⟩⟩,⟨⟨Z731,Z3824,Z731,Z731⟩,⟨(R u91 Z1385 91),Z4552,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2304 101),(R Z5457 u86 86),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2933 121),(R Z7030 u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3260 u123 123),(R Z7335 u104 104),(R u65 Z130 65)⟩,⟨Z913,Z4164,Z913,Z913⟩,⟨Z1614,Z4712,Z1614,Z1614⟩,⟨(R u121 Z2525 121),Z5773,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z488,Z3384,Z7575,Z488⟩,⟨(R Z1089 u86 86),Z4304,(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨(R u101 Z1899 101),(R Z5099 u86 86),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2667,Z6758,Z2667,Z2667⟩⟩,⟨⟨(R Z639 u5 5),Z3618,(R (R Z7763 u34 34) u98 98),(R Z639 u5 5)⟩,⟨Z1214,Z4446,Z1214,Z1214⟩,⟨(R Z2221 u123 123),(R Z5296 u126 126),(R Z2221 u123 123),(R Z2221 u123 123)⟩,⟨Z2853,(R Z6943 u70 70),Z2853,Z2853⟩⟩,⟨⟨Z761,Z3866,Z761,Z761⟩,⟨(R u91 Z1421 91),(R Z4584 u126 126),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2377 u102 102),(R Z5493 u86 86),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 Z2956 57),Z7115,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3277,Z7390,(R u72 Z186 72)⟩,⟨(R u91 Z967 91),Z4204,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1656 u94 94),Z4945,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2588 u98 98),Z5851,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u27 Z518 27),Z3443,(R (R Z7643 u34 34) u98 98),(R u27 Z518 27)⟩,⟨Z1107,(R Z4336 u86 86),Z1107,Z1107⟩,⟨(R u101 Z2000 101),Z5129,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2689,(R (R Z6819 u34 34) u98 98),Z2689,Z2689⟩⟩,⟨⟨(R u30 Z674 30),Z3694,(R Z7811 u104 104),(R u30 Z674 30)⟩,⟨(R u72 Z1246 72),Z4478,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2237,Z5376,Z2237,Z2237⟩,⟨Z2871,(R (R Z6974 u70 70) u104 104),Z2871,Z2871⟩⟩,⟨⟨Z784,Z4056,Z784,Z784⟩,⟨(R Z1494 u94 94),(R Z4616 u126 126),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2418,Z5587,Z2418,Z2418⟩,⟨Z3074,Z7184,Z3074,Z3074⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3090,Z7198,(R u1 Z9 1)⟩,⟨(R Z798 u8 8),Z4066,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u30 Z1501 30),Z4626,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2430,Z5601,Z2430,Z2430⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3282,Z7417,(R u101 (R u65 Z239 65) 101)⟩,⟨(R u91 Z979 91),Z4216,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4962 u86 86),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2594,Z5863,Z2594,Z2594⟩⟩,⟨⟨(R u91 Z544 91),Z3465,(R (R Z7648 u34 34) u98 98),(R u91 Z544 91)⟩,⟨(R u30 Z1112 30),(R Z4346 u86 86),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u121 Z2093 121),(R Z5136 u126 126),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2694,(R (R Z6843 u34 34) u98 98),Z2694,Z2694⟩⟩,⟨⟨(R u30 Z679 30),Z3715,Z7826,(R u30 Z679 30)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4492,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2242,Z5399,Z2242,Z2242⟩,⟨Z2876,(R Z6979 u70 70),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z3112 57),(R Z7257 u104 104),(R u65 Z31 65)⟩,⟨(R u72 Z818 72),Z4104,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u30 Z1518 30),Z4658,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2446,(R Z5696 u126 126),Z2446,Z2446⟩⟩,⟨⟨(R (R u72 (R Z401 u70 70) 72) u104 104),(R Z3312 u126 126),Z7475,(R (R u72 (R Z401 u70 70) 72) u104 104)⟩,⟨Z1014,Z4250,Z1014,Z1014⟩,⟨Z1818,Z5061,Z1818,Z1818⟩,⟨Z2632,(R (R (R Z6537 u34 34) u98 98) u104 104),Z2632,Z2632⟩⟩,⟨⟨Z588,Z3514,(R (R Z7735 u34 34) u98 98),Z588⟩,⟨Z1176,Z4384,Z1176,Z1176⟩,⟨Z2159,Z5175,Z2159,Z2159⟩,⟨Z2764,(R Z6902 u70 70),Z2764,Z2764⟩⟩,⟨⟨Z710,Z3775,Z710,Z710⟩,⟨(R Z1358 u94 94),Z4530,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2265,(R Z5424 u86 86),Z2265,Z2265⟩,⟨(R Z2908 u104 104),(R (R Z7015 u70 70) u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3236,Z7301,(R u1 Z100 1)⟩,⟨Z894,Z4142,Z894,Z894⟩,⟨(R u91 Z1580 91),Z4690,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2471,(R Z5750 u126 126),Z2471,Z2471⟩⟩,⟨⟨Z459,Z3352,(R Z7539 u104 104),Z459⟩,⟨Z1038,Z4282,Z1038,Z1038⟩,⟨(R (R Z1865 u98 98) u104 104),Z5087,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2656,(R (R (R Z6721 u34 34) u70 70) u98 98),Z2656,Z2656⟩⟩,⟨⟨Z608,Z3564,(R (R Z7751 u34 34) u98 98),Z608⟩,⟨Z1198,(R Z4416 u126 126),Z1198,Z1198⟩,⟨Z2198,(R Z5215 u86 86),Z2198,Z2198⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z6927 u70 70),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z747,Z3830,Z747,Z747⟩,⟨Z1394,Z4562,Z1394,Z1394⟩,⟨(R u101 Z2316 101),(R Z5466 u86 86),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2942 121),Z7038,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3266,(R (R Z7356 u34 34) u98 98),(R Z164 u8 8)⟩,⟨(R Z930 u86 86),Z4176,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1631,(R Z4722 u126 126),Z1631,Z1631⟩,⟨(R Z2562 u34 34),Z5780,(R Z2562 u34 34),(R Z2562 u34 34)⟩⟩,⟨⟨Z498,Z3413,(R (R Z7594 u34 34) u98 98),Z498⟩,⟨Z1096,(R Z4314 u86 86),Z1096,Z1096⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5105,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2678,(R Z6771 u104 104),Z2678,Z2678⟩⟩,⟨⟨Z647,Z3647,(R Z7770 u104 104),Z647⟩,⟨(R Z1225 u8 8),Z4456,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2226,(R Z5317 u86 86),Z2226,Z2226⟩,⟨Z2858,(R Z6955 u70 70),Z2858,Z2858⟩⟩,⟨⟨Z771,Z3880,Z771,Z771⟩,⟨(R u91 Z1426 91),Z4594,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2388,(R (R Z5506 u86 86) u126 126),Z2388,Z2388⟩,⟨(R u121 Z2981 121),(R (R Z7134 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3094,Z7211,(R u65 Z19 65)⟩,⟨(R Z803 u8 8),Z4080,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u30 Z1506 30),Z4634,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2434,(R Z5615 u126 126),Z2434,Z2434⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3288,(R (R Z7444 u34 34) u98 98),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z989,Z4224,Z989,Z989⟩,⟨(R (R Z1786 u33 33) u39 39),Z5005,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2601,(R Z5872 u126 126),Z2601,Z2601⟩⟩,⟨⟨(R u91 Z555 91),Z3471,(R Z7652 u104 104),(R u91 Z555 91)⟩,⟨Z1148,(R Z4356 u86 86),Z1148,Z1148⟩,⟨Z2112,Z5151,Z2112,Z2112⟩,⟨Z2698,Z6852,Z2698,Z2698⟩⟩,⟨⟨(R u30 Z683 30),Z3722,Z7839,(R u30 Z683 30)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4504,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2252,Z5403,Z2252,Z2252⟩,⟨Z2881,(R (R (R Z6994 u34 34) u70 70) u98 98),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 Z3144 121),(R Z7268 u104 104),(R u1 Z36 1)⟩,⟨Z822,Z4112,Z822,Z822⟩,⟨(R u30 Z1526 30),(R Z4666 u126 126),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2451,Z5713,Z2451,Z2451⟩⟩,⟨⟨(R (R u72 (R Z405 u70 70) 72) u104 104),(R Z3316 u126 126),(R Z7493 u104 104),(R (R u72 (R Z405 u70 70) 72) u104 104)⟩,⟨Z1022,Z4258,Z1022,Z1022⟩,⟨Z1826,Z5070,Z1826,Z1826⟩,⟨(R Z2644 u123 123),(R (R Z6545 u34 34) u98 98),(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨Z592,Z3521,(R (R Z7739 u34 34) u98 98),Z592⟩,⟨Z1181,Z4392,Z1181,Z1181⟩,⟨(R Z2167 u98 98),(R Z5181 u126 126),(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R (R Z2800 u102 102) u126 126),(R (R Z6909 u70 70) u104 104),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z3784,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u27 Z1377 27),Z4538,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2269,(R Z5432 u86 86),Z2269,Z2269⟩,⟨(R u57 Z2917 57),(R Z7022 u70 70),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3245,Z7305,(R u65 Z116 65)⟩,⟨Z904,Z4150,Z904,Z904⟩,⟨(R u91 Z1590 91),Z4698,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2480,Z5757,Z2480,Z2480⟩⟩,⟨⟨Z478,Z3359,Z7558,Z478⟩,⟨Z1044,Z4290,Z1044,Z1044⟩,⟨(R Z1869 u104 104),(R Z5091 u86 86),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2660,(R Z6740 u104 104),Z2660,Z2660⟩⟩,⟨⟨Z612,Z3575,(R (R Z7756 u34 34) u98 98),Z612⟩,⟨Z1202,Z4428,Z1202,Z1202⟩,⟨Z2207,Z5244,Z2207,Z2207⟩,⟨Z2837,(R Z6931 u70 70),Z2837,Z2837⟩⟩,⟨⟨Z753,Z3858,Z753,Z753⟩,⟨(R u27 Z1398 27),Z4570,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2329,(R Z5474 u86 86),Z2329,Z2329⟩,⟨(R u57 Z2947 57),Z7083,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3270,(R Z7371 u104 104),(R u72 Z172 72)⟩,⟨(R Z934 u86 86),(R Z4184 u126 126),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1649,(R Z4730 u126 126),Z1649,Z1649⟩,⟨Z2568,Z5798,Z2568,Z2568⟩⟩,⟨⟨Z506,Z3432,(R Z7607 u104 104),Z506⟩,⟨(R u30 Z1100 30),(R Z4322 u86 86),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u38 (R u37 Z1914 37) 38),Z5114,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨Z2682,(R (R Z6796 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨Z666,Z3656,(R Z7799 u104 104),Z666⟩,⟨(R u72 Z1233 72),(R Z4464 u126 126),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2230,Z5359,Z2230,Z2230⟩,⟨Z2863,(R Z6962 u70 70),Z2863,Z2863⟩⟩,⟨⟨Z775,Z3884,Z775,Z775⟩,⟨(R u91 Z1430 91),Z4602,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2403 u39 39) u45 45),Z5535,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7154,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3098,(R Z7230 u104 104),(R u65 Z23 65)⟩,⟨Z809,Z4088,Z809,Z809⟩,⟨(R u30 Z1510 30),(R Z4642 u126 126),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2438,Z5647,Z2438,Z2438⟩⟩,⟨⟨(R u72 Z335 72),Z3297,(R (R Z7448 u34 34) u98 98),(R u72 Z335 72)⟩,⟨Z1001,Z4232,Z1001,Z1001⟩,⟨Z1799,Z5017,Z1799,Z1799⟩,⟨Z2616,(R (R (R Z6063 u34 34) u70 70) u98 98),Z2616,Z2616⟩⟩,⟨⟨Z565,Z3489,(R Z7664 u104 104),Z565⟩,⟨Z1158,(R (R Z4364 u86 86) u126 126),Z1158,Z1158⟩,⟨Z2140,(R Z5155 u126 126),Z2140,Z2140⟩,⟨(R u101 Z2734 101),Z6869,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u30 Z687 30),Z3755,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1324 30),Z4514,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2256,Z5409,Z2256,Z2256⟩,⟨Z2889,(R (R (R Z6998 u34 34) u70 70) u98 98),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u30 Z3173 30),Z7279,(R u1 Z41 1)⟩,⟨(R u1 Z836 1),Z4120,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1559 27),Z4674,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2455,Z5724,Z2455,Z2455⟩⟩,⟨⟨(R u1 Z415 1),Z3326,Z7509,(R u1 Z415 1)⟩,⟨Z1028,Z4266,Z1028,Z1028⟩,⟨Z1836,Z5076,Z1836,Z1836⟩,⟨Z2648,(R (R Z6554 u34 34) u98 98),Z2648,Z2648⟩⟩,⟨⟨Z598,Z3539,(R (R (R Z7743 u34 34) u98 98) u104 104),Z598⟩,⟨Z1188,Z4400,Z1188,Z1188⟩,⟨Z2175,(R Z5188 u126 126),Z2175,Z2175⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),(R Z6917 u70 70),(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z725,Z3820,Z725,Z725⟩,⟨(R u91 Z1381 91),(R Z4546 u126 126),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2273,(R (R Z5441 u86 86) u126 126),Z2273,Z2273⟩,⟨(R u57 Z2929 57),(R Z7027 u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3257,(R Z7324 u104 104),(R u65 Z126 65)⟩,⟨Z908,Z4158,Z908,Z908⟩,⟨(R u91 Z1597 91),Z4706,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2490 57),Z5770,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z483,Z3376,Z7572,Z483⟩,⟨(R (R Z1067 u5 5) u53 53),Z4298,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u101 Z1896 101),(R Z5096 u86 86),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2664,Z6750,Z2664,Z2664⟩⟩,⟨⟨Z617,Z3598,(R (R Z7760 u34 34) u98 98),Z617⟩,⟨Z1208,Z4438,Z1208,Z1208⟩,⟨(R Z2217 u123 123),Z5270,(R Z2217 u123 123),(R Z2217 u123 123)⟩,⟨Z2842,(R (R Z6938 u70 70) u104 104),Z2842,Z2842⟩⟩,⟨⟨Z758,Z3862,Z758,Z758⟩,⟨(R u27 Z1402 27),Z4578,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2348,(R Z5490 u86 86),Z2348,Z2348⟩,⟨(R u57 Z2951 57),Z7100,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨Z182,Z3274,Z7383,Z182⟩,⟨(R u27 Z945 27),Z4192,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1653 u94 94),Z4934,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2580,(R Z5848 u126 126),Z2580,Z2580⟩⟩,⟨⟨Z510,Z3437,Z7623,Z510⟩,⟨(R u30 Z1104 30),(R Z4330 u86 86),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u101 Z1997 101),Z5120,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2686,(R Z6810 u104 104),Z2686,Z2686⟩⟩,⟨⟨Z671,Z3690,(R Z7808 u104 104),Z671⟩,⟨(R u72 Z1237 72),Z4472,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2234,Z5370,Z2234,Z2234⟩,⟨Z2867,(R Z6970 u70 70),Z2867,Z2867⟩⟩,⟨⟨Z780,Z4050,Z780,Z780⟩,⟨Z1461,Z4610,Z1461,Z1461⟩,⟨(R (R Z2408 u39 39) u45 45),Z5550,(R (R Z2408 u39 39) u45 45),(R (R Z2408 u39 39) u45 45)⟩,⟨Z3069,(R Z7180 u104 104),Z3069,Z3069⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3102 u123 123),(R (R Z7250 u34 34) u98 98),(R u65 Z27 65)⟩,⟨(R u72 Z814 72),Z4096,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u30 Z1514 30),Z4650,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2442,(R Z5661 u126 126),Z2442,Z2442⟩⟩,⟨⟨(R u72 Z385 72),Z3308,(R Z7463 u104 104),(R u72 Z385 72)⟩,⟨Z1008,Z4240,Z1008,Z1008⟩,⟨Z1813,Z5039,Z1813,Z1813⟩,⟨Z2623,Z6390,Z2623,Z2623⟩⟩,⟨⟨Z578,Z3508,Z7682,Z578⟩,⟨Z1169,Z4374,Z1169,Z1169⟩,⟨Z2147,Z5165,Z2147,Z2147⟩,⟨(R u101 Z2742 101),(R (R (R Z6891 u34 34) u70 70) u98 98),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R u30 Z691 30),Z3760,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R Z1354 u94 94),Z4522,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2260,(R Z5415 u126 126),Z2260,Z2260⟩,⟨Z2896,(R Z7003 u70 70),Z2896,Z2896⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3211,Z7287,(R u65 Z69 65)⟩,⟨(R u65 Z868 65),(R Z4130 u86 86),(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u27 Z1566 27),Z4682,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2464,Z5737,Z2464,Z2464⟩⟩,⟨⟨(R u65 Z443 65),Z3337,(R (R Z7525 u34 34) u98 98),(R u65 Z443 65)⟩,⟨Z1034,Z4274,Z1034,Z1034⟩,⟨Z1852,Z5083,Z1852,Z1852⟩,⟨Z2652,(R Z6714 u70 70),Z2652,Z2652⟩⟩,⟨⟨Z604,Z3548,(R (R (R Z7747 u34 34) u98 98) u104 104),Z604⟩,⟨Z1194,Z4408,Z1194,Z1194⟩,⟨Z2193,(R Z5192 u126 126),Z2193,Z2193⟩,⟨Z2815,(R Z6923 u70 70),Z2815,Z2815⟩⟩,⟨⟨Z733,Z3825,Z733,Z733⟩,⟨(R u91 Z1387 91),Z4554,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2307 101),(R Z5461 u86 86),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2934 121),(R Z7033 u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨Z141,(R Z3262 u123 123),Z7337,Z141⟩,⟨Z918,Z4168,Z918,Z918⟩,⟨(R u30 Z1620 30),(R Z4714 u126 126),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u121 Z2529 121),Z5774,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z489,Z3385,(R (R Z7588 u34 34) u98 98),Z489⟩,⟨(R Z1091 u86 86),(R Z4306 u126 126),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u101 Z1901 101),(R (R Z5100 u86 86) u126 126),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2674,Z6759,Z2674,Z2674⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3619,(R (R Z7764 u34 34) u98 98),(R (R Z640 u5 5) u45 45)⟩,⟨Z1216,Z4448,Z1216,Z1216⟩,⟨(R Z2222 u123 123),Z5297,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z2854,(R Z6944 u70 70),Z2854,Z2854⟩⟩,⟨⟨Z764,Z3868,Z764,Z764⟩,⟨(R u91 Z1422 91),Z4586,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2379 u102 102) u126 126),(R Z5495 u86 86),(R (R Z2379 u102 102) u126 126),(R (R Z2379 u102 102) u126 126)⟩,⟨(R u121 Z2974 121),(R (R Z7128 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨Z187,Z3278,Z7392,Z187⟩,⟨(R u91 Z970 91),Z4206,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1657,(R Z4953 u86 86),Z1657,Z1657⟩,⟨(R Z2590 u98 98),(R Z5852 u126 126),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u27 Z522 27),Z3446,(R (R (R Z7644 u34 34) u98 98) u104 104),(R u27 Z522 27)⟩,⟨Z1108,(R Z4338 u86 86),Z1108,Z1108⟩,⟨(R Z2009 u104 104),Z5131,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2690,(R (R Z6839 u34 34) u98 98),Z2690,Z2690⟩⟩,⟨⟨Z675,Z3696,(R Z7812 u104 104),Z675⟩,⟨(R u72 Z1247 72),Z4482,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2238,Z5377,Z2238,Z2238⟩,⟨Z2872,(R Z6975 u70 70),Z2872,Z2872⟩⟩,⟨⟨Z789,Z4058,Z789,Z789⟩,⟨(R Z1495 u94 94),Z4618,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2420,Z5588,Z2420,Z2420⟩,⟨Z3075,(R (R Z7192 u34 34) u98 98),Z3075,Z3075⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32287 ok32287)
