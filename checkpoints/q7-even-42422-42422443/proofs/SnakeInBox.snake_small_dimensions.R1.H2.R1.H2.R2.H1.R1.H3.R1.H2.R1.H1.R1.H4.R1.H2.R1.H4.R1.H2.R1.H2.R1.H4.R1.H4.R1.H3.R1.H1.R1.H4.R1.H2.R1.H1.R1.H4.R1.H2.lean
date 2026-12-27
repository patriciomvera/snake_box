import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s26791 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375401) (lf 155653) (lf 155653)) (node (lf 25841409253391) (lf 1026938375871692886) (lf 25841409253391) (lf 25841409253391)) (node (lf 1810637) (lf 693632410759413774) (lf 1810637) (lf 1810637)) (node (lf 68726792429613) (lf 8707755018878469062716) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10403111059) (lf 3408215) (lf 10403111059) (lf 10403111059)) (node (lf 2023615) (lf 8855247890182446678046) (lf 2023615) (lf 2023615)) (node (lf 12618104422856248672278) (lf 9445732842930482954254) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007267) (lf 9445723872015111913552) (lf 2007267) (lf 2007267))) (node (node (lf 4093878293) (lf 107215269134347) (lf 4093878293) (lf 4093878293)) (node (lf 106115557138605) (lf 9150593969139103825978) (lf 106115557138605) (lf 106115557138605)) (node (lf 105181121517887267174711324) (lf 1062934181702877210) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 16846250171)) (node (node (lf 125905424130211) (lf 1116999921515298860) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630687899719) (lf 1112503469786923068) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474425541) (lf 8781587017975575740452) (lf 128108474425541) (lf 128108474425541)) (lf 70926889590849))) (node (node (node (lf 2483200005) (lf 3473717) (lf 2483200005) (lf 2483200005)) (node (lf 16174669993) (lf 1117019164512288870) (lf 16174669993) (lf 16174669993)) (node (lf 14027448463) (lf 8191093037137563779086) (lf 14027448463) (lf 14027448463)) (node (lf 69826572574823) (lf 1071984267280367676) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136348821) (lf 3490145) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622761) (lf 9298167906335885885470) (lf 12416622761) (lf 12416622761)) (node (lf 14430052505) (lf 9445471637450629873684) (lf 14430052505) (lf 14430052505)) (node (lf 8121131093) (lf 1153049062720667740) (lf 8121131093) (lf 8121131093))) (node (node (lf 2080595983) (lf 878288799225069596) (lf 2080595983) (lf 2080595983)) (node (lf 8523358271) (lf 738668412200583182) (lf 8523358271) (lf 8523358271)) (node (lf 69825364418591) (lf 8117504225823265783834) (lf 69825364418591) (lf 69825364418591)) (lf 139105067180221)) (node (node (lf 11745435815) (lf 900827139937992756) (lf 11745435815) (lf 11745435815)) (node (lf 14027399367) (lf 127556503625796) (lf 14027399367) (lf 14027399367)) (node (lf 131407277777063) (lf 891816085010481194) (lf 131407277777063) (lf 131407277777063)) (lf 141304224751809))) (node (node (node (lf 11275534470) (lf 3350935) (lf 11275534470) (lf 11275534470)) (node (lf 1466515) (lf 9371810764144247308312) (lf 1466515) (lf 1466515)) (node (lf 1008921229322191048) (lf 7305757407988951777294) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1974385) (lf 9445669822222513602628) (lf 1974385) (lf 1974385))) (node (node (lf 3825410069) (lf 3309933) (lf 3825410069) (lf 3825410069)) (node (lf 138001528610971) (lf 8486529189186280128556) (lf 138001528610971) (lf 138001528610971)) (node (lf 1117015867253129368) (lf 7305793440084505690132) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 16443547829)) (node (node (lf 999903581552459918) (lf 900827138461597726) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9371810785588751483038) (lf 1112503467102568468) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6510338129) (lf 882795691481841700) (lf 6510338129) (lf 6510338129)) (lf 2089087)) (node (node (lf 1384615) (lf 1080971125435793466) (lf 1384615) (lf 1384615)) (node (lf 876621) (lf 127557308121139) (lf 876621) (lf 876621)) (node (lf 128108608430249) (lf 127556636950570) (lf 128108608430249) (lf 128108608430249)) (lf 3318163))) (node (node (node (lf 3154370575) (lf 3195211) (lf 3154370575) (lf 3154370575)) (node (lf 9002839869819446395028) (lf 9298167905236374257692) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327672045589) (lf 8117459183229922230286) (lf 64327672045589) (lf 64327672045589)) (node (lf 16175194321) (lf 8707800060372300988486) (lf 16175194321) (lf 16175194321))) (node (node (lf 87421711769747) (lf 3449251) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723570860061) (lf 9150611976940543574062) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846151899) (lf 8707854076080038838292) (lf 16846151899) (lf 16846151899)) (lf 16712114409)) (node (node (lf 2885984291) (lf 954870334661230632) (lf 2885984291) (lf 2885984291)) (node (lf 1630403) (lf 107764152565802) (lf 1630403) (lf 1630403)) (node (lf 6913040483) (lf 7305793448880598712356) (lf 6913040483) (lf 6913040483)) (lf 9445881521099733975230)) (node (node (lf 1417261) (lf 1008916280780783688) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 135805659840622) (lf 1925339) (lf 1925339)) (node (lf 7449976939) (lf 140753058660394) (lf 7449976939) (lf 7449976939)) (lf 3375385)))) (node (node (node (node (lf 548871) (lf 3522857) (lf 548871) (lf 548871)) (node (lf 61026049810447) (lf 1026943873429831776) (lf 61026049810447) (lf 61026049810447)) (node (lf 6376005711) (lf 7674539167076483022862) (lf 6376005711) (lf 6376005711)) (node (lf 110016824881924623630434348) (lf 1044949475376365628) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 46731190542357) (lf 3539291) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 8412553054010376405022) (lf 1515577) (lf 1515577)) (node (lf 14967038151) (lf 8781713106670514438158) (lf 14967038151) (lf 14967038151)) (node (lf 2023651) (lf 9445732879214366670928) (lf 2023651) (lf 2023651))) (node (node (lf 10537361557) (lf 878300893584719896) (lf 10537361557) (lf 10537361557)) (node (lf 139101174472877) (lf 9150611986836148224064) (lf 139101174472877) (lf 139101174472877)) (node (lf 139103322218653) (lf 1044938477978222618) (lf 139103322218653) (lf 139103322218653)) (lf 70926889607277)) (node (node (lf 125905692598437) (lf 878307492130979886) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768159698950) (lf 1112519962461585468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074085041039229124) (lf 8707854084876131860516) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 70926621089889))) (node (node (node (lf 4764852231) (lf 3408183) (lf 4764852231) (lf 4764852231)) (node (lf 16174817453) (lf 1135039060579942512) (lf 16174817453) (lf 16174817453)) (node (lf 16040845519) (lf 9445471634152094990350) (lf 16040845519) (lf 16040845519)) (node (lf 110620845065368920025317422) (lf 9445804925813288452156) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 954862087519248530) (lf 3457381) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953526425) (lf 9150368779262130241576) (lf 12953526425) (lf 12953526425)) (node (lf 15101239449) (lf 990873288056324116) (lf 15101239449) (lf 15101239449)) (node (lf 8389566517) (lf 1071984269562069086) (lf 8389566517) (lf 8389566517))) (node (node (lf 6375596047) (lf 878307490923020316) (lf 6375596047) (lf 6375596047)) (node (lf 4228243487) (lf 846754803257671694) (lf 4228243487) (lf 4228243487)) (node (lf 140202833862815) (lf 8781587012478017601562) (lf 140202833862815) (lf 140202833862815)) (lf 141304224719037)) (node (node (lf 11745419399) (lf 1026927929504596020) (lf 11745419399) (lf 11745419399)) (node (lf 14027399365) (lf 1071964475467087940) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266394278) (lf 127555965780010) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141303956250817))) (node (node (node (lf 13423149208) (lf 3522881) (lf 13423149208) (lf 13423149208)) (node (lf 33538661720085) (lf 9371657643955939688476) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080987069898653896) (lf 1044938477172916238) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926084186193) (lf 8781641078763290329156) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1253527) (lf 3309935) (lf 1253527) (lf 1253527)) (node (lf 1126003273486450842) (lf 7084360467899201519662) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8255152219) (lf 8707745989688981749780) (lf 8255152219) (lf 8255152219)) (lf 1040503)) (node (node (lf 253977) (lf 1035935127282958366) (lf 253977) (lf 253977)) (node (lf 12953575613) (lf 936847139119169562) (lf 12953575613) (lf 12953575613)) (node (lf 8657838161) (lf 127554355019812) (lf 8657838161) (lf 8657838161)) (lf 115457138711704186634616894)) (node (node (lf 12416524453) (lf 900827140743299136) (lf 12416524453) (lf 12416524453)) (node (lf 876611) (lf 1062963873282097232) (lf 876611) (lf 876611)) (node (lf 136904835899593) (lf 127557308121130) (lf 136904835899593) (lf 136904835899593)) (lf 3547567))) (node (node (node (lf 113260302033030) (lf 3342667) (lf 113260302033030) (lf 113260302033030)) (node (lf 319511) (lf 9298275991627431346204) (lf 319511) (lf 319511)) (node (lf 12544308434414017740820) (lf 8781541969884674048014) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16175177937) (lf 1044956073117319238) (lf 16175177937) (lf 16175177937))) (node (node (lf 837756402579759250) (lf 3187075) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570810925) (lf 9298276001523035996206) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956933029675162) (lf 9445732846229017837588) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056315)) (node (node (lf 15235063971) (lf 1035935127954047016) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 135804450734122) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 1044942876695887908) (lf 15369789603) (lf 15369789603)) (lf 70927023841401)) (node (node (lf 59927477723173) (lf 1117002671837872200) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241787981) (lf 666610812995141646) (lf 6241787981) (lf 6241787981)) (node (lf 7449960491) (lf 7305793462074738245692) (lf 7449960491) (lf 7449960491)) (lf 3195163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260715) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819226767) (lf 1135030264486920288) (lf 12819226767) (lf 12819226767)) (node (lf 7449731143) (lf 8707556835206096961550) (lf 7449731143) (lf 7449731143)) (node (lf 132507057823917) (lf 8191345264005464424508) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 83418980732527781374738436) (lf 3277149) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120639541) (lf 8855301933377975222302) (lf 8120639541) (lf 8120639541)) (node (lf 15101255893) (lf 1044919785877618708) (lf 15101255893) (lf 15101255893)) (node (lf 2056371) (lf 8781713142954398154832) (lf 2056371) (lf 2056371))) (node (node (lf 121508719730843) (lf 954870333587488792) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905971869) (lf 9298167929425630068808) (lf 139100905971869) (lf 139100905971869)) (node (lf 9298167940976811344028) (lf 1044942876024799258) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70926889492541)) (node (node (lf 1026915284316102818) (lf 1008913530592428078) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8486466154191170060422) (lf 1112497972765573188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074083391570215076) (lf 8707863092075386617892) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 116061638510497148122693696))) (node (node (node (lf 1368199) (lf 3522871) (lf 1368199) (lf 1368199)) (node (lf 131954281660584) (lf 1144052856904466556) (lf 131954281660584) (lf 131954281660584)) (node (lf 7583965263) (lf 936826793187688462) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735727) (lf 1044943978355015748) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671562903) (lf 3408231) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 9298122875837170237480) (lf 1531963) (lf 1531963)) (node (lf 16711950537) (lf 1153002877057581076) (lf 16711950537) (lf 16711950537)) (node (lf 16980582645) (lf 1153051262549229676) (lf 16980582645) (lf 16980582645))) (node (node (lf 105014032031887) (lf 1080971123422527516) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575583) (lf 936847138313863182) (lf 12953575583) (lf 12953575583)) (node (lf 9371954918371161194654) (lf 8781641055673546145818) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 139104664527037)) (node (node (lf 1384489) (lf 1135014320561684532) (lf 1384489) (lf 1384489)) (node (lf 1646789) (lf 1112503470458011718) (lf 1646789) (lf 1646789)) (node (lf 132506789404901) (lf 936856480001851434) (lf 132506789404901) (lf 132506789404901)) (lf 9482770506746634698944))) (node (node (node (lf 13758734493) (lf 3227973) (lf 13758734493) (lf 13758734493)) (node (lf 93091568025198314593337364) (lf 8412490002516081475612) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 7305793436785970806798) (lf 14430150867) (lf 14430150867)) (node (lf 1657395039200706640) (lf 8781650085962545086532) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 1269787) (lf 3482023) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 9150422825756193669166) (lf 35738222026797) (lf 35738222026797)) (node (lf 6376087579) (lf 8117504222524730900500) (lf 6376087579) (lf 6376087579)) (lf 2089207)) (node (node (lf 794655) (lf 1135014319085289502) (lf 794655) (lf 794655)) (node (lf 17248559293) (lf 1112496871106445348) (lf 17248559293) (lf 17248559293)) (node (lf 141302345490653) (lf 7305757420083579682852) (lf 141302345490653) (lf 141302345490653)) (lf 141304358887647)) (node (node (lf 1908905) (lf 1026927930309902400) (lf 1908905) (lf 1908905)) (node (lf 1679555) (lf 1153035865829670992) (lf 1679555) (lf 1679555)) (node (lf 132506789159081) (lf 127558113525802) (lf 132506789159081) (lf 132506789159081)) (lf 3260687))) (node (node (node (lf 18254266382) (lf 3260753) (lf 18254266382) (lf 18254266382)) (node (lf 1515687) (lf 7084333437505344225310) (lf 1515687) (lf 1515687)) (node (lf 14832804037) (lf 8191345238716696985614) (lf 14832804037) (lf 14832804037)) (node (lf 17248952529) (lf 8781650087062056714310) (lf 17248952529) (lf 17248952529))) (node (node (lf 981886983952621714) (lf 3359103) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 95509714816837451367415836) (lf 9150593965840568942644) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 68725987057749) (lf 6936714446720102334490) (lf 68725987057749) (lf 68725987057749)) (lf 8523833403)) (node (node (lf 29140078370853) (lf 1144021519011135528) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943859833552900) (lf 129754385449002) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 59930162520133) (lf 8117459195324550135844) (lf 59930162520133) (lf 59930162520133)) (lf 70927023808625)) (node (node (lf 1548461) (lf 1008922877850550356) (lf 1548461) (lf 1548461)) (node (lf 7315628109) (lf 7674512145478718750734) (lf 7315628109) (lf 7315628109)) (node (lf 1941613) (lf 1044942878306500668) (lf 1941613) (lf 1941613)) (lf 3326235)))) (node (node (node (node (lf 1335443) (lf 3522863) (lf 1335443) (lf 1335443)) (node (lf 11745468585) (lf 1117018065000661092) (lf 11745468585) (lf 11745468585)) (node (lf 7449731087) (lf 7231862345302922264590) (lf 7449731087) (lf 7449731087)) (node (lf 8855504637150434525356) (lf 8707863105269526151228) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516071190675) (lf 3211615) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825541145) (lf 8265096195010743402526) (lf 3825541145) (lf 3825541145)) (node (lf 15101255881) (lf 8117306064141126238228) (lf 15101255881) (lf 15101255881)) (node (lf 9224480056518695862450) (lf 8781650099156684619868) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832607389) (lf 1080971123154092056) (lf 14832607389) (lf 14832607389)) (node (lf 1564735) (lf 806225706689396750) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 8117459189826991996954) (lf 1826911) (lf 1826911)) (lf 141304224768237)) (node (node (lf 1368103) (lf 1135014320159031342) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 990899682174271556) (lf 114912455614661) (lf 114912455614661)) (node (lf 13208400242012121219110) (lf 1153049058962571300) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 141304359002305))) (node (node (node (lf 13355901063) (lf 3178813) (lf 13355901063) (lf 13355901063)) (node (lf 417827) (lf 7084333434206809341976) (lf 417827) (lf 417827)) (node (lf 7584096337) (lf 1062927584633110542) (lf 7584096337) (lf 7584096337)) (node (lf 8855513644349823500462) (lf 8191291225207982391364) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429708439) (lf 3178861) (lf 14429708439) (lf 14429708439)) (node (lf 67623924883483) (lf 8412580083304722071596) (lf 67623924883483) (lf 67623924883483)) (node (lf 1117015867253227720) (lf 8117414150532183326740) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 16980549861)) (node (node (lf 122608365592719) (lf 878296495940796446) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325179) (lf 1071955127135223822) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 1062977065743908890) (lf 1843297) (lf 1843297)) (lf 9445872513900345000124)) (node (node (lf 162731479343142) (lf 954870335869190202) (lf 162731479343142) (lf 162731479343142)) (node (lf 15638077641) (lf 1112519963132674118) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803303) (lf 1071964470836232234) (lf 136905372803303) (lf 136905372803303)) (lf 3195139))) (node (node (node (lf 13691617436) (lf 3162439) (lf 13691617436) (lf 13691617436)) (node (lf 134702859460773) (lf 9298023790048298139676) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 1044942875219492878) (lf 1744981) (lf 1744981)) (node (lf 141303419363561) (lf 8781713136357328388164) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 85231410240267290920763402) (lf 3252619) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 33539064504349) (lf 8855301942174068244526) (lf 33539064504349) (lf 33539064504349)) (node (lf 14967087323) (lf 8781587009179482718228) (lf 14967087323) (lf 14967087323)) (lf 1693423836756623476)) (node (node (lf 6510092313) (lf 878300894658461736) (lf 6510092313) (lf 6510092313)) (node (lf 565315) (lf 127555362652196) (lf 565315) (lf 565315)) (node (lf 15101305041) (lf 1044938478649311268) (lf 15101305041) (lf 15101305041)) (lf 140204578824383)) (node (node (lf 58827026554915) (lf 1135014321366990912) (lf 58827026554915) (lf 58827026554915)) (node (lf 1794255) (lf 1071978769118249054) (lf 1794255) (lf 1794255)) (node (lf 9150634525732254580904) (lf 1062971565098647594) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3195157))) (node (node (node (lf 1812127763) (lf 3473749) (lf 1812127763) (lf 1812127763)) (node (lf 1466535) (lf 9371729702649489375262) (lf 1466535) (lf 1466535)) (node (lf 14295802005) (lf 9445723835731228196878) (lf 14295802005) (lf 14295802005)) (node (lf 811091) (lf 8191345275000580702288) (lf 811091) (lf 811091))) (node (node (lf 6241361947) (lf 3473791) (lf 6241361947) (lf 6241361947)) (node (lf 139100906021045) (lf 9372080995515052818484) (lf 139100906021045) (lf 139100906021045)) (node (lf 105181121531399715726983244) (lf 1044925283838492698) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 16980598971)) (node (node (lf 55528894275589) (lf 900827139401121836) (lf 55528894275589) (lf 55528894275589)) (node (lf 1026937276696404162) (lf 882808889044140092) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 59930162274341) (lf 8117504231320823922724) (lf 59930162274341) (lf 59930162274341)) (lf 70927023743041)) (node (node (lf 130304812884133) (lf 1117009268907638868) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712333) (lf 8707529813608332689422) (lf 1712333) (lf 1712333)) (node (lf 68727060930661) (lf 7674737350748855124028) (lf 68727060930661) (lf 68727060930661)) (lf 3227941))))) (node (node (node (node (node (lf 286725) (lf 3424553) (lf 286725) (lf 286725)) (node (lf 61026049810471) (lf 1080981571400237142) (lf 61026049810471) (lf 61026049810471)) (node (lf 1941709) (lf 6936669404126758780942) (lf 1941709) (lf 1941709)) (node (lf 110016824881924623630630988) (lf 8781541995173441486908) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161240211) (lf 3424599) (lf 14161240211) (lf 14161240211)) (node (lf 1368215) (lf 9150395795362336374814) (lf 1368215) (lf 1368215)) (node (lf 12618104419007622332438) (lf 1062977064938602510) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007251) (lf 1044957173300052048) (lf 2007251) (lf 2007251))) (node (node (lf 6241361941) (lf 878287699444989976) (lf 6241361941) (lf 6241361941)) (node (lf 106115557138589) (lf 9298167921729048674362) (lf 106115557138589) (lf 106115557138589)) (node (lf 105181121531399715324264476) (lf 7674692296060883664922) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 16846119099)) (node (node (lf 99517413499043) (lf 1135014320024813612) (lf 99517413499043) (lf 99517413499043)) (node (lf 56629748359175) (lf 127555966754876) (lf 56629748359175) (lf 56629748359175)) (node (lf 128108474425509) (lf 9445669804630327558180) (lf 128108474425509) (lf 128108474425509)) (lf 70926889525345))) (node (node (node (lf 4630683653) (lf 3506485) (lf 4630683653) (lf 4630683653)) (node (lf 16174817455) (lf 1135033563021803622) (lf 16174817455) (lf 16174817455)) (node (lf 14966972615) (lf 1044925283033186318) (lf 14966972615) (lf 14966972615)) (node (lf 62129856897071) (lf 1153049060573184060) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 810733705035423890) (lf 3514795) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12416622745) (lf 9371954882630858309662) (lf 12416622745) (lf 12416622745)) (node (lf 16711868569) (lf 846758097832984596) (lf 16711868569) (lf 16711868569)) (node (lf 8121131061) (lf 8781713149551467921500) (lf 8121131061) (lf 8121131061))) (node (node (lf 6375596059) (lf 878297595318222876) (lf 6375596059) (lf 6375596059)) (node (lf 4228341807) (lf 98415820488718) (lf 4228341807) (lf 4228341807)) (node (lf 105784551419033653416149022) (lf 8191291202118238208026) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 139105067049149)) (node (node (lf 15503532199) (lf 954870335466537012) (lf 15503532199) (lf 15503532199)) (node (lf 15638012103) (lf 135805256892484) (lf 15638012103) (lf 15638012103)) (node (lf 131407143526599) (lf 936852081955274794) (lf 131407143526599) (lf 131407143526599)) (lf 141304224686305))) (node (node (node (lf 13423018118) (lf 3375425) (lf 13423018118) (lf 13423018118)) (node (lf 1482805) (lf 7895918118056491204636) (lf 1482805) (lf 1482805)) (node (lf 1080978823360118984) (lf 7674692289463813898254) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 70926084202605) (lf 8191345268403510935620) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1261038683667218452) (lf 3342701) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 855787295844221082) (lf 9150611975841031946284) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1794139) (lf 7674728321559367811092) (lf 1794139) (lf 1794139)) (lf 16443416757)) (node (node (lf 999903581552427150) (lf 954870333990141982) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1581121) (lf 999897533499818004) (lf 1581121) (lf 1581121)) (node (lf 8657838175) (lf 936838887815594020) (lf 8657838175) (lf 8657838175)) (lf 70927023824991)) (node (node (lf 15637749927) (lf 1116999922454822970) (lf 15637749927) (lf 15637749927)) (node (lf 745551) (lf 127557308932176) (lf 745551) (lf 745551)) (node (lf 136905372803301) (lf 1062958370958917674) (lf 136905372803301) (lf 136905372803301)) (lf 3326211))) (node (node (node (lf 81605370723245044522893318) (lf 3244363) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 9002857884217955877012) (lf 9371954881531346681884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308438262509879364) (lf 8191246159524894654478) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507057856721) (lf 8781587036667273412678) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 102815008792731) (lf 3473785) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221977645) (lf 9371972905825460846638) (lf 35738221977645) (lf 35738221977645)) (node (lf 14967070875) (lf 1044957169273520148) (lf 14967070875) (lf 14967070875)) (lf 17249018089)) (node (node (lf 2886000675) (lf 963877533915988008) (lf 2886000675) (lf 2886000675)) (node (lf 1728707) (lf 135802839924778) (lf 1728707) (lf 1728707)) (node (lf 106993846205060452603936802) (lf 7674728330355460833316) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 9445881518900173848766)) (node (node (lf 33538124898341) (lf 1026930679290298440) (lf 33538124898341) (lf 33538124898341)) (node (lf 1053962173398220994) (lf 140753059078272) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 7315742819) (lf 1071986461069115434) (lf 7315742819) (lf 7315742819)) (lf 3408153)))) (node (node (node (node (lf 286739) (lf 3162411) (lf 286739) (lf 286739)) (node (lf 11142328850567594819598) (lf 1035951072684589152) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449747535) (lf 8117261024846317568014) (lf 7449747535) (lf 7449747535)) (node (lf 110016824868412175078228012) (lf 8707800054874742849596) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 46732801155093) (lf 3178845) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543157) (lf 8265006123018195828766) (lf 4362543157) (lf 4362543157)) (node (lf 14967038103) (lf 9445795893325266255886) (lf 14967038103) (lf 14967038103)) (node (lf 2023603) (lf 1062977069367787600) (lf 2023603) (lf 2023603))) (node (node (lf 103914386186389) (lf 878304192119652376) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472861) (lf 9150620994035402981440) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103053717661) (lf 7674728324857902694426) (lf 139103053717661) (lf 139103053717661)) (lf 68727732019261)) (node (node (lf 125906229469349) (lf 900827139535339566) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007083520135) (lf 1153024870713393212) (lf 127007083520135) (lf 127007083520135)) (node (lf 9003074085041039229092) (lf 8781641061171104284708) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 70926621089857))) (node (node (node (lf 4764917767) (lf 3424567) (lf 4764917767) (lf 4764917767)) (node (lf 16174817449) (lf 1144046259834699888) (lf 16174817449) (lf 16174817449)) (node (lf 14966972559) (lf 846754799298101262) (lf 14966972559) (lf 14966972559)) (node (lf 110621361578709332567638062) (lf 7674737355146901635140) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 2080579607) (lf 3506533) (lf 2080579607) (lf 2080579607)) (node (lf 16711688377) (lf 9297942731852075089960) (lf 16711688377) (lf 16711688377)) (node (lf 16711852233) (lf 127553281277972) (lf 16711852233) (lf 16711852233)) (node (lf 7852564565) (lf 1153049062854885470) (lf 7852564565) (lf 7852564565))) (node (node (lf 52228882915343) (lf 954870333855924252) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341871) (lf 882803942785318926) (lf 8523341871) (lf 8523341871)) (node (lf 140202699579551) (lf 9445669799132769419290) (lf 140202699579551) (lf 140202699579551)) (lf 141304224653501)) (node (node (lf 15503581351) (lf 1035935128759353396) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035269) (lf 1112519962998456388) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076843046387410583718) (lf 1062952873400696874) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 9482770506747171700960))) (node (node (node (lf 122891) (lf 3547567) (lf 122891) (lf 122891)) (node (lf 64325524299797) (lf 9150341751067296202780) (lf 64325524299797) (lf 64325524299797)) (node (lf 5839167571) (lf 8707709957593427836942) (lf 5839167571) (lf 5839167571)) (node (lf 13577380161132323242064) (lf 9445723865418042146884) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12416393365) (lf 3342703) (lf 12416393365) (lf 12416393365)) (node (lf 1126004372998078618) (lf 9150395804158429397038) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241869851) (lf 8781532965983954173972) (lf 6241869851) (lf 6241869851)) (lf 974951)) (node (node (lf 4362330137) (lf 1080971123556745246) (lf 4362330137) (lf 4362330137)) (node (lf 141300197744829) (lf 1112503467505221658) (lf 141300197744829) (lf 141300197744829)) (node (lf 12987084341976450695248) (lf 1062939679261016100) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 115457138711701987074490430)) (node (node (lf 128105521160357) (lf 954870336271843392) (lf 128105521160357) (lf 128105521160357)) (node (lf 876635) (lf 1112518864292118608) (lf 876635) (lf 876635)) (node (lf 136904835899561) (lf 1062963868517138474) (lf 136904835899561) (lf 136904835899561)) (lf 3383707))) (node (node (node (lf 113261375774854) (lf 3178833) (lf 113261375774854) (lf 113261375774854)) (node (lf 93696104730989123072213014) (lf 7084306415907579953182) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12544308438262509764628) (lf 9445624756539425865742) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141303419314385) (lf 8707854103567829532742) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 981871590655615122) (lf 3219847) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723570745373) (lf 8264979113515059462196) (lf 68723570745373) (lf 68723570745373)) (node (lf 1810525) (lf 1062977065341255700) (lf 1810525) (lf 1810525)) (lf 8523849851)) (node (node (lf 1017911383462019235) (lf 1080971124227833896) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 97926681115943860034904130) (lf 122057803939882) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15772475619) (lf 8707745998485074772004) (lf 15772475619) (lf 15772475619)) (lf 70927023841393)) (node (node (lf 12684992677) (lf 1135017070347386952) (lf 12684992677) (lf 12684992677)) (node (lf 7315529805) (lf 6936642382528994508814) (lf 7315529805) (lf 7315529805)) (node (lf 16040943843) (lf 7674728343549600366652) (lf 16040943843) (lf 16040943843)) (lf 3244315)))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 1204359) (lf 1204359)) (node (lf 16040583343) (lf 1144037463741677664) (lf 16040583343) (lf 16040583343)) (node (lf 5302181903) (lf 9445426598155821203470) (lf 5302181903) (lf 5302181903)) (node (lf 139104396091565) (lf 1044956072446230588) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 83418980840616371656237074) (lf 3293533) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362543145) (lf 9150449838557864919070) (lf 4362543145) (lf 4362543145)) (node (lf 14430150857) (lf 6936714443421567451156) (lf 14430150857) (lf 14430150857)) (node (lf 1859795) (lf 9445795929609149972560) (lf 1859795) (lf 1859795))) (node (node (lf 12684861589) (lf 1008913529116033048) (lf 12684861589) (lf 12684861589)) (node (lf 139100905906333) (lf 9298185950421209350228) (lf 139100905906333) (lf 139100905906333)) (node (lf 9298167940976811278492) (lf 8707745992987516633114) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70926889361469)) (node (node (lf 1026919682362613922) (lf 1026927929101942830) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8486466157489704943750) (lf 936856486645727300) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041038983332) (lf 8781650068370359042084) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 141304359002361))) (node (node (node (lf 1630343) (lf 3359035) (lf 1630343) (lf 1630343)) (node (lf 131954281644200) (lf 8264852997332330070040) (lf 131954281644200) (lf 131954281644200)) (node (lf 7583965261) (lf 990869989521440782) (lf 7583965261) (lf 7583965261)) (node (lf 140203773452463) (lf 8707755023276515573828) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546515) (lf 3424615) (lf 10671546515) (lf 10671546515)) (node (lf 34638710399019) (lf 9298194933431208296488) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101141145) (lf 7231970434992514236436) (lf 15101141145) (lf 15101141145)) (node (lf 16712114405) (lf 9445804952201567518828) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606218076303) (lf 1116999920441557020) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114341567) (lf 990890333842407438) (lf 17114341567) (lf 17114341567)) (node (lf 9371954918371161129118) (lf 9445723842328297963546) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 139104664395965)) (node (node (lf 1333096278779019300) (lf 1144021519816441908) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 15638012101) (lf 1112511167039520838) (lf 15638012101) (lf 15638012101)) (node (lf 136904835916005) (lf 990899676335603754) (lf 136904835916005) (lf 136904835916005)) (lf 9482770504547611443392))) (node (node (node (lf 1409180) (lf 3260741) (lf 1409180) (lf 1409180)) (node (lf 93091568007182266614972436) (lf 8855211860285916020764) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14295916691) (lf 7674728318260832927758) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107241) (lf 1062977068562481220) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 32437673631771) (lf 3359091) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738222026781) (lf 9297996778346138517550) (lf 35738222026781) (lf 35738222026781)) (node (lf 6107586587) (lf 8191291198819703324692) (lf 6107586587) (lf 6107586587)) (lf 2023655)) (node (node (lf 532509) (lf 1144021518340046878) (lf 532509) (lf 532509)) (node (lf 17248559289) (lf 936847139790258212) (lf 17248559289) (lf 17248559289)) (node (lf 15101321425) (lf 7674692301558441803812) (lf 15101321425) (lf 15101321425)) (lf 141304358887615)) (node (node (lf 15637881001) (lf 1035935129564659776) (lf 15637881001) (lf 15637881001)) (node (lf 1794253) (lf 127558114238556) (lf 1794253) (lf 1794253)) (node (lf 136904835670185) (lf 1062970465587003434) (lf 136904835670185) (lf 136904835670185)) (lf 3326223))) (node (node (node (lf 1204243) (lf 3293521) (lf 1204243) (lf 1204243)) (node (lf 1515671) (lf 8264925058224903012382) (lf 1515671) (lf 1515671)) (node (lf 16443482325) (lf 1044956069359222798) (lf 16443482325) (lf 16443482325)) (node (lf 1007733) (lf 1062977068696698950) (lf 1007733) (lf 1007733))) (node (node (lf 1286173) (lf 3383707) (lf 1286173) (lf 1286173)) (node (lf 95509714830349899516968988) (lf 9298167918430513791028) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332555767837) (lf 7231862351899992031258) (lf 53332555767837) (lf 53332555767837)) (lf 17114833147)) (node (node (lf 55528357437477) (lf 878300894926897196) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172896167502018) (lf 135805524607018) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930162520101) (lf 1044943976207532068) (lf 59930162520101) (lf 59930162520101)) (lf 70927023808609)) (node (node (lf 15906349229) (lf 1026937276360065108) (lf 15906349229) (lf 15906349229)) (node (lf 14027432133) (lf 8117234003248553295886) (lf 14027432133) (lf 14027432133)) (node (lf 62129722712165) (lf 8707746011679214305340) (lf 62129722712165) (lf 62129722712165)) (lf 3326241)))) (node (node (node (node (lf 1597587) (lf 3375413) (lf 1597587) (lf 1597587)) (node (lf 12953444525) (lf 1135032463510175844) (lf 12953444525) (lf 12953444525)) (node (lf 14027448519) (lf 7305649321597894688782) (lf 14027448519) (lf 14027448519)) (node (lf 9298240007368015970476) (lf 8781650081564498575420) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 99516339658901) (lf 3277151) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639529) (lf 8412724190796216795166) (lf 8120639529) (lf 8120639529)) (node (lf 16711950551) (lf 8191093040436098662420) (lf 16711950551) (lf 16711950551)) (node (lf 2007157) (lf 9445732885811436437596) (lf 2007157) (lf 2007157))) (node (node (lf 990895282651873428) (lf 1116999920173121560) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592315) (lf 806229005224329230) (lf 4362592315) (lf 4362592315)) (node (lf 69825498701911) (lf 8191246166121964421146) (lf 69825498701911) (lf 69825498701911)) (lf 141304224768221)) (node (node (lf 3154452519) (lf 1144021519413788718) (lf 3154452519) (lf 3154452519)) (node (lf 13490512069) (lf 1112510067393658948) (lf 13490512069) (lf 13490512069)) (node (lf 13208400238163494748198) (lf 8781713118765142343716) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 141304358772929))) (node (node (node (lf 13356032135) (lf 3277117) (lf 13356032135) (lf 13356032135)) (node (lf 1482931) (lf 8412580072309605793816) (lf 1482931) (lf 1482931)) (node (lf 101553901350691461298487368) (lf 1071934784022069262) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9372026984762365821102) (lf 1044949475913236548) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429642887) (lf 3195245) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665770) (lf 8265096202707324796972) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008923978503880856) (lf 8191201126827155750932) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 16980549845)) (node (node (lf 855771350710796430) (lf 878297595452440606) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 806234503185203220) (lf 12819226783) (lf 12819226783)) (node (lf 53332690051153) (lf 1071984264998666266) (lf 53332690051153) (lf 53332690051153)) (lf 9445872513899808129212)) (node (node (lf 162731479343140) (lf 1008913531397734458) (lf 162731479343140) (lf 162731479343140)) (node (lf 1908937) (lf 990906279244038224) (lf 1908937) (lf 1908937)) (node (lf 132506789404873) (lf 936857579513495594) (lf 132506789404873) (lf 132506789404873)) (lf 3227907))) (node (node (node (lf 13691617436) (lf 3211591) (lf 13691617436) (lf 13691617436)) (node (lf 6936804533563976614036) (lf 8265105201110486532124) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51132995624981) (lf 8707745986390446866446) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507192074449) (lf 8117504250012521594950) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 85232590831888008332066826) (lf 3375481) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570860085) (lf 9150449847353957941294) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853203) (lf 9445669795834234535956) (lf 14832853203) (lf 14832853203)) (lf 13872528070710259515448)) (node (node (lf 794689) (lf 878304193193394216) (lf 794689) (lf 794689)) (node (lf 581699) (lf 135805256630308) (lf 581699) (lf 581699)) (node (lf 17248821469) (lf 8707709969688055742500) (lf 17248821469) (lf 17248821469)) (lf 140203773386943)) (node (node (lf 90068884478223274941366282) (lf 1144021520621748288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1925327) (lf 129757942800492) (lf 1925327) (lf 1925327)) (node (lf 9150666052579047833768) (lf 1153043558988234794) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3227925))) (node (node (node (lf 5570256915) (lf 3490133) (lf 5570256915) (lf 5570256915)) (node (lf 1466519) (lf 6862999530218191224862) (lf 1466519) (lf 1466519)) (node (lf 9003002017000365523092) (lf 1044957168870866958) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 111830139851395718072385586) (lf 1044956073788407888) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537051025429) (lf 3539327) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399599773) (lf 8265006138411358617658) (lf 103916399599773) (lf 103916399599773)) (node (lf 105180088500219139439820828) (lf 8707601877799440515098) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 17114816747)) (node (node (lf 88253503491431971867082756) (lf 1008913530458210348) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026937276964839618) (lf 936852081955274803) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13134604257418382426148) (lf 8191291207615796346916) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 70927023611969)) (node (node (lf 15906218149) (lf 1135023667417153620) (lf 15906218149) (lf 15906218149)) (node (lf 14832738501) (lf 8781316789903305113614) (lf 14832738501) (lf 14832738501)) (node (lf 62129722662957) (lf 8117459208518689669180) (lf 62129722662957) (lf 62129722662957)) (lf 3260709))))) (node (node (node (node (node (lf 155655) (lf 3457321) (lf 155655) (lf 155655)) (node (lf 34637770743823) (lf 1117010368419266646) (lf 34637770743823) (lf 34637770743823)) (node (lf 1695823) (lf 7231817309306648477710) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630956) (lf 8117504244514963456060) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7748434236364146507923) (lf 3473751) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2023575) (lf 9297969747952281223198) (lf 2023575) (lf 2023575)) (node (lf 12618104422856248573974) (lf 1071984264193359886) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007219) (lf 8707863116264642429008) (lf 2007219) (lf 2007219))) (node (node (lf 6241624093) (lf 878296495538143256) (lf 6241624093) (lf 6241624093)) (node (lf 139101174472885) (lf 9298059838636526469184) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103322218709) (lf 8117414153830718210074) (lf 139103322218709) (lf 139103322218709)) (lf 9372081034554964132026)) (node (node (lf 125906229436579) (lf 1144021519279570988) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 1062952878165819452) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705812644005) (lf 8191345250811324891172) (lf 134705812644005) (lf 134705812644005)) (lf 70926889525313))) (node (node (node (lf 4630814725) (lf 3522869) (lf 4630814725) (lf 4630814725)) (node (lf 12953428137) (lf 1144040762276560998) (lf 12953428137) (lf 12953428137)) (node (lf 16040714439) (lf 8707601871202370748430) (lf 16040714439) (lf 16040714439)) (node (lf 69826572574767) (lf 8781713131959281877052) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954848893111279762) (lf 3309923) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16711622837) (lf 9298185920734395400222) (lf 16711622837) (lf 16711622837)) (node (lf 15101239497) (lf 882786895388819476) (lf 15101239497) (lf 15101239497)) (node (lf 8389566565) (lf 9445804943405474496604) (lf 8389566565) (lf 8389566565))) (node (node (lf 2080563215) (lf 878300893853155356) (lf 2080563215) (lf 2080563215)) (node (lf 4228341791) (lf 846754799298174990) (lf 4228341791) (lf 4228341791)) (node (lf 105785658228184424664121374) (lf 1044949473094664218) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224719085)) (node (node (lf 11745419427) (lf 963877534721294388) (lf 11745419427) (lf 11745419427)) (node (lf 1646791) (lf 1062957276212330564) (lf 1646791) (lf 1646791)) (node (lf 131407143297191) (lf 990895278289027114) (lf 131407143297191) (lf 131407143297191)) (lf 141304224686273))) (node (node (node (lf 13423149190) (lf 3408193) (lf 13423149190) (lf 13423149190)) (node (lf 33538930286613) (lf 8264852999531353325596) (lf 33538930286613) (lf 33538930286613)) (node (lf 1080987069898670284) (lf 8117414147233648443406) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856946257) (lf 1044956072983101508) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268893333) (lf 3162479) (lf 10268893333) (lf 10268893333)) (node (lf 1126004373065261234) (lf 9371972904725949218860) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6376104027) (lf 8117450179329202356244) (lf 6376104027) (lf 6376104027)) (lf 9298276040562678857908)) (node (node (lf 2080612377) (lf 1008913529518686238) (lf 2080612377) (lf 2080612377)) (node (lf 8657575997) (lf 882803943590625306) (lf 8657575997) (lf 8657575997)) (node (lf 6510321745) (lf 990882084149346340) (lf 6510321745) (lf 6510321745)) (lf 70927023726687)) (node (node (lf 1384613) (lf 1135014320964337722) (lf 1384613) (lf 1384613)) (node (lf 876623) (lf 127557308440656) (lf 876623) (lf 876623)) (node (lf 132506789388489) (lf 990906273405468714) (lf 132506789388489) (lf 132506789388489)) (lf 3416479))) (node (node (node (lf 113811198828687) (lf 3260747) (lf 113811198828687) (lf 113811198828687)) (node (lf 466983) (lf 9150666010240467468316) (lf 466983) (lf 466983)) (node (lf 12544200348022960848916) (lf 1044943974731137038) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16175177961) (lf 9445669823322025230406) (lf 16175177961) (lf 16175177961))) (node (node (lf 102815008776339) (lf 3506553) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738221977629) (lf 9150620984139798331438) (lf 35738221977629) (lf 35738221977629)) (node (lf 14698569883) (lf 8707863083279293595668) (lf 14698569883) (lf 14698569883)) (lf 17249018041)) (node (node (lf 6644129827) (lf 1008913530189774888) (lf 6644129827) (lf 6644129827)) (node (lf 1859779) (lf 114361222430762) (lf 1859779) (lf 1859779)) (node (lf 15504023779) (lf 8117450188125295378468) (lf 15504023779) (lf 15504023779)) (lf 9408965512754617893054)) (node (node (lf 59926403964965) (lf 1035937878545055816) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 5682263785514463297550) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 1153051255569743914) (lf 7315742763) (lf 7315742763)) (lf 3490073)))) (node (node (node (node (lf 548883) (lf 3195179) (lf 548883) (lf 548883)) (node (lf 11745419407) (lf 1080987068958376032) (lf 11745419407) (lf 11745419407)) (node (lf 5436465167) (lf 8191048001141289992206) (lf 5436465167) (lf 5436465167)) (node (lf 110016824881924623227781164) (lf 8781587031169715273788) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 46732801187861) (lf 3195229) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639465) (lf 8412580075608140677150) (lf 3825639465) (lf 3825639465)) (node (lf 14430036119) (lf 7231817312605183361044) (lf 14430036119) (lf 14430036119)) (node (lf 2056419) (lf 1071984268622544976) (lf 2056419) (lf 2056419))) (node (node (lf 12684861595) (lf 878307490654584856) (lf 12684861595) (lf 12684861595)) (node (lf 103915996946589) (lf 9150666030031676768320) (lf 103915996946589) (lf 103915996946589)) (node (lf 9298167940976811344076) (lf 8117450182627737239578) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926889558125)) (node (node (lf 125906229502117) (lf 954870335063883822) (lf 125906229502117) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 1153057306910392380) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8707908163813707907236) (lf 9445723847825856102436) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 70926620958785))) (node (node (node (lf 1171591) (lf 3473719) (lf 1171591) (lf 1171591)) (node (lf 105564794618024) (lf 1135043458626453624) (lf 105564794618024) (lf 105564794618024)) (node (lf 16040714383) (lf 882783596853936142) (lf 16040714383) (lf 16040714383)) (node (lf 140203907735783) (lf 8117459212916736180292) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5838675991) (lf 3539301) (lf 5838675991) (lf 5838675991)) (node (lf 12416524441) (lf 8265042157312772997160) (lf 12416524441) (lf 12416524441)) (node (lf 14295834777) (lf 1062930883167993876) (lf 14295834777) (lf 14295834777)) (node (lf 7852564533) (lf 8781713150650979549278) (lf 7852564533) (lf 7852564533))) (node (node (lf 87421577519247) (lf 1008913529384468508) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575611) (lf 891811142040076302) (lf 12953575611) (lf 12953575611)) (node (lf 9371954918371161194702) (lf 8191345245313766752282) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224522429)) (node (node (lf 15503515783) (lf 1080971125033140276) (lf 15503515783) (lf 15503515783)) (node (lf 14027399365) (lf 936857586157355078) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266164902) (lf 1153024867290284074) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 9482770506747171700928))) (node (node (node (lf 221195) (lf 3178821) (lf 221195) (lf 221195)) (node (lf 64324987297813) (lf 7822194192156302082076) (lf 64324987297813) (lf 64324987297813)) (node (lf 6107603027) (lf 8781496933888400261134) (lf 6107603027) (lf 6107603027)) (node (lf 1657395039200723052) (lf 1044957172494745668) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1253525) (lf 3441009) (lf 1253525) (lf 1253525)) (node (lf 1548349) (lf 9297969756748374245422) (lf 1548349) (lf 1548349)) (node (lf 6376087635) (lf 7674737328758622568468) (lf 6376087635) (lf 6376087635)) (lf 974935)) (node (node (lf 6509813785) (lf 1116999920575774750) (lf 6509813785) (lf 6509813785)) (node (lf 17248559295) (lf 1112519960179884058) (lf 17248559295) (lf 17248559295)) (node (lf 15101321437) (lf 1071946878649974820) (lf 15101321437) (lf 15101321437)) (lf 141304358985967)) (node (node (lf 15637749925) (lf 963877535526600768) (lf 15637749925) (lf 15637749925)) (node (lf 99740291233317385855844362) (lf 1071971072536854608) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 136905372803273) (lf 1071971067906097194) (lf 136905372803273) (lf 136905372803273)) (lf 3162383))) (node (node (node (lf 927837191354310790) (lf 3211601) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1515699) (lf 8264916051025648255006) (lf 1515699) (lf 1515699)) (node (lf 14832804051) (lf 8117504219226196017166) (lf 14832804051) (lf 14832804051)) (node (lf 17248952553) (lf 9445723866517553774662) (lf 17248952553) (lf 17248952553))) (node (node (lf 981886983952629915) (lf 3375485) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 95507501207548606221221916) (lf 8265006135112823734324) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 53332555817045) (lf 1071984264596013076) (lf 53332555817045) (lf 53332555817045)) (lf 8389615675)) (node (node (lf 1351717) (lf 1116999921246863400) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 15570722858) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 8781532974780047196196) (lf 15504007331) (lf 15504007331)) (lf 70927023841377)) (node (node (lf 1417381) (lf 1144024269602144328) (lf 1417381) (lf 1417381)) (node (lf 6241755205) (lf 7231790287708884205582) (lf 6241755205) (lf 6241755205)) (node (lf 16846282987) (lf 8117450201319434911804) (lf 16846282987) (lf 16846282987)) (lf 3277083)))) (node (node (node (node (lf 1335431) (lf 3326251) (lf 1335431) (lf 1335431)) (node (lf 16040452239) (lf 1035953271707844708) (lf 16040452239) (lf 16040452239)) (node (lf 7449862223) (lf 738668407033200654) (lf 7449862223) (lf 7449862223)) (node (lf 139104127590573) (lf 8781641074365243818044) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83418980840616371454885892) (lf 3342685) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543129) (lf 9298023791147809767454) (lf 4362543129) (lf 4362543129)) (node (lf 16711868629) (lf 7231862348601457147924) (lf 16711868629) (lf 16711868629)) (node (lf 1859763) (lf 1044957174105358428) (lf 1859763) (lf 1859763))) (node (node (lf 14832345237) (lf 1026927927625547800) (lf 14832345237) (lf 14832345237)) (node (lf 7084401006900703232156) (lf 9150621006130030886998) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9298154428528259072156) (lf 8781532969282489057306) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 68726792364093)) (node (node (lf 1026919682631049378) (lf 1080971124630487086) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1646665) (lf 936856482619195460) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1062977066414997540) (lf 1892455) (lf 1892455)) (lf 141304359002353))) (node (node (node (lf 10134610055) (lf 3391803) (lf 10134610055) (lf 10134610055)) (node (lf 434227) (lf 8412426949922274918424) (lf 434227) (lf 434227)) (node (lf 6510223433) (lf 999877188910399502) (lf 6510223433) (lf 6510223433)) (node (lf 9372026984762366017742) (lf 8781541999571487998020) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14429642899) (lf 3457383) (lf 14429642899) (lf 14429642899)) (node (lf 33539064422427) (lf 8412499018511429255212) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711950489) (lf 7305757411287486660628) (lf 16711950489) (lf 16711950489)) (lf 16712114389)) (node (node (lf 122608365592731) (lf 1135014318951071772) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325103) (lf 127555362471950) (lf 12819325103) (lf 12819325103)) (node (lf 9371954918370892693662) (lf 1044957169676173338) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445872513900345131228)) (node (node (lf 162730472685604) (lf 878307492936286266) (lf 162730472685604) (lf 162730472685604)) (node (lf 15638077641) (lf 127556637843526) (lf 15638077641) (lf 15638077641)) (node (lf 128108608659657) (lf 127556502716458) (lf 128108608659657) (lf 128108608659657)) (lf 9482761497348356702400))) (node (node (node (lf 1671324) (lf 3293509) (lf 1671324) (lf 1671324)) (node (lf 101716973625493) (lf 9297933718055750565916) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 8117450176030667472910) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107217) (lf 1071984267817238596) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 32437673615379) (lf 3391859) (lf 32437673615379) (lf 32437673615379)) (node (lf 68723839311931) (lf 8412580084404233699374) (lf 68723839311931) (lf 68723839311931)) (node (lf 8255135771) (lf 1044949472692011028) (lf 8255135771) (lf 8255135771)) (lf 2023639)) (node (node (lf 532505) (lf 878296496611885096) (lf 532505) (lf 532505)) (node (lf 1153027620231151800) (lf 1112503468176310308) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17248821471) (lf 8117414159328276348964) (lf 17248821471) (lf 17248821471)) (lf 141304358756543)) (node (node (lf 32438747504683) (lf 1080971125838446656) (lf 32438747504683) (lf 32438747504683)) (node (lf 1925325) (lf 135805257105502) (lf 1925325) (lf 1925325)) (node (lf 9150666052579048063144) (lf 1153042459476590634) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457297))) (node (node (node (lf 1543675923) (lf 3375445) (lf 1543675923) (lf 1543675923)) (node (lf 2023609) (lf 8486285987109820284958) (lf 2023609) (lf 2023609)) (node (lf 14832803989) (lf 8707854072781503954958) (lf 14832803989) (lf 14832803989)) (node (lf 958547) (lf 1071984267951456326) (lf 958547) (lf 958547))) (node (node (lf 1946378261) (lf 3408255) (lf 1946378261) (lf 1946378261)) (node (lf 106115557187765) (lf 8855464075059188760628) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725987057693) (lf 7674584209669826576410) (lf 68725987057693) (lf 68725987057693)) (lf 16980599019)) (node (node (lf 55528894308389) (lf 878304193461829676) (lf 55528894308389) (lf 55528894308389)) (node (lf 954875284611965122) (lf 882808885621522483) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 55531981545509) (lf 8707755005684329529380) (lf 55531981545509) (lf 55531981545509)) (lf 70927023808577)) (node (node (lf 1941677) (lf 1035944475614822484) (lf 1941677) (lf 1941677)) (node (lf 14832771277) (lf 8191020979543525720078) (lf 14832771277) (lf 14832771277)) (node (lf 68726792478821) (lf 8781532987974186729532) (lf 68726792478821) (lf 68726792478821)) (lf 3178789)))) (node (node (node (node (lf 1597603) (lf 3391797) (lf 1597603) (lf 1597603)) (node (lf 16174669997) (lf 1144039662764933220) (lf 16174669997) (lf 16174669997)) (node (lf 14966989007) (lf 7674584203072756809742) (lf 14966989007) (lf 14966989007)) (node (lf 9298226494919463764140) (lf 9445732868219250393148) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108525703317) (lf 3318163) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639513) (lf 8855446048566051340318) (lf 8120639513) (lf 8120639513)) (node (lf 15101255833) (lf 1044925283435839508) (lf 15101255833) (lf 15101255833)) (node (lf 8389599349) (lf 1062977070173093980) (lf 8389599349) (lf 8389599349))) (node (node (lf 1302559) (lf 1135014318682636312) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 738668407637180430) (lf 4362592303) (lf 4362592303)) (node (lf 53332690001951) (lf 1044943975536443418) (lf 53332690001951) (lf 53332690001951)) (lf 141304224768189)) (node (node (lf 6912548903) (lf 878304193998700596) (lf 6912548903) (lf 6912548903)) (node (lf 13490512069) (lf 999906881429028932) (lf 13490512069) (lf 13490512069)) (node (lf 13208400242012120989734) (lf 9445795905419894161444) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 141304224751857))) (node (node (node (lf 13490135175) (lf 3309885) (lf 13490135175) (lf 13490135175)) (node (lf 1532083) (lf 8855301930079440338968) (lf 1532083) (lf 1532083)) (node (lf 132506252353737) (lf 1152999578522697742) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762097385646) (lf 8707800059272789360708) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1253401) (lf 3244397) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 9298113870836938735660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867253227672) (lf 1044938477575569428) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16980549813)) (node (node (lf 999886538786652302) (lf 878300893987373086) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325167) (lf 882803943187972116) (lf 17114325167) (lf 17114325167)) (node (lf 70925010329693) (lf 8781713113267584204826) (lf 70925010329693) (lf 70925010329693)) (lf 9335178535360133824700)) (node (node (lf 11342766245) (lf 1026927929907249210) (lf 11342766245) (lf 11342766245)) (node (lf 647245) (lf 1112510068198965328) (lf 647245) (lf 647245)) (node (lf 132506789404841) (lf 990900775847247914) (lf 132506789404841) (lf 132506789404841)) (lf 3260675))) (node (node (node (lf 1171471) (lf 3227975) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 9371909845535072895004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327672045637) (lf 8781532962685419290638) (lf 64327672045637) (lf 64327672045637)) (node (lf 16175194345) (lf 8191291226307494019142) (lf 16175194345) (lf 16175194345))) (node (node (lf 85232590957989897477251082) (lf 3408249) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 33539064438813) (lf 9298023799943902789678) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846135515) (lf 8191345242015231868948) (lf 16846135515) (lf 16846135515)) (lf 1693419988264583224)) (node (node (lf 10625756967207314882584) (lf 878307491728326696) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 811075) (lf 1071955128611618852) (lf 811075) (lf 811075)) (node (lf 17248821457) (lf 8781496945983028166692) (lf 17248821457) (lf 17248821457)) (lf 9445881521099734106334)) (node (node (lf 90068884532267570048622602) (lf 954873085252239432) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1794243) (lf 135805525622892) (lf 1794243) (lf 1794243)) (node (lf 9150666052578913616040) (lf 129757942218794) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3277077))) (node (node (node (lf 10134659219) (lf 3539285) (lf 10134659219) (lf 10134659219)) (node (lf 1564839) (lf 7084360459103108497438) (lf 1564839) (lf 1564839)) (node (lf 1761367) (lf 8707863079980758712334) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 8707854109065387671632) (lf 2023669) (lf 2023669))) (node (node (lf 51129237069845) (lf 3178881) (lf 51129237069845) (lf 51129237069845)) (node (lf 139100906021037) (lf 8855301948771138011194) (lf 139100906021037) (lf 139100906021037)) (node (lf 105181121531399715726983196) (lf 936833390257455130) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 17114816731)) (node (node (lf 88255274378863047984037892) (lf 1026927928967725100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 936852088599216188) (lf 1630279) (lf 1630279)) (node (lf 13134604253569890156580) (lf 1044949473765752868) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 70926889590897)) (node (node (lf 15906349229) (lf 1144030866671910996) (lf 15906349229) (lf 15906349229)) (node (lf 15906480325) (lf 9445399576558056931342) (lf 15906480325) (lf 15906480325)) (node (lf 68727060930605) (lf 8191246184813662093372) (lf 68727060930605) (lf 68727060930605)) (lf 3309861))))) (node (node (node (node (node (lf 286727) (lf 3506473) (lf 286727) (lf 286727)) (node (lf 61027123585067) (lf 1135024766928781398) (lf 61027123585067) (lf 61027123585067)) (node (lf 5436465223) (lf 7305604285601620901902) (lf 5436465223) (lf 5436465223)) (node (lf 110016382146554406048989228) (lf 8191291220809935880252) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1220629) (lf 3490135) (lf 1220629) (lf 1220629)) (node (lf 9076653869361316282518) (lf 9371756724247253647390) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430134471) (lf 1153049057486176270) (lf 14430134471) (lf 14430134471)) (node (lf 2056439) (lf 8781650092559614853200) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 878297595049787416) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557073053) (lf 9298167925027583557696) (lf 106115557073053) (lf 106115557073053)) (node (lf 123709890928797) (lf 8191201130125690634266) (lf 123709890928797) (lf 123709890928797)) (lf 2072701)) (node (node (lf 99517413531813) (lf 878300895061114926) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 1112518862949941308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134705543946405) (lf 1044956070835617828) (lf 134705543946405) (lf 134705543946405)) (lf 70926889394241))) (node (node (node (lf 1105927) (lf 3359031) (lf 1105927) (lf 1105927)) (node (lf 16174653609) (lf 1117024662070427760) (lf 16174653609) (lf 16174653609)) (node (lf 13893165199) (lf 8781388847497343172622) (lf 13893165199) (lf 13893165199)) (node (lf 69826438291503) (lf 9445795918614033694780) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954862087250813074) (lf 3391845) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12953526441) (lf 6641611585233067819048) (lf 12953526441) (lf 12953526441)) (node (lf 16711950549) (lf 936830091722571796) (lf 16711950549) (lf 16711950549)) (node (lf 8389566549) (lf 1062977070307311710) (lf 8389566549) (lf 8389566549))) (node (node (lf 4228112399) (lf 878304192388087836) (lf 4228112399) (lf 4228112399)) (node (lf 8523341883) (lf 846775145766289422) (lf 8523341883) (lf 8523341883)) (node (lf 140202833862871) (lf 8707800036183045177370) (lf 140202833862871) (lf 140202833862871)) (lf 141304224719069)) (node (node (lf 15503515811) (lf 1008913530995081268) (lf 15503515811) (lf 15503515811)) (node (lf 15638012103) (lf 1112518863486812228) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394310) (lf 999902477677985834) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 141304224555201))) (node (node (node (lf 109962438312070) (lf 3440961) (lf 109962438312070) (lf 109962438312070)) (node (lf 31339638464533) (lf 8412426952121298173980) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080987069898670280) (lf 8191201123528620867598) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 70926084202577) (lf 8707854102468317904964) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10268893333) (lf 3285391) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029082) (lf 6862999539014284247086) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869907) (lf 1044942875622146068) (lf 6241869907) (lf 6241869907)) (lf 991351)) (node (node (lf 253981) (lf 1026927928028200990) (lf 253981) (lf 253981)) (node (lf 11806492703664705601592) (lf 1112496870435356698) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8657838173) (lf 999889283538305060) (lf 8657838173) (lf 8657838173)) (lf 115457138711704186634747966)) (node (node (lf 15637749925) (lf 1144021520219095098) (lf 15637749925) (lf 15637749925)) (node (lf 745539) (lf 135805256990800) (lf 745539) (lf 745539)) (node (lf 132506789388457) (lf 999913472794427434) (lf 132506789388457) (lf 132506789388457)) (lf 3514795))) (node (node (node (lf 95668115988614) (lf 3293515) (lf 95668115988614) (lf 95668115988614)) (node (lf 417831) (lf 9372026939125384740892) (lf 417831) (lf 417831)) (node (lf 12544308438262509879316) (lf 8707754993589701623822) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17248952557) (lf 8191345269503022563398) (lf 17248952557) (lf 17248952557))) (node (node (lf 120409073901723) (lf 3539321) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311925) (lf 9298194936729743179822) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846119067) (lf 8781650059574266019860) (lf 16846119067) (lf 16846119067)) (lf 9445854497302812360888)) (node (node (lf 11208532131) (lf 1026927928699289640) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 135803645329450) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 8191237164420267802660) (lf 15772459235) (lf 15772459235)) (lf 2105473)) (node (node (lf 59927477723179) (lf 1080973874818842696) (lf 59927477723179) (lf 59927477723179)) (node (lf 5436448837) (lf 6051198666989325418510) (lf 5436448837) (lf 5436448837)) (node (lf 8255299691) (lf 1153052355081388074) (lf 8255299691) (lf 8255299691)) (lf 3162395)))) (node (node (node (node (lf 548899) (lf 3244331) (lf 548899) (lf 548899)) (node (lf 16040452263) (lf 1117015865977405536) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 1044919785474965518) (lf 6375989319) (lf 6375989319)) (node (lf 139104396091621) (lf 9445669817824467091516) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 83417800140907063963435012) (lf 3244381) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825639449) (lf 8486367051903113101342) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 7674539170375017906196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056403) (lf 1153049061915361360) (lf 2056403) (lf 2056403))) (node (node (lf 14832345243) (lf 900827138058944536) (lf 14832345243) (lf 14832345243)) (node (lf 139100905971885) (lf 9372062987713613070400) (lf 139100905971885) (lf 139100905971885)) (node (lf 8265136760400524181660) (lf 8191237158922709663770) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70926889492573)) (node (node (lf 810742502202319010) (lf 963877534318641198) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8486430125394151096454) (lf 891820490371940420) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003056068993060733092) (lf 1044957170347261988) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 70926084087873))) (node (node (node (lf 1237127) (lf 3506487) (lf 1237127) (lf 1237127)) (node (lf 131953073684648) (lf 1144050657881211000) (lf 131953073684648) (lf 131953073684648)) (node (lf 1712209) (lf 891790796242894862) (lf 1712209) (lf 1712209)) (node (lf 132507192058031) (lf 8191246189211708604484) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5838725143) (lf 3359079) (lf 5838725143) (lf 5838725143)) (node (lf 16711622825) (lf 9298059825442386935848) (lf 16711622825) (lf 16711622825)) (node (lf 16711852185) (lf 1071938082556952596) (lf 16711852185) (lf 16711852185)) (node (lf 7852433461) (lf 1071986469256413292) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606218076311) (lf 1035935127148740636) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575599) (lf 1112497969141694478) (lf 12953575599) (lf 12953575599)) (node (lf 8265145767599913156766) (lf 1044956070164529178) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139104664527069)) (node (node (lf 8486285992611741450374) (lf 1116999922052169780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 936857582130823238) (lf 15638012101) (lf 15638012101)) (node (lf 9076870067985174806694) (lf 891820483057057834) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9482770506747171569856))) (node (node (node (lf 352267) (lf 3195205) (lf 352267) (lf 352267)) (node (lf 93091568025198314593337380) (lf 8264916049926136627228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107586579) (lf 9445579720543152078862) (lf 6107586579) (lf 6107586579)) (node (lf 1657395039200723024) (lf 8707863109667572662340) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 1515673) (lf 3457393) (lf 1515673) (lf 1515673)) (node (lf 35738222026805) (lf 7084387489496965791790) (lf 35738222026805) (lf 35738222026805)) (node (lf 8255168603) (lf 1044943975133790228) (lf 8255168603) (lf 8255168603)) (lf 2040055)) (node (node (lf 532511) (lf 1134993975838007326) (lf 532511) (lf 532511)) (node (lf 12953559225) (lf 882803944261713956) (lf 12953559225) (lf 12953559225)) (node (lf 123710025212113) (lf 7231970443788607258660) (lf 123710025212113) (lf 123710025212113)) (lf 141304358985919)) (node (node (lf 1515689) (lf 1008913531800387648) (lf 1515689) (lf 1515689)) (node (lf 1695949) (lf 1112519963803762768) (lf 1695949) (lf 1695949)) (node (lf 136905372803241) (lf 1153035862406725674) (lf 136905372803241) (lf 136905372803241)) (lf 3211535))) (node (node (node (lf 663567) (lf 3244369) (lf 663567) (lf 663567)) (node (lf 1564857) (lf 8412490003615593103390) (lf 1564857) (lf 1564857)) (node (lf 14295916741) (lf 8707800029585975410702) (lf 14295916741) (lf 14295916741)) (node (lf 16175145169) (lf 8707863110767084290118) (lf 16175145169) (lf 16175145169))) (node (node (lf 981886983818403986) (lf 3416479) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 95509714830349899919622172) (lf 9298023803242437673012) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332555767885) (lf 8781713109969049321492) (lf 53332555767885) (lf 53332555767885)) (lf 8523833451)) (node (node (lf 55528894275619) (lf 1135014319756378152) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681079912863791333380) (lf 16577789994) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 7674737337554715590692) (lf 1876069) (lf 1876069)) (lf 70927023841345)) (node (node (lf 15906218149) (lf 963886881576763476) (lf 15906218149) (lf 15906218149)) (node (lf 7315497029) (lf 7305577264003856629774) (lf 7315497029) (lf 7315497029)) (node (lf 1126030764565946594) (lf 8191237177614407335996) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3293467)))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 1597575) (lf 1597575)) (node (lf 1071961176664227982) (lf 1080989267981631588) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6375989263) (lf 6936714440123032567822) (lf 6375989263) (lf 6375989263)) (node (lf 9298240007368016167116) (lf 1044957171957874748) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 83418980840616371656237060) (lf 3162463) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8120705081) (lf 8265042151815214858270) (lf 8120705081) (lf 8120705081)) (node (lf 14430150809) (lf 7674584206371291693076) (lf 14430150809) (lf 14430150809)) (node (lf 1728691) (lf 8707863122861712195676) (lf 1728691) (lf 1728691))) (node (node (lf 121508719730837) (lf 1035935126880305176) (lf 121508719730837) (lf 121508719730837)) (node (lf 9298023808194401697948) (lf 9298185957018279116896) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9298167940976408625308) (lf 7674737332057157451802) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 114852675792889672658288700)) (node (node (lf 1026919682631073957) (lf 1116999921649516590) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 44535120453701) (lf 1112503470323793988) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 1071984265669754916) (lf 61029808136231) (lf 61029808136231)) (lf 141304359002337))) (node (node (node (lf 13355835527) (lf 3440955) (lf 13355835527) (lf 13355835527)) (node (lf 483379) (lf 9297870665461944008728) (lf 483379) (lf 483379)) (node (lf 7583965257) (lf 127552878624782) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762366017710) (lf 8117504248913009967172) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671546503) (lf 3539303) (lf 10671546503) (lf 10671546503)) (node (lf 67624059232299) (lf 9297969755648862617644) (lf 67624059232299) (lf 67624059232299)) (node (lf 16711753881) (lf 7674692292762348781588) (lf 16711753881) (lf 16711753881)) (lf 16712114357)) (node (node (lf 122606218043535) (lf 1144021518205829148) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325087) (lf 1062947927880466446) (lf 12819325087) (lf 12819325087)) (node (lf 9371950412022486253726) (lf 8707863086577828479002) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445872513900345131196)) (node (node (lf 1333096278779019300) (lf 900827140340645946) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1712329) (lf 135805256908870) (lf 1712329) (lf 1712329)) (node (lf 128108608659625) (lf 1062957271447273514) (lf 128108608659625) (lf 128108608659625)) (lf 3162371))) (node (node (node (lf 1671340) (lf 3342661) (lf 1671340) (lf 1671340)) (node (lf 103915996881045) (lf 7084333436405832597532) (lf 103915996881045) (lf 103915996881045)) (node (lf 8043744303020015894674) (lf 8191237152325639897102) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194349) (lf 1153049061110054980) (lf 16175194349) (lf 16175194349))) (node (node (lf 50031738740763) (lf 3539315) (lf 50031738740763) (lf 50031738740763)) (node (lf 33539064504365) (lf 8486367060699206123566) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825608357357961242) (lf 8707800032884510294036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2039929)) (node (node (lf 794649) (lf 878297596123529256) (lf 794649) (lf 794649)) (node (lf 1597507) (lf 999897534573559844) (lf 1597507) (lf 1597507)) (node (lf 141302345490641) (lf 8191201135623248773156) (lf 141302345490641) (lf 141302345490641)) (lf 140204578824415)) (node (node (lf 58827026571307) (lf 1116999922857476160) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695939) (lf 1062971569863491678) (lf 1695939) (lf 1695939)) (node (lf 8855486620552901755048) (lf 127558247759914) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178773))) (node (node (node (lf 1812111379) (lf 3391829) (lf 1812111379) (lf 1812111379)) (node (lf 1564851) (lf 8855220868584682405918) (lf 1564851) (lf 1564851)) (node (lf 16443416773) (lf 8781641049076476379150) (lf 16443416773) (lf 16443416773)) (node (lf 1007715) (lf 8781713137456840015942) (lf 1007715) (lf 1007715))) (node (node (lf 4093878299) (lf 3441023) (lf 4093878299) (lf 4093878299)) (node (lf 103916399665325) (lf 9298239976024551850036) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725718556701) (lf 8117306067439661121562) (lf 68725718556701) (lf 68725718556701)) (lf 16980599003)) (node (node (lf 55528894341157) (lf 878307491996762156) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878649893058) (lf 882808893070671932) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 64328745918533) (lf 8781541981979301953572) (lf 64328745918533) (lf 64328745918533)) (lf 70927023743073)) (node (node (lf 12684992677) (lf 1080980471888609364) (lf 12684992677) (lf 12684992677)) (node (lf 15906513101) (lf 1044916486940033038) (lf 15906513101) (lf 15906513101)) (node (lf 59930565189677) (lf 9445615774628938547260) (lf 59930565189677) (lf 59930565189677)) (lf 3195173)))) (node (node (node (node (lf 106663500726406) (lf 3424565) (lf 106663500726406) (lf 106663500726406)) (node (lf 12953444521) (lf 1080990367493259366) (lf 12953444521) (lf 12953444521)) (node (lf 16040730831) (lf 8117306060842591354894) (lf 16040730831) (lf 16040730831)) (node (lf 1957999) (lf 1062977068025610300) (lf 1957999) (lf 1957999))) (node (node (lf 117110136316053) (lf 3342687) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526453) (lf 9150593953745941037086) (lf 12953526453) (lf 12953526453)) (node (lf 16711868617) (lf 8707601874500905631764) (lf 16711868617) (lf 16711868617)) (node (lf 8121131109) (lf 1071984269427851356) (lf 8121131109) (lf 8121131109))) (node (node (lf 2080595991) (lf 1144021517937393688) (lf 2080595991) (lf 2080595991)) (node (lf 4362592287) (lf 806234502782550030) (lf 4362592287) (lf 4362592287)) (node (lf 69825498701855) (lf 8707755000186771390490) (lf 69825498701855) (lf 69825498701855)) (lf 139105067180253)) (node (node (lf 6912598055) (lf 878307492533633076) (lf 6912598055) (lf 6912598055)) (node (lf 128107132035271) (lf 1112511166905303108) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407277777095) (lf 9445804912619148918820) (lf 131407277777095) (lf 131407277777095)) (lf 141304224751841))) (node (node (node (lf 13490266265) (lf 3326269) (lf 13490266265) (lf 13490266265)) (node (lf 1466531) (lf 9298023787849274884120) (lf 1466531) (lf 1466531)) (node (lf 8855446076609906966728) (lf 7231970431693979353102) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9372022478413690945710) (lf 8781587035567761784900) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1677910037) (lf 3260781) (lf 1677910037) (lf 1677910037)) (node (lf 138001394393243) (lf 9298167914032467279916) (lf 138001394393243) (lf 138001394393243)) (node (lf 1117010369560772760) (lf 8781496937186935144468) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 16443547861)) (node (node (lf 999903581552459926) (lf 878307491057238046) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325151) (lf 936847138716516372) (lf 17114325151) (lf 17114325151)) (node (lf 6510338141) (lf 846766893926006820) (lf 6510338141) (lf 6510338141)) (lf 9445872510601273245884)) (node (node (lf 128104447402149) (lf 1035935129162006586) (lf 128104447402149) (lf 128104447402149)) (node (lf 745549) (lf 999913478498795600) (lf 745549) (lf 745549)) (node (lf 136904835915945) (lf 999907975236206634) (lf 136904835915945) (lf 136904835915945)) (lf 3293443))) (node (node (node (lf 2080497671) (lf 3162443) (lf 2080497671) (lf 2080497671)) (node (lf 9002857885867424759956) (lf 8855446047466539712540) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51132995510293) (lf 9445615749340171108366) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248952559) (lf 1044949476047454278) (lf 17248952559) (lf 17248952559))) (node (node (lf 85232590957988797898440714) (lf 3424633) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860077) (lf 9298167915131978907694) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853147) (lf 1044956069761875988) (lf 14832853147) (lf 14832853147)) (lf 1693423836756623416)) (node (node (lf 1335331) (lf 900827139132686376) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 1112519960850972708) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942032) (lf 9445579732637779984420) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9445881521099734106302)) (node (node (lf 90068884532266470469812234) (lf 963880284506996808) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1925315) (lf 130857454428270) (lf 1925315) (lf 1925315)) (node (lf 1925227) (lf 130857453862954) (lf 1925227) (lf 1925227)) (lf 3293461))) (node (node (node (lf 10403094675) (lf 3359063) (lf 10403094675) (lf 10403094675)) (node (lf 1564823) (lf 8412526032412612132894) (lf 1564823) (lf 1564823)) (node (lf 12618104422856248672326) (lf 8781650056275731136526) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056437) (lf 8781641085360360095824) (lf 2056437) (lf 2056437))) (node (node (lf 51131384569883) (lf 3211649) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100906021021) (lf 9150449853951027707962) (lf 139100906021021) (lf 139100906021021)) (node (lf 105181121531399715726917660) (lf 990876586591207450) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 17114816699)) (node (node (lf 88255274414894044026257412) (lf 1080971124496269356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630151028807) (lf 936852084572684348) (lf 56630151028807) (lf 56630151028807)) (node (lf 13134604257418382180388) (lf 8707800041680603316260) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 70926889590881)) (node (node (lf 1433647) (lf 1008923977362178134) (lf 1433647) (lf 1433647)) (node (lf 1679557) (lf 6051225688587089690638) (lf 1679557) (lf 1679557)) (node (lf 68726792429645) (lf 1044943977818144828) (lf 68726792429645) (lf 68726792429645)) (lf 3326245))))))
set_option maxRecDepth 524288 in
private def p26791 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdd2800c71509fd3b86135867b1dc220a20e5c1cb050d3ffe35c873c9ffb04b414344db89b61a62738ce71081e10447434ffb8776010a7fccf910c15074e0e982869fef100402a4ff58f821fba418c26b109620c27dec7b11f7a1eca3f4c8eb0fd13fce2ee85db0aca16ba7f8c35f07e60dd27f7c3b91c2d3fb60f08ece9bef0d8c1f1437786be0dda6f6cded0e1e37da762c23d1d893fae4e789db0ee6275a448c891118e214a7f4c6fd05853f9e38a86089f9733ac22f8e5290173f2c4054fa7805a0102163c23d066e0b1a1e2c10f00a90ef61e283c3077a1c547d3463f8d1a17b42d5863e9fcb151c27f4fe3847a0b1a162c23d058922ce47088b29fc3114434c4fdf817a023a7d4c54d1f513f760ad84fe9f4f3e9c30448d591aa19ea7edc35f07fe3f661d883749faf042403f80a89fab03dc0828d209fa734ac15a8dce9fa300540c84a3f952a052451f4fcf802e0f8a7e6c88d10d922ee45d88eb10d91f6647587d88fb723643ed47e78fce3f2e474884c910723844414fc98dc61eaa7e3c02d00891fce42087f29f8b0f8c2f685eb0d3139c64698e63082a3972469c40b081239c243bc8d310ed3f0e1db84469f83006c1f1475b8eb614ca7dfc6810d1a1cf27dec6b10e793eee37c82c49f730d9434c4fb7856a0bba7dac02d00d53ece1db80449f630bbc41cc80b11d220e27d7c53d09fd3eb677b88b89f570fe402a483b918e20ea7d4c4750a1d2236475888c9f4f22fc7d2cef309fd3e8e08284fe9f4300b40344f9f89c603aa7cec6d50da214da7cdc6d50da214b27b3c3d1079e3d9a7ccc2790d2a16a23f6c8c70fd91ca632f863a8e3b1c7439486989f2f00cc1ce838e9f2b11e40524f938c123e4679888929f1f0f447c6c241047e007a460c89d1182182275ac19d1d693cc644e88c08a6b0ffc02d45318a6a0f64298476187b60f8429742f78da20ce479842c38da21d8212ec23d05ee097c12e82c3030601fc00f437987620de27c5c6eb0d921dac31287469f1308ec04d82a304bd3e1611e8f8490d321a41e64f87909e21b27c2c33705853e0e25a80429ea3116428648f19ea223c27c0c8eb117521164228250857b173c7bc40d3846e034c15e4f7f846e0af27bec27304de04ea7bdc8f311e13de636782af0dcd3dde268812b01b5213e475884e9eeb1b2c75a4f73819a010a40fc8e1103d3dc60458250906723cc4194f6f815e21fa2dec5bd1edb068c2d54f6b815e112c2414f2d8d9e3cb230cc3130c313cb61578f2c9ed31b44293876104fe123a7b3c3a51e01172e36785cb0dcd3d961db84409ec707142c64f6188da1a6240ec6c7052220727afc6cf055e1ac42e786e69ebb173c79b4f5b867a18e279fc6b91e7d3d6604f850e90ff1b1c3508ecb0dba20967a8887e8f931f244124251846a09427abc6d10de61d727aac8ef10ed3d267a480c29ea708ec182829f0d7a097a413c26b0dba209c7a8c8f311b53d1614d86c71e893d3e7a181b8900b23444024f4d8c261cea7a5c84711bf238446f4f498f8e2392131c23b04c53d1e37987369e8b06e436e8f43900a23444714f4184760a7c12f4f3f8c1e1cda40ec6dd049e1f8e79988dc82830cfc09d413d827a09fc0a047c5903a1f143f180c290931f244244f3d872a011279dc4af008d22d646888b49e731b3c3598f3504e21b9a79bc6cf0d6e0a9437348d391de1f8a3e5c7cb11a619ea3f0cf170fc13cd62b285aa908b2114799c8ef10393cc637f87609e5f1f2c413826a9007238440148af91e622ba796c6b10dcd233e46888ce9e5712cc0224f298d220a1a793c4b50962011a792c3b508851f961da866f08851f1e3e387e49e4708f436886ff0d313c8611d825c84c308ec1304f1f819a011a15dc23705753c761dd80449e3706e445788f310013c6625a80469e2f23cc43f4f158de61d7a789c09110a61f7646387dc9e23137c075473f847a0b14343828684b708ec12d473b8e7e19fc39d42c9847a1be41644f0f8d721cf4346858a9e1b08f41614f0b8d761cf22c9c6d3034e15b42d4458d8b1a1a042c94f098d7e1622783c79b06661d82782c09d00a93c0e1a9834d050d3c06244838c83f707ec20180569dff22f4428c8d910a1121636684849dfb100408a8054871f0d841c74efb87fe015a77cc31d06562902763c1ed00ad16b60d185ac855b01a40358045008602e419d82ad1d8d076e02781da9def23a44054ef5853e0d52779c8c711213bc61ac857906dd3bbe1ac83ef0af200941b748138d721a623e0c7c110253bb6012835906de05fc42a87fd913a1ff2775c33b050d2036475880c9da33b444064ee989c60f8a32dc41f0cb6110a773c0151dcb07440224ee3890219ec4408ee191de235242cc8e910b13b7e00a80449dbb09ac40d88f3104d3b6e0e280449db307340224ed7883e110a764c33f0de63b223e6c8e90f993b5647487e69da71fa4768c8eb0f9d3b3e1fc80568ff323643fc4449884201aa223c447079e1122450c8a311413b3618d823703aa0b4415d4ecb88961202764c6d10a521e5c3b04ec78da6068c1434ec586721bfc163457b8d5617ec2bd41818302007a761c3ff06ed3b0636886331d7f06ac2d74ebd834616a22bdc5610af53aee145823502ee0b8c1274b158d961b3458a4eb986360c745684eb785160b3c1a34eb58ac2166236cc6c70db1) (q (ReplayFast.packedGroup 6 0x143c35d86f50d31427e1b083a3114d426e1f781610af21f0c42b836ea0a701dc83b501f8dfe0ce43af5011866e03ba261c02320a504c65be8b8107fe0fec702901f0986015408d903f1c0e40641d89011085a04c2808c3ff1bf2103c1ad853f098a40447065019805a0e742139018a07f10ac0998fa089870ffc2618033073a226c1ba86bf00ae40d402281ed03ea07442c58565207d403e0fa80568987310c02583fb1c0a0ffc80f835f16fa2e046fc835b0826015402b811b03ea368c70585e507e2403c1d8889b06ea130c2b385ed2089130e77484c32136381a807c3fb1c0a0ffc02b81f51c160fc46d181ed1aa6058465b80210bca07845c08e0d1bee203c77b87f91172403c44d83750ade05f430381b10c8201140248e09006212bc7f9509d84123b4284dc3cd1de6410a808c05703ea382c6d183f10bc2013c80850999de60f321cdc39b06e9425e1ff8ec6a11f00b480688d7211d42562a6850ca1270334848cffb1c11423e0658fa683a705842f281df03b620b419184c91efd04c60168069008a04b409888d68387070c0e9508d819e0324143508b8cce186a844c41510590ab61c682ad071d4036034900d00d5421e1d89080a10b033c12f5083805a23ba806c33b201942060168edaa08714fc821507f80fe03ba83ec0ef0e020b1283dc4d90a1941e61ba83770b0241120c2c185003d41de091907589a2036a839c5e903b53ff60988ffc90f3225c43c4481889612042338f55110141c619c86ff058941be7978801037141b601d8286a0d717843118606a0d301cc078459f884a167a833c53d09f141963e087bea0c71f6c3f5506181461b0c05248e9885a23a282fc0a3014a1b0c7904f678d82098a6fbc5e902c23d9a397c5e910bd1c7e00c819089b71cbc38f84db1bee1a6282ec3351139416e2f48da2a0a70fb48295059884e01aa82bc8d7008141564628d02a0a7117c1b6505183a23822827c1f51df5413603b87baa0971bcc3b250498f261ce2332c6650b1d411e3f683cca08b11bc23b8698a087131427d5041874a011281fc4970721407623c901ca07b1aec39c47e78fce40c281dc1ed00a540e60e68040a06f15e40b0860b1f5a076a7ccc0231f3140d61ce8033008540ce3a8852ca06301dc07e80da8e0715e403b83ef06b201342f28161079a21a443087ed0ffe214406d817f011a0dc2163c703058d40be14380b3016e007a816c07701b53b460318ed103b540ae35f847a8fcf1f9c75a50298e1e383a813c16103b5409635f847b0d261642774c4291dd1130e26184c507c610a4703502386ea408635f858aa03f116480ec3b106e9406e019801ea0330dd402184970719405e2f28161202b1f0c4345013879e01527c5cf8b03b540464168fbb911613ea7ccc6071dfe3ad27c5c81510d13dde2bc8d529ed70ffc02a4f678412076a780c4c510d13b2e0b3801e9d6f132c06e4eb588be0dc2738ced50996036c006882c91e701dc06f48ef838a0102475c07f01d523a610a806a91c310941c648d9851a193c467882a8b3f167c1c748d78382073c14348d5884e00dc03448d3838e08ca156c02d055918fe343863e903b1a8c40e475b88521d6a468c6cd1ed523160268f7691531b2c75a48a788463c020efc04f03bd166e365859a8b3b1b2c2ce45998d9616621b6c35906d9077602781dc86e30d641b8436b86b20daa1b7c35906dd11fe366847e89031b3424048a58d9a3b2a36fc6c70dbd1b6e36386da8dbb1b1c36e44838d9a120a3a4c6c90e911d2e364874a8e8f1b243a3438986b60e2206cc04d01b1037e02680de81bb013406e438786b60e1a06dc04d01b5093e11a824e84a708d412940638096018a1c2c35b0709228e18d8eb6913b08f47dd4841908239c2425c0331ecd210620388d29033212c40c480990962022414c8e110511f0e42087c2907f210441f4815908220523ffc8410ffd1fc642087f08fa721043e9485f91d6217a3dcc8eb0f711fde47587f6910f228c443487b914621ea44bc8d111511f5646887d4911323bc46a486791de229a41ac8ef1069205e47988168ac722742b1483d913a20f23ddc8d90f75217646c885c905b23a441647b791d21eda432c8e91189218e47488968cf7235c33d4563914a158a26bc88909ad0f3643283cc90c3218c1e6485f90c20f32417c867079920b642f83cc84d720bc135482b905a09aa414c82b04d51ef6414826a80231ef400847b98f7200423e1c7c300211efe3df80108f771eec00847b78f6e00421bcc35f06f13db61958f8a9e2b1b4c7b645bd8da616f22e5c6d11e290abe15785ca9e7316cc79c4f358da63cd2783c6d11e0d16b636985ac87270d841c9475d8da21d72165c23d05951d9636887648ebf1b443af445786c6115a373c6cf0dcd0dd61af83748ec71b443b140858482021212fc23b04bd16ae36985aa9d7f1b4c75f45af8da616ba2d3c6d30b4d3aee3568eba9d7b1b4c75e45a98da616a21c8c36107210e361b0838c86e70d7c1b9437b86be0dea0b5c23f02d5123e36a848e9ebf1a2c7cc4ec388423e8258ac79d1ebd231e3638b1491370d7c76144dd918e226a26dc4dd09b5403e1d98e08a01b083414348c9913a23227ecc7450c550fee1fd835f08e23f62805c5e51b45401e0179006a01316542eb500780620a1a802ceff0c0d400e1af83fb08e2) (ReplayFast.packedGroup 6 0x40ea5bfc07901e6040c7fb8e0496fb41f41f14b7b8d823822098d08f043202c47d34079826201e4016909291eb03347fd48d98df23f8a425c0cd1f4d081602685e510d21fc440a82048e5f0ffc80e45e388221cba22ed00d06e304dc0344205a122036a0e9cf31105d01ee27083e280f304c462181d307ca100470282050f9e1fa4446807b00f2381c8218459019a0294039807f20a901e603d82050f9e213c0e984031c160ffc6f583d307a20f9409880791a0601fc47580ef066e04bc0668b7d170202940518459066a354c12a90071d960a1a19ac0250af20dc2100c1df02c240ec6a9407b840a1f4426e87cf111a1fa40988c430402074c1ff8deb06b2100c70584011c0a0f940258b7b16fe042468184cb01b6037403d83351c0e105c29f90430a4a217c27f845d064e1bc42f085e30e1e222447a8746866b0ffc6f583590806382c1f2804b109637e4209900b10bd08160e983ff1bd60d642018e0b080238141e983e51886012c09882051a06042403f88eb01de0cdc19a8e070286105c26280b1014a11647bb904290c3222c42ec5e510590cd60e983d302620814681807f021203bc15884031c160ffc6f583e500a6078481d83351aa6368c01290a6840b04c41028df9057300cc1d28f72840b310c09881d3080201e47028e070a7e105c265820107fe37ac1ac84031c160f541f283cf009600a403181ff1b4608242f28e0d1ce2217c445889909fe149438787410e52383a03cc1d3188601e4209820480f3074c8288519040a074c2008e0509960ffc6f583590806382c1f28c430096368c2f2807910ba218203cc1d3080238142658131188608041ff8deb06b2100c70583e500962dec5bf85e51ce221a442687f101b60374000807900f60ae406688d91dc541460e98c43005208164258df8840304841028d0283a7310c09881d31bd608046818fa982120152102c109023a04a447584e31c0d08067d48e050262048410282011c0e105c025805703da403c8588d531c1639c406680250af221341b788d9a0a20e54024420587da3bf47024201a13637e47d48e05099604841ac804b16f62dfc014841300ae07840f6900f2162354c6d18e0b1ce200940b085791da2405c45c87f50c0e182c0be82090402081403c817f0e1e2362771c36d06de0e141c3845d0ac23b8a82dc3bb00913ea677e8130822b136408a8fa89c130634790442d8bca217a0ecc1091ed5074e80e813196fa2e040e9839503b200b402280431c1203240e18f51079e07645c08b7d005a074c1ca8045026237ac1568df91c12010c06481c31ea210b470681391c0e103c1ac8cb700aa42bc681905b021e38146d183ed08be410c262804f21313d467d0833b1f6904e621581391f4107660988deb196e07642008e0508be100c70583e51886012c0e983591ea20cd47038417208613147bbc88b201620b219ac3d3072a2df45c08e0903a201140248013019e401c09a80eb01e2014419a832d04593d467028cb70046340c08d81211eed07660988deb215a07647a88df89f8b10947e24f518066074c1ca905100890766621804b026237ac1ac8cb7082607647a88e0508be42a470384c52086222c41690b1a01e368c2f28e0aa15332dc0988deb03a60e548548e08a15717940ed50a989c6008c5be8b81201e3b1c0e880571c16354c022804903c215e400980cf1b463ad480385e502c2215409a87c101e20ac40ef4f51878a07666218d0303b2381c7a8811b00a907660908cb700ee104c014804b026237ac011835920a613443f587ed0fe221a43dd87d100c607646d14f51996e340c03b8e09188600a402584d90a9a074c1ca8cb7026237ac0118359201e3b1c0e880571c16354c02481e10af202f46d185e502c21edc45c87d70c1602443838f50a0830e94156c42700660ab20e9c1d3208237e284dc03306c20e9445350418066414482050918016076a0e9c1311bd632dc84881d3188640fc703862b1c0a232620083c48c570fb422f84c31122410a0e9d091026237ac0e983e507da01540878e0483a7104c01481311bd632dc0e983cf07a60f5420084031c0a382c22f84c3109a214c3e688591de60e1c1c2859508fa18ac70688c9023a018c0ff86390cbe383c814c70f0a8e140a464d0431c0e14bc29b85390ea240a4281462b83a6100470281311bd632dc22f84c310a63bcc8218e070052104c4268859070a11f43ee87cd10aa1f0446484031c160f4c1e780230c56368a401c2910db518ae2f0841300520824031811d02a2052429b850301221d04005862b0bfa076a0e9c4130052424406881311bd632dc02a810f1c0a130c42a87c10ffa213402b81e10096008c1ac909b201e3b1c0058e0b1aa6368c2f2857903a6076c776817d106e080412388030371424668190a9188642ac2009091215f01340988deb06b232dc202842b085a381c706905309a21fb482d83cd215b0fbc8078e0aa15732dc6818077026237ac702811b0986132c02a884d079e3b547d0811d01b542468548c431f4200b485580b1212142ae7d08fb5067600b45be8b811c120eec0e18044a15332dc6818077009a04c46f580230052048484d83e50802100c702811b1c163dde26587e720763dda84dc359201e3b1c7058d532136368a853c5790bca05840ef880b06dd42962b58392a147218c44550a18a26))) (q (q (ReplayFast.packedGroup 6 0x3fc06f50e18542096a86fc257031d437603e80c5014d20c611b83251061166e2b0859a9f830c2439d42bf89ce0afc7e050db809a17940f382b5079a20bc3f687c101be002c85650d987f23b1a82cc55320b119d61db841b1ff619d286bc4cb01f2036a800c1050a7e13141f89000a1ab0ecc1bb455188fa154221fc3f50ab210fa5acc41b0ab22d62869c54f0881434642a8f310c05433e2ae8446a19b3b74805467587f22d62235c3d308811196235867508c9432e05788a4a0db00e483650c987fe0dd26fcc10f1bf1431e47386dca18b3a2c1cb8e72a1871364211852ca18306cc85fcf430db9119e2258466a17b158477050b985520d527e0cfc101dd416620e8440870b104c1c250198d421b6a7fbc5050d761cd27b2c529067e1d8a611cc2318b215e46414bb78802046402d460d978e0e5c5db46058c0a0f043064e7184922fb26ccc6d50d9e12f26c7c0b5003d2a96059801e951300a4209806294a72a9454482db14fd29465298a510bf229526c3c6a3100535a646f88cc9ab31b8c1dd84c09a930f841ec8cf98da61b4431a4c9d8bc2102c41647298ea21ca22a8c11d0a5d145e01b88a68a231314204885e885b013c21644f980520e1a1e2c51107a6145a0fac421005a3ed47a883b70343010c02281a12119014602884f900ad01462a88d7d00de308c7fb900f1b2a41641e28d870a8a0fa40fa805103e235246ac811b009e179438a903f1b1e35a420484c51f4a0f322a8c3b70aa12bf677985028aa30fe42a890191dae365c2f08e708aa30f146c38ff70aa21014210841d0836308c6c78d73098a14fc1ad8ecf201e07c46ca83f1009635644168715111613fa2a8c3f9078a361c22084430c8219a43388d951b320fc4387855111263cc47f686088aa30f146c38ff71de2154c6c743c595fa35f41fa83c515fa35f42a881f5193a3fdc67c8f651b1e414c26881230fd2226485c8fc2a177108422050b98ce219846cc8d970a86105485bc7450a493d9657e8d7d07ea154420e8f649fbb04640f8805895fb07d464e8ff700de308c200805500ae403c087811903c2365467c8d591a92179403b82b5216e363c2158fdd1f6a03640ff87ef0f8207722a8c5591afa01bc611840100aa015c807810f0232365467c8d591a920ad485b8d8f085604e42a88fb51e1a366410e821b0c920d1457e50b7809a403c6ca83eb1a9217940378c2303ea32747fb840920a613446b49046870b00a41c250198cd219846ca85e11b2d0ab61ce82ac9ad30d641ad8d69203235ca85ac7150a0140c6265903096b722442804b59874211020face7116b2308c0378d7d1f5607d40848cf883eb3bf46c38b59184601bc6be8ecf03e2356438a8d4903c20fc40fa8d8f1fee132c7ee82b50be603725acc1f51b1e2d6c5ac8137805a10ac09c8069026e423a7eec11d0242308c2158fa08be71fbc76a883d11163f7417741f58be635f41fc8055021233e40918ecf03c23bf46c384c51fee03341db901d03ea010c0248d69006600b41ac8d731846103c80782271b2a352476b82050412365a2f9c5f31ce3403c6ca45f3819a102477e8d870a760fa42628ff700de308c01690590086044c08483950762356467c8d690e2a013409184ff1116223c7798ed51ce221444389077087600042f9836ea1671fc444a41f59d9e3bf46c383f103ea3652858c36d112213ea7fbcff701e63bf40298d87020a07c46ac4ff781e632740818ff71b0d42be1f3836ca15b17940ef4f118026137c08780ef1e22016c289833705fa227282ccb5b16b20fac7b590131ad20854108802d1a92365c0298055009e17942058219079e10040228fa10262361c1ca8c9d023a0d64261884d105a39c426290aea027404c7da44f98802361c1fc8d7d07fe35a41f283cf201e365402980f309f21c546ac8113021a327467c854500de117c2658c2309f63e84445811d1daa40c227cd00f1b2a014c85680f307fe35a41ac84011b0e0fe46be83e5079e15140378c23042a3e846a48d97009e1794205864520b218240f38d590226043464e8cf908be132c27c5059823a22e47988e7120b242be67c81331b1d42b61fc8d7d079e3ed40378c22a01f100c80750a9805a23a23e2c7c504a5429e0ce81b6a127063c0c885c31e6d42460d585a89e0f1bcc2938f069dd7007c7c681a5050d1bde348868703563baa37ac6f50dee0f8a83ec32b0e8d416626283e9105d167e1d380330b3d415637987970e69414635186dca0671bc47bf501786060d52808c03720b1402e353829505ce3dc27fdc033071a12740214fe38f2a0cf431885ca9f8b18b43b14faf86223e227bbc6f305853bc62628fae9dc7136421483e29c1b07b402d4e0b867e1d92704c8b90c111d861ed87610a5a0cfc3af4e07900a2082702d01111d537e626f850e9bd7138c681c10911d532de214903289f30f3477984f898871b3c2ea4b81905a21aa5bfc0770996405a3ffc7ff118505f60b0817c90170d847e24201804a202c621407996fe32dc100839500f203cc5c080cd1bd6100470280f91a0601fc051905f054201226f5c0791b4703cc02a4d5389c6050a100c2011b45310e1f78ef084032dfc65b8b811aa601e407980551ed63bf402983e507a6100c6f58e0503c2382c01280f90bca15e4681836f00fe215407787c1056208025c0c07901e6) (ReplayFast.packedGroup 6 0x14c242ec04f10b903fe38a80ff09fd46663cc85caa32f027c12f86bd07893bfe1f7836f04af3bfc30541cb8226095c0e58019014546562f084111059217e2f0841110bd464e1998762a32304240294afd8986117c0818afd10a5463e07b918d856a4572844c04f211132760268c9ca3171784304507f821241fa458c889116222a28c4d08d0081461e26890da840308048135173837a45ca8c2c30d032532762658c9ca307132c7c550378bca40da3f1c2e70fc546062bc916ea2ff3d0c36d517d83ee45e28bdc3bb1f8d45d63a89174a2f3044c029517787a2015a8bac5550f6545ce020908d039308ec11f86850d2a16240c9407d818a01f405241bd839206f41434f1f87763c7a8b8c1cd1e39409e2f281e5204d45be2f09004a2db10242a0843a84ab072412a4037884e00da816c0f5205945ae1b08f8ca2d31ffc305483f907e230a8b3c1f700a5459684c9000a29f41748a3c88b20013eee82e84c50a7e040c22f8fba839707dc86f41bf837e072a12ac255031d423e798860a8a47048c26885229f4f0134268904720a53e4e80087151f2520d607b90da8f7b20d43de43718206117c8214035806a0dc201bc6d30daa00dc1c948d5954a012225ec5290a5612f2065caa52022084410688d5084e0d8401691471f4e3e34065908f229e458e3698392954b073c0e890110422083446a842706c242a40168f8d229e0e4c3698593154941ce0b09072a11313142f49088a2c3420c067845ca2bf132c2628d2288bb10ac016845ca2bb134409180dca2b715142a48dd4a2b3090411e80eea2af15042a48e9a825b01a4096900c902f200440b820a826710ac0998068a2ab00740c751538d823c828a8c67f0d1a163a8a7c6d501720a1a621c6d318853f6620a8fd8954b00b455288d6a29b1ae42c7514b819a420a8a4c80f0ff205fa82dc1d120b5451e0628fa68f8b0a3c3e25079875e41e23f3c0230fcd40de0f290369f330fc47cc503f87de40fa788c4011e2132761f58c9c9ff70e947fd4ee587723b923f1c2910fc50ba635282e8a1d303e4874400d801e003280bc69f0db9158e14f901686bb0d742b14eb580463ad240ec2351039449e1f99126a28b0cc485c510f8522443a27cc41309f143ee19390faa28710047ee405987f2016219ac3ef066941461489050a0670c9c819411588020452802c3ef200a0dba831c30320c54436182910c9f5f1af47d742af8d660aba11cc237047245062f481dea27f00cc1d08edaa27b1564223513b88360e842214d5f8772357a89cc1cd009114f629e90b6a26f1b042c448a786c2229a7adcf5b0c693af62b285b71d7900463ee8010a26b0e741bb50bb87ea156485d509589b242527c3cf87087518ae081862aa267044c02a4b5987ea2d626fcc3f71bf123d601688f49c4742340234e0f87663b920d0c1a10776388a627c41b0719068662781a11c1d313e0378c4f1f8e0744711513191be20da0d0c1a11c4544be21183e2a25b0e5c777512b8ff2203a476c099003d1c5e3e588ed0e2d3ee61b18fb8a253043c7d5505381ea414a893c41b0732110a76bc6611dad41761ad84c5081e20b2714c5290585389e1d4889a86e715bc1b94e1d8836110a6fcc66908850b1e2008df881cf039c1634dad883a11126afc66f088d2e362629088971719841d683f31dad06861fc83b90cb638a45c58b8d0342313c20c8ecf03c2074480790d90cde01147138dad1abe110c01385e102c2082420e8ed1025238720d0c02d1d8606841e3463d85fa417231bc63d07b618da3f1d10f0fc6361a892c36100763b2a1fec58f07fa162a891c6ad04a1448628e90ca813f1b0c04f9084a23f067c3118f74a23b1a7c88dc29b0db50ba61748177049d446614d86dea22f187c3a3511588ea097a87cc32721f1444e46f86da90070d1c3518802a2231aa4128510f8d46093a886c29f22171af47905109838a0642883c6250ef21bc483e51058dda3dfa7a5c33d0ec5200e7a58802a207210c880cf7b0e8d2dfe0108b7e91a719b446950ff8e5a144a87dc6f10e9143e6378851f0e9143b6152825ea1c70a9435b8f20a0c71b0c0508f408e57199c395861aa07f07942f48209206d068619d81a09da704ac4628ed3151136de6fb8db68e671ccc34c405b83ee016a28bc3610a2d37ce1fc90589a270a8c12d40db81b60e5487c45e38912430a288c0330089036e8768e3d21c6418c436880d21f243b471e8db701b642a472c85e90a22391c2008fdd1d8e015c02a8df31ad6078408781611a260ad40ef45119b6e43fc2f4804f06b6178c28884cb1c9e40fc68950eb87d21442831d0ed1c7a418c871c06f18b5418e8768e3d21f643ac3208ba5174e00b402080db08761504727842b019e032480640db805a43ac02080bd21da38f41df83e507d2438c76380551c8e08740f88d6b01e63bf408780671be63324689811d0042092403b808f20c6036a87dc40b081a101c72c8c5b21f638ca0a5c0d902960bb287fc3a51c653f367e684fea1fb17142c650fb842a404287cd0eb21da43e471e4b81970210ea87cc06f1f8e316a87bc0cd009143d635b8f889197205446550f388360e84878c033071d43be2b285a6a1db19bc72950eb83a2394a874c4cb02420372871c3e500ad0f1e0168448801b0f1c00683c921c60ad4873c7ef21cb1f040ef50e3856a)) (q (ReplayFast.packedGroup 6 0x391222ec3eb00fa00b40ff820d042242ac84687c10082010c43981cf072a45b422e8e4c94771fc444f49739c760ab472f48d58762423402147f592e605d44be44cf80420404124808e878f05848a0424d89a203ec15a81610bd2078c87388f281c309240bf407d81c2452c07080cb201e42a477e84cf00fa09346a68d9b16be2d746bb8d8b009e17941f783c7039e11746c9905d111640046ae860d83e245e2126c025049a133c03e900f21520f1c0d88eaf1b2e3bbc42a87fd1bbe07940be44cf81c200b430643c79096038203ec07d049a403c1b3858d00a2133c46a87f5178e0f1c0ff820116dd23560168f8d07ae3ed40ff820116d91fd607087f502630f1c76184211d9e084409847f59dde21341f780e11dfa0d6442581cf08ba39ec74190891b9101f6016807d078e3b0c2108ee51d9e0384108900f17b62f74098407da01e09346ca824d201e3a2c80780e1049a212c5ed8bdd201e37740e7845d201e3a9c2f4804f039e117420583e7004a06c40708efd201e0d6401690a91d3a482426287f5109a21a485787f108b201f446b900d04220f3c809913301e6042470f918d1a7101f60b090dd00fa090c089817b03c6387a306c3951ee5093647a80e082d335cc6be40e1849a1054028802d1d8e420484183cf07a63e3c3068ec7079e3ed410690831f4202c47a8802d1f1e07b40e2903b201e0d9c09f80e1021a05a406791730cfa097c2c481968c1b45842598f9a8bcf074478e424d805a42a412685e7072a011455281d10e6618347464733872e39d22f3c4150bce093485487331f6a07fc1008dde8e6710542f3824d21520f3c02b81e103e2377c676857907de058477682491c41179e126900f21521054757424d805a09341ca80450bce18367678219078d179e016824d072a01140e88aa5038206c4021900f218a179c0ff821106ba48422f3d00f049a00b41ca8045154a074486285e107de05b41b3858d0382073c021806b00ce10141e7842b00ae07c41138d130e662ed41ac8e830c1a33547d385e68e6715e4322839715ea333c1248dfe849b0934266cecf078e08641db8fc6849b05b48078367082a163426684cf049a3ed40ff82011b9109362f0857907de00941e7842b00ae07840f88eff19aa01e47418dc917822f1438a824c899f3bbc428886f0af20fbc016840b0c8a460421d81e103d2079402b83cf08023e3c7da8f51041a055c0ad854522b636945b48351211a28ea266c415201e3a2c1f384cf041a1054108900f005a1ccc266842b00691cce3998bdd17b6415a38bc02d06c200dc46a8f8d2119133620584cc899f1054807802d00d6101421584cd07ce3a2a266c4cd119233ac753862b1d3913366ee8ceb06b217a469c8fa71d4d10560e8917a86bb00940f291d2849b3bbc42a87c11e6221342f08579082a00941ac804f02c208040f284cf105a42b48358eed22de3bfc26682db06ba093438b5181804a46023fdc7dd0ff523561d288d4a42f344c0245215866208c285dc3b72175484e1248eec80cb0f6403280f0a4232dbc5b6908c8e672f745ed908c8e471c8c39951c58d9e1b4c33e86892389455e2a29156a41f151c2a18e789e531a1c794520d8e6e1a042f7520b8dc642e2904ceaf1d4e3a748448ddca40f354c07751c1861a029a842c7dd08db07147e8819711de090c8e0445788da115a775d085031d313e26c91ae874300cc1d08c4e850f3bac0d48286a27b0edc89e51b5824246d206fc0df0016077a597c7131de12cb65968b2f0d3140262b79008a40b47dc64152038e26140a900ccf923f9435e20984171bf942de09090d68e171064268812b216d0bbe38582b705dd47fe1dd85d6a3fb0a1c8f2823123f70ccc31d51f983a20e9a792c2b11e4947de0e890f7877643da8f2c20f23c947d622384b5009147ce1db8442a3e30d2480345db8da61b3c2ed51ef86a208ca8f6c23b047e063a469c35111a547ae33890cea3d30edc87b4511874214428f3c3b720b147961098286a3c7107c31d4f2584860bc21dac66f076a44f2335c3b50cd538761fa8f24873f0e7c70e51e1876a477e2a98446a3bb0ed432d51db8aba11128d1c23b234532de2aa8cb6a3b3058485651ab8cda46aa8ebc711068a0bca5dacbc3072e2ed28eac50b0e79474e2bc9027225605f28e3c645238d462e388918aa1830a6c86051d18af23bfa6cbc5791b2d473e387918aa39b091477051cb9e6e064a8e4c8530fba025a8e3c6431d1d47162c885d8a10b1b0484251c380660e428e0c0bd012d46fe2f086430c0512ee1db84baa37b15e402851bb87b20f4c22151b98c9210ea8c5c643231545be321916e9ae70e5c6b951b78d9e1b443d951b5856a3ada8d9c5e10c8a181a8d8c89d20e21ec21d3c3a70a2146be24484230a5d46b68d386b90bb946ae37185dca353084c3a98636a34f17742ed85650b2141ee2bc860a9ec30f5c1e8844488e711cc7b04fe58e1e3f92335c66b219d1d563aa87b286bb05941ae454f87ea153c83d50b5819a40e26acc45f098a42d20b4c36502d2007a2f3cffd1a49122e2aa848b1ab1133e2f384cf1059469635c85908cb319643719174a3470a7c14347e789961f9a8d0c1e100a518ce31886330ba942ce8cd90b32061467e7c88604a30319148c0519d898622448cdc4cb08be03f427d48bb917610ea298c6d50da2) (ReplayFast.packedGroup 6 0x2e461048ed2971f00b45c74537893a14da5c7c06f18952dfe1ad91948e5310a43944b77805a300a1d3c1cd074d2dbe1dd913896d31edc03c802d00de311a5b1c5ed20f11ede3db900f1c311ede3db90d91aad2d7e1188031005e3c0a3dbcb5f1bde0ea48f587b696c312d47f94b5f8f6e19c45af8395219d2d7e0168c471b4e0fe410082091c363fbc76b494f883e11123dbcda70f6e00b462347b783ca179402787b71c220684387854707e2253c68383f916be3ea465d81030a06224c4478f3110a204e419a8e1b1bde3b5c1d58e1696bf11643db8e1107f23ea465d845f16ba37ba4a7c05d1c22068438785470be21cec1f880d101f2132c090813d09fe253c550888b105a10147fd90d696bb0ea486447b79dfa1edc85d8c468f6f19d46fe835b1d9e07848948d07197601dc02683f50242435c01490d9201e355c6d38e19004205842f287b71da221341048e1b17163b5c6f783951ddd2d1e1d490028aa30f4c1e78a890aa20e125a2d18503212cf6318833d0ebd2cde009804496670ea423c8ff086e30fb41b8456786ee0dd435f85670b152cb62718361225d2cae20e90d2873744d4810839a964f069c2b685aa94cf02ac41890c68fc71e043f14a65849e381c0db4253851e022c12948b18d9615844584a5f94ce29943b98a5e964719240d048158de20aea22ac3f91b5902d622a80b50109156e2ad90fe81bf1fc440a80de963f04b45c94b1b80523b4258cc6150b21234e08688d2825b00b4037812c82fb1fe40bd412d8d2a1a443428697201e2a9411f8b37163e2cb41f58407025a2cac1cb912d10aa1ff43e0817d03ca2c8a0bec579004a0fac59185e502c208040be8eff200a3bb485681ff0362190416d822f03e22c9a096c6950d2e1a14348823f165a0d6c5528b1f201e2cdc09683ff1df6009c0f081f116462c9c2f28161167a2c6c42081d916662c6438a802104922d140bfc17f0c152d162b790d516692cf60b0804f056a08448568b33101e3bf458c802120992bd623c90c8954b07b4438497382c2038601080e091eb07c408d48d384ee09ec11e824101d2354c8ac487383de21c60e291ec801b0034108423f847e09041b0901a9083043c4204845908a228a425c3d301e1210626f9158806b041401a483f8ad616a2243ce810a7e3a2222bc48708ad1ffe084903a8e2f1344823915c82ff1ffc0bf460583e23bea266c471075e432222ed1c906d9115e0418456884f0a8c8cb441583d6234a099c101049207a43888132878f092403b82b5078e052e40788110fb61fb441d814b099d004600884ce855b19ac0d042059172181a09cc3f1239d04de38791be80b307c408680588267475c41f86048197411c818407d87e2013c5bf4067853606ca01bc107006b1c54281402da15201f401a9081005a019c1d88baa805b00d4843806700fa00b48078ba6805b019c03e8b630bd2013c01b8b9108220d6c01a9081072a00b42668b9707d6191476384011736151421d886d10d643ac64e8b9f02662d1a033c035038a019c0f691ec80cf00d4841802d019e032480683cf1d8d01968f681ef039100d6032802d1c1e00d4344867d201e0ffc2c583b106ed019601a807d082a2e8a01ac07d005a42a40328035025a2ea201ac065005a42a401a80671c1e0ab473a406780ca00d403e90a91c6a109c8088f51041a1c5a01ac02d006a019c065413190e210ea065caa5006b0d6c032807d215200d466581371ca2103c77e900f0c1a392472c8db91bea0fc426285e5009e459201ad0a900fa01946b680cb006a38fa065d0a900fa00b47728e54806b42a403e8db902c2403c72c81e506b600b420383eb019639442158035026604e47da806911ae34540ff811d008201dc07a8205204e02f4265880f1c921f6c8a184cf1be9032e1f58407009e17941ad8fa71a2a232472484c520ba3e2c44581ff2002404c0868df480cb01f40168065025a032c8b58b8e819701f4016812d169e0d6c20880cb1f1a3e3c1eb8fb516c207fc02785e902c23bf4807805500ae2e645d2810903c20fc48c18b44825b0d7c7c640cb847601f40168b4f167a032c5c9900f174a3e347c7864507ae015c7da81f1043a2ddc12489ac819701f40168ee51741019603e802d2152117406581371dfa403c098860d00ca21044258f6b1c1e3bec09680f3021207841ca897311ea21cc7338e6f1b7e346c6fe84cb001a20d247ac3eb07d239aa439ce730c8a45b4436888d1f0246cc2b7837908b2410c734484b9c5e35847168e331b5e38ac6f481e507d217843228f9280cb1174098900f1dfa04dc03e802d11ea3dcc1d8884b072a019471d8b5d10e6343c7218e4f0a8a2bd2439c07d08ba3bf4807802d1ee60ec409888f5109638ec5ae8065072a394c688804d09a221ca5aec3eb07d2391a57ac41106b6191421d886b193a3a52439c35b0c8a21cc8ca886a8423132c1f88834825b3dac021809d2191019e1d88f7280cb07040e7802d00fe3ff4096806707ae0f640328211003e23ac0b5810b0d1a0b1222ec45d082a014222ec1f5082a117403e8aa5208238c222ec45d154b3bec0f88f6b005a0ec41fd8fc70236073c0e082191ffa019a439c3eb22d9117620a841106b6403c03e802d1c7636d46638e5307d619142f4816103ca117403583cf0856015c72681f11f4e37c46888f931192)))) (q (q (ReplayFast.packedGroup 6 0x3fd46fb43c1856a107c202918f0fde3b543f487c1111622640ef914107823a8c59790430a7e3acc22c852308fa03342ae84ba8cd719c48ed44558842476a156cefd0c1a11541fc8ecf03c23ea410a900f03ea0ab47098da50bca43646aa81610cd51ede78290c88cd719bc1cf8dfb0fca4784202841f08421edc70a8c4502462c6a22ac60d1dfa0fe47d48215201e07d41568a3721b21c3c0d086710aae1edc091853f0cd62ccc2ae858d08a90ab668482ad1a09115622a8a9a94730edc5cd4a37a01e18340fa82151dfa436451b83670af22f046aa82ad8e1e0ab251bd00f0c1a07d410a8efd21b22ccc6f6866b178128ce6a78cf3056a35024a7ca9500c22b7241cc839160e053c550483982b6054454a42f1a15a20e417848f995e60b3c583456b8ce2155a274c5e502c2182c7d681de88ab0fe4222845515e108562b5821507f23ea476791e9044a00b41db80cd23ce04f42748b048ad708541fc8fa91d9e0e5482c802d027a47a406682250ad521161f78eef0bde214c1e58fa48bdf00948e845ad8cfe1a342c8456b947e13a60a78155146d11260588529027d08561fc8fa91d9e3bf4306900f21b21cec3388557108a112410a866b00ba04f47df873b0ce2078478784e90ad616b42228405083e106c2d388f90f3217ba47cca8f00c22b5a2d6c7a70f3e16b22b5c73b1f7e3c3c27486710b2a29c42ca873b1f7e3c3c274867103c215ac3cc87a7088a101420d85ef80ba04f469a456b80ba04f439d86710ad616b656d8061152515ae02e813d0e761d9c21787930f3e111c7de84b70dd228e40ab8a77151513a63388767059210bc10d82190ad62f2427485ad21c6017409e8a6a8b5b253c586456b8ece10bc30f841f088a1e7c3cb8b0d161e23e457f44e980ba04f48488a77151d0856807860d1dfa3efc22488450e7619c42ab83f91d9e07847d490d909d2086c5198f0f0ad608548488b0b0f3e111421085ac842b19c420f8215041e11142f785ab0f3e2c2a2b5c73b0ce23c3c2b58a75042a17bc6c58c65081e31ea53ac73b0ece0b242178bc90b5a1084222879f129f2c3c57f862111f116b6787873b0bde2b622b5c73b161a1e7c222841f0842106c56c44e98892211477e860d201e28cc807860d1dfa3efc39d867107f24364787802d09d217bc2b5894f0b4d15ae33887a70f2e08c478a85ad0ad6478a274c3f921b2403c77e860d0e7619c4787802d0bde13a4538c41f0c6e1e5c22245ef8836449c2228c230f4e1e7c58444e99dfa403c3068ecf03c20fe47d48ad88893211477e860d201e1cec338855707f23b3c0f08fa921b235f465d8d770e7a1a0c34086bd09d217bc54885a714e229d42248ad998ca362c2088c84889310847e7844894eb1b5c338821b17922c02538cf0f00ba04f453a805d027a29c2548c3611ae529c602581e114e23abc7108ea91d3e377c20b8d3a94eb086c10c8a6b80a229dc5358a8d02ea29f2538c73b03c229dc53a8799152229c43118a8e95232a440308ad894eb10640258a751bae37446d48d1b1bb935de65d8efd201e18346be873b0ce2155c76781e107f23ea434686f31aee086c3d38445080a108420d813d0b4e362c69ac04b14ea375c6e88da91bba377c68dcdc114f30fc468d4a7594ee012c53a8eaf1c4234ec74f4a75841229d253bc129024234d253aca7914ea188453b4b1b84122c6a69dc00d07e234d469d8d1b1a39362e6398c49186e303c0068c829aef1bcc77e900f0c1a1b5c6bb4cbb9dfa183480783f90e762906338841f23b528f665d86da9473290451c8a3d1df2356a47cc3270de223e26becefd0c1a403c519c66b0e75211642286d706863bf4306900f0e7619c4519873d0de62c02519c14f108a1b5c1a18efd0c1a403c39d867107f219fc6be8455088a111c3d9841f1792382c118803f02b605545194d7d8c1a403c77e855d0e75211677e860d201e1cec33883f91f52021c422873d1afa1e7c7e14d7d8de60d0c77e860d201e35de39d8671160315743d94af1884204f2422c2c90e761ac4422815b0aba2c02422c6bd0d6219fc39d8845059e35dc3cb8af09aef0d0c338855d1f7935ce20d83e2908b1af4358869b0ece21142ae8af182b62bc2422c28b108935b647c8d698c3e3afa6adc62511f31d1c32788cf11f1355e0d3856d02d5354e0ba80508aaf155c22a4d4d9e1a0b1403f84e716f9225606f889482633bcc0984d398c7618d40d585aa9a3713145bf91469a2b0ea482c407b919a0ffc214807a9a2307946fb4d0f876e37ca683c3b709c92d8e02480450062423203dc35f00f641e2466c3d516c51a4e35f847b0d263c22459c8b3119932ee6b4864e9897066c0dc4c478542442a601c2a522292f76198814297930cf482543db87b20f6c3824bc780660e7481a8045092e3af48e14bc5873a00cc0234bc1a37a37c25d5c3ed216504de1f88136974f0fb48cd4ba387d646ca5cfc3ed23391f9e1f687e697370fe476b4b2b80fe3812129c6af04a52056193881489cb0fd4595445789ca115a5ccc3ed1d692e3e0968bc88be704142f9470380461c0a5c3c04f1f152e161f090a083eb2e145c38b8f00f207d45c78079076e2e3c03c83f918962e647008b9b16d22e3c03c8ecf03c200a42098ed721b238946ad8dab041217a40b081291da12e6e5c7905900f12e665c7867500f1) (q (ReplayFast.packedGroup 6 0x179411f861d174246f45da8593200a009459d461d8762226a2c9d1bd1f3115b6295833f01720b0c347848e8abb0ca40558f2e8aaf44c436e45538062011229bc41d088514be33285908a3f0d7c1e8861b0b21147614d86dc8a1f237c88c42bb8ece44620eac1d506460aea27ac6a10db10ff62c783fd06e913ce0118b9908be4722250c8d716c5109e46e86dc878b07140d2438b91c6237444b8f550afa19e4231432582e6014201ec03d06020c0c02942eb8aba0c941758abe864b13dc27a8aba85d713cc55e421f82462eaa0d6c12b175506a61f68fba834b3f4402241858a6e157a0c1c3d107be18720b3c0d12065034e19280d281cb189483e409f85364062042c09b023500fe1e783d30a6500f607282a305d6027c0b3838b078a0f3c1e883d3113e021425084b7007a06140d4851f0a5e00fc1978223043e154c2ea81830aae468c28e8bd4830700fc1e28167010a00f41e881a5003d00fe0d6803f078a059c042803d07a23b2a01fc38b007e08a4029403f85d600fc2ab83c507aa0f3c31d80e50716059c04281a90a3e0bac250889f013e14741e9852f07a20a8c01e8185096e08ec11784271e06007c0c1856d221a1754287456d8ada164c1d185ae83530f1401e83cf00d60e2c10d8052807b00f41754099865e06a48d1408585460264042450f8d063aaa213cc4317a90f1602a838b82ce026c08d8d13041b1004763416785d6039401f820d1f12026c3608d1303da3b1c0b3871f1095083602a903b07a641fc68941a787a20f74287409f813e03cc029409f81e603946d183d3013e03bc04c88a6813f368c1ea83d1079e08a411280f305d60a8c11d809f0cd640ec68991531e42438c62186810baa069c6ab91fd11da0e2c2d7409f9b460f4407982eb013e0a8c44f83c5084e442c0c1820c914f40ec689489f89660baa416c19b21811fde0cd87f380ce0a6c3f2c6a1217d148629090ca85d706b417586c1038a1ede76d81ed1fa11cfe0fa8b2300f11c068e1838d084a164a343c6871bda07d2343c7130e22391a341ca5f0d061e0c3b58a628d0729a43c48a608cd719ac68480f91c2519ae08280f71a5d147e198851e85d70a8c175466386be183c2c445578da20ccc8d141678546097c33e823b228a3c0c0b385568aa70cbc36981ab2345147e074813a85d7033412f420d807a23b2042c25f0d0602120d6c0cd1a2503a690380e8834f069c0d640e585460cb407286631e4106f627b84f513e106b60d688ec81cf04140f487151089039619682a304760b143439007041a0a8c19682c51e5219ac28f8f0d01ca19fc12f9125033208ec34381bd0e021a34838889d01ce42e42a9809f11da06bc1e8851505d608a4336865f21de0642175c3d7047606f485c876702da027c31d85a724161cfc17589fb12de28b435087b180ce3d0c36c42eb8f620bac49947b18d3a1b6446d88e31ef62014033895712d63db44b842eb93f228bc4c08a27132e13dc31282eb1c291cfe3d5823b037a063425985dc841b0a8c19682c51e5219fc12f823b0d0e06f4380868d20e22274335851f2172154c10d81a9044608340c888ed02860d7c1e8861b0b1215547e4466b8cc63e2228fc2a3065a0b14786867f04be23ac1ec83dd07a6353228ec66b0a3a296c2908a628a3b147c28e8a5c8cd72914521851b1491198e33f82c48abb293c52a84f11499155e151825f0d8244222a9c1670e7d06160c291528a470fc4814451187fe1eda26ec70f1de10dae4178b81105a3cc4426860309e20daa25dc187188d115634f86da888b073487b43c18bca43921cfc35907da42220a0c6c3032900e62a684d90912229c8d790c300720502059c2f7067e04f40a18fe9016603ba1ccc50906161cea156c5791c890856331839e82bb0fe477e805501e60854156815d0e221c541e0802d088a12ec1cc8dd51b7a19c489d43999d9e078486c83f9056a0584856880f10a211541cc8671044e14447364399883a0fe42ab84431cda0e541cc84dc88ab0ad40b090ad101e21442028e6708aa106c3388443224e0e5429144bba1b235146c68d71183e19c42ab91271b0a3594268841706b20fbc86d4445855a08540ae87151dfa00b41e090d91d9e078438884bb088a0edc86745239dde390a222c455083a111226eceef1c9512ee33886611baa31e46c68ea502c204842098522888b0fe422285530aba11566ea8e9b1b1a101615a918f02c23fd485643c1855a08540ae87150e223bf41fc8fa91d9e078486c8cff1a6633dc33885571a5a0f0422a8c0a8783058420b812923b6107c20d8d310a4634620bdc5e921390576156900f1dfa0fe47d4805501e6085476790d902ba05ec3f28e9c82f71c4c33587e51d61057638381e1080a107c20e8421083604f41e08d011b86374c6a58de31bb230e438984cb0a7e048c6f2867102ba2a243e884dd0a4a1d042ae87b1043629ca0aec671146e0004005812316e62dc40ff84bb1132227c3f487f70fe6457416a82db02ba05ec05e81b116be010225dc123097528de09190771da61fa444c84bb8a4a18942ae8a9c8783106c210841d083e0f04005816119f6366c6128d75172236421e0c421083a12ec51b83c1024231f251bcd370252304225dc41b0842107c20284bb1a3e34f460885238bd22c6a25dc421083a107c15a83c11d2e36447568c7d1d6e) (ReplayFast.packedGroup 6 0x1b72234c44b018621dc23448eb8bf607d246cc3031e811ea63d482bc916714243d18f4c897718547ff43378a163c2a120c0e3066e0902187c30f0975229e311911f1166193a1c9d06d0725227e366826b110e1212444c28f222121ce356817514c921c6365819f0ab921a60558830835718d40d5863a909707c47674841964e16ac1b2801e905f0c740cd829320dd1f8e2a3920288d7391c1568d6487b30f6423547e1874a168c87847258f824762139c27304de050a390d1c1014907f61ef83d103fa1c8430d41f9802e01120c1c72103f2060a38cc7190e4a3ee2398c4b113911c8639087311f71180e4298ef310aa3cc408387150a020f2c301475f898a1c3c83346d98d7a097a34bc10d03e214d234ac19f0c4e3dd2347c69f1e891a2e04d8d128073153401c8f11213d16962d2868a86d70d641f4836a8b4b16946aa83f9005a403c76791e7076e19d460b81f51a7e07845b48b9b23d63544025841307e217942628d5d03420d6c4178f31027116960168c170802232467885a500f20574649900f0cea07d469f8d510bca0d6c2098b4723ce353c5b483ef1f4d1a2e03c85a5805a01bc60b44dd87e21c3c8cf84dc878b07141e28edf0092063c3608f8886e711641b9438f860e0d5201dc03b0b4a0e3a32dc3b907f2196a340c033074a3b6a042cfd1032e0214477466b848613ca334c5e503ce3f9a32acefb11ea3daa290c6a10a42209436d45ef85561b9a2c9c6a10896222219dc33b205d162e35482e7049d14be225808b08d1106e283855e87ef1adc876437b81c63e121aec6b7054a098205dc0bb1b1d0bfe2be88971041030e05680c284f702b4225808b09061f84061424185fe236210bc56f08d9085602785e9082221a2100c5e1083221a20ecc1e7039305842bc85e507de3bbc2f78eed10aa0b6c1e040e983920764074861f005a05fc34a868504f22a94807823f0b222e3c2d78215176a2db40968b3104022d4a10ac06503a247fa100c20904010726074821503920764016821703622cd40288b6d04120d741204217876e085a120d00f17b5085e13b80e90c3e09e4016821700ca08bc118826d048207c41aa424180ca433a10ac1c901d2187c03282790d160ee40e88241088e37e4024841b16c10726074861f00ca09e434581c883b303a430f806504f21a2c0ec8215039344fc0e281c907720dea10ac17f03b203a430f806504f21a2c13d8ba507ee2e841dc81d1042a0dee8fa8ff284f707640bf85f1174209060bf868500ca0ee40e891f5234d07660bf8b1e81d30dec07481d9201e2e3a0ecc1d900ca0902074c1d900ca03a4120c3b723bd03a62f88359005a05fc34a868504ee09ec0968b3116ca187455284130b222d4c2bc81e501d204ec5a48593024201e40f88a6e81d304b42f886910d0a09dc34b827b047a090442088d301d22eec39e807902121c5459f847b0a5d07660ec827b005a09dc0a1812d0b16187611f8bac839305fc43981c503910766096817f03b22e745df8bd916d62a948078ecf02ba2e6c5ab8bd703c207c45a183950af205841f7921316d107661ad827b005a09dc0a1812d02fe1a543488685047a08ec20781d902520dec2c58aa5201e16445a98b8f16ca15e40f28a6f03e201e4529859310821cf22c5c065047a090489e83b7237603c47678fab02ba23d21bdc17f175228e458f41d9805a2cc451c8b3882ff04b4032827704f608f412083ff02fe413c0ae90d91df601540f8837b03b2141c1d490590236110c8dd8421028603c20ecc06503b10dee34a868506f60dd41d5858a83b30ea4223417f805a08fc5d6835b16622a94807841316a63bec5c78b6502c207840f885e500f2164c42081d917762cfc30e83f10e2a0084124856f02fd164e598827704f608f411d8b490276048410882b5177629ec77e8249167d0b661fc91f280cb0b647f6806485b3403c16c452f88be2c4a16ccb8f05b201940968b5303ca2d9216cc06503c221c2032c02d0d02164c34a86910d0a09dc136852f0cde19a43388f5f0ebe1b9c03288710b16389c5ed8be30caa2b045628ac30c4e1dd455a822315710196297866f0cd22f6c03286810a5e19bc59a820916d901961138229043a14bc2c9866f1ebe09dc34886710ebe19a4347816d03d601941f983ad06ea1a14348873704da1b9c5c1866b05b11a3e34a86850b16389c32a826d0d0a1b9c56a8ae115c61dd45f1452f825a1a043488685047a08ec598900f171e14bc10e822903e201e45b28209178619b45e887370e221a3a297c12d201e2e3c5528b5316621a042c986950d0a09e413b8efb0a5e2e4c2bc8b65042e082455a468f95ba2b341678ad28d03164c340812d17991a06337859317bd19e63a2854315450b663488685047a08ec5648acf05b60b6456e91d514ad19ae11e823b0cf20a4c3408acd15a62ba457382cf0d4619aa340c293047a08ec3408ae515a22b2c0ce82d50d071aa45324681847a08ec3c087e303420b545634679954e2aa43f18aaa8cd7067453246659012239c88d4655a37a2e822c9c65d0b2619540968bc28b271974348868504ee09b413d865f005a19845c785930802450c42080570e6e0d54096813b043a2f445988079068a1c444a745938d0a1a54552858b171e2f4c5b68aa5047e19042c9872f0bca2e848de8bb5025a40140128b528b27))) (q (q (ReplayFast.packedGroup 6 0x3302357c35f00361ad44fd86af123a16a404586e1198d1abe1b2835f06c21b8425b84a31e2a27ac5038ab9144512564d8900f0a5e286c356835f12de05d46b28495039212d42a38a10892b0d7c1b1891d0d5e125435a847b140e021c05687c48d5f24741af801b13f616a4568452f86ca0d7c3574469a01e07241b2835f002e11a415786b30b12170c2e48a290f1e3c64508446982da007450d84691362064c35687351422129c4fd84b5123a094c411887b093614bc503473583921e3c1138a2888d30c340c383f721ea25bc04380a1123a0a4c4fd86ab08d205645084469923a126c2348a068d5f1acc2c844ffa1c6044c1ae4317857e01b218ac35f01b635ac0bb897e857f403c39d831322ed01b652f900f039224a40368afd12660afc3c3877b126a24dc35886f30e690afe15f892515fa24cc496805b896a006c25380a507ee0d741e8805a857f24b457e893300da297c494900f03920f7c1e8835f06c60f5c00d824305162d9448180a3062e24d439d86b1059a11ec39a905512560afc37c89370d5e022c7b88315124e1de46648cc5191a206c0f083f1099620cc27f881511261794460431784862bf4499806d14be24a480781c906ca0d7c1b187070f0a1dbc3438931126e0c5c06d8f230e1e1ad4662808b12552d9657e84b512652bf652f892903921e043c68775126a24b449b8ec9029e2482036ca5f125207241ee836506be0d8c00b83d700362db457e89330f1a1dd43c5892d126e24c43688fe31d921bcc032806d124603ac49087231f723b1435e8927124a0b3c5b24afd94be24a45b6900f03920d941b186cf15fa24b43c7877b126224dc5b8c0650e46290a57eca5f12522db435886cf06ca0d7c1b1801b0a0a12d4052892b1206156458f87231f720fdc37c892515fa249a5b6c1c907ba0f4428989350a2a1e04253893296d7289c515876914512d960308c3e85bf007435c82de860b0c1477a4b61802e01025afc3df07ae2d5e19791fa8c8f191c32486431c7d191e71e86471cb1297e5528a5e96a70f4402a4b4993021df44bf4b438e1e391259dc52905ed2ce600d80a3095202a252fc30714bd2cd625a84b10085297e52f8b3387a208a402b4ad986ca0d8456c4a5f87a2297c598c22500ad297e0e4900f06be297c00b8e530c8639542d58b2fa172010252fd1770436265454a822506be005c52f8c58964f394c3248e3a964725bc50d8d53136109661b2835f003a16342c48259031d2c6e3b88a18962726b44d78771136518be49f856d139909961b283610c5e3afa0ddc5c9008d06d60dd826503691fd63fa817102e626a2587c9d903920d8453789d51e721e0c4e98b0d939e2c2e1c0849b13992c1e4e48b070b9229ba584cb0714de17244f34b078b8a170c5554b05960a28c43bd8a10960b1e1c3b78a1296031e1c3c68a2c95c32b84516878d14212bfe85a83f695fb0b3c579c08b19652bc625289f695d30a7480b4ae7945e1dbc51645cb867e172a572c1c915c21e043b78f65145d2b8e0e489d913ae1da43bf89db1eca273a56dc2a715b625ba153c96b054e2752570c7810f0e283a56ec8dd20a12b6e3be896c95b318b42d34ad786ca0d844e98f1512b92b561b28361142a3c544b345ab87be0d941eb83610b552b4e36886f31f71162e145858a959f26a44f9891514020a3c5674ad181163252567c08b08d12b364a7898895972af44b74ac986ca0d7c00e90930d66163a563c4b700812b1600e8f3715870abc0c74ac194421dc45124abf9caa36d41048c588d0b26544cb877d133109b613686850dcd2aee55d8a22957b25743c0896c957728843c089d295730e047184ab5a11a23ba555c9c913d21e044f54aa98b6a0112553c5470a9238da54ec3dd07a212bc54e4aa583a22a8e00b8f1c953b12d42864a6f94de28a4513878113a92a5600b83d7043601aa548ca91141e28443be8a0c952724d4498877d12652a465488a290f1228b2548c7830efe289a547c9e113d61e0c4f34a77934e1dec4d94a75930a25fc3b8898094e329c43bc878b145d266e3b8899a94e729cc3bc8785146129ce515876f145129c64ed877113ad29be53789d90efa275a537c78b0f0a28b2535c78b141d29a600b8042949f0f745274a638966246252fc04100c245144a54a5d834616ba16fc6bd0325072652f82df201e3a4c52e83d1002e015c0f08ec703e2360c6e781a103920e5402281d11d1d297e52f884b0341297e76781e114ba0f4400b83d721b2403c7728a63044e110c1ca8a5e94c7005c7d94a5f9d6201440e48de094bb0b7c1af80171c823b9472b42dfa01e0f441af836100ae3b1c0f081f103420b7c037802d191631ac6148c3d072e072216fc06f005a317a168c2df05a20b544c142df92ee0b7c4ec430787a2015c183805494b70eec4e44a57853623d2529c1610bd22e1a170c929136a0b844ec456787aa159a527c01b01d60bec0784a49973222445d348d587da2bf23a9c7a10bdd1c8636784b88b5709f42d58f5a8b53029c39090e283df163c0f785888a0309f43a985a8839f0fc4864889b08b215bc8cf8500838329240e781c1200e2352524c3b116c52916309879d0e75099e1338f7494871bcc35887930e6d0cae1958d5a947f142c81e4a3785221152444c08b1111253e4cc8781132d23d68bf81ba91db16d487748778d42) (ReplayFast.packedGroup 6 0x1b044eb89d914de267c3b485c7052241444ed895d11c62cf44028c4b1311035e0b780d509d601b452f81c906ca0d8c4e880d700ca05e44ec85090a16273c4e586ab039a257458a89d70ee6276c36887230376267c828838b02ee089c4bb41cd94be27440bc89d9201e0d7c06b80db00ca05bc06a806d06ca0d8c0e6831304b21c8c3fa8b50839b297c03680d502f2276428589cb0d5614244e7816f09d606ec4cf8175061a07344eb430d82de297c0bc89d900da035428489cf0376267c0ba900f0d621cdc37c89b506be232451941bb94be403c0e486bd21c61cdc4eb86f30ee6276a0bcd00f06be035c06d816f01aa01b452f81c906c21a9438887090c0225dc0bc89d70d8e1da43bf89db139e141c4e5822712ba087414d8989033604646a78b750ae605d44cf868b121a1b7446d88dd0aba164c317417994be403c1af80d701b618044bb81c90e2205bc06a806d02f2089c4ae417982320d7c6a790e302ea267a06bc16f01aa01b452f900f03920d7c1b089d502f2276453785f91c6635ac06b895d02ea05cc4cf85a912ed035e52f81c913aa1e0c4e7900f06be0f5c06b84b1087e2c9a0bcc509139e1ddc3c489db13ae0464521416f80da00740b78179061a06ec188831303290c36036801d02de05e452f89d1201e0d7c06d825903d6065212cc311061a2764300897682f3297c0b789d102da0354275806d201e07241af817913b21a940dd80db0e2218044bb825913ae1dfc4e7850713960c540c3895d0716147218ac9d102da0d9400e8361133e064c88785bd1042274c44b82bf8ac215f212cc179037605bc06a83dd07a2007412c850d0d6a300c15e819284b30d7c1b081c914be05e44ec900f0376036c3888de901aa01b400d85071396096479b84b5133e24340538af284b316e42e689d3161627220ddca5f02de27444ec86a502da0354275806d0392275453787830bf2273c24d8507139a272c225857f115621ec231417982de0354275806d14be403c0e485090a16273c4e5817913aa1ddc3c489db1486275a0bcca5f13a205b400e81790376275c79691ca83771aac52f900f037607220e6c38b20a105e652f89d10d5605b480781c902f2275c0ddc77313b60e2c37990510e6e1af44cf417993a21aac0b6801d162a16e40c989d307ee1584043857d10f211920b7c0d500da297c80781c906ca0d7c0b781790a121ae439b89cf0b121bcc4ed87770ee627542e189d682f3297c80781c906ca0d7c00b817914de0abc3598a9d037616220bcca5f13b2403c0e4836506be0d8c1b080db0e221c346f48b7902f2161458385c70b8616c44ae89d713a61da43bf829b033a0e044ed89cf139a3c8c2b6849d12fa26d20bcc9d906be036c3888df082df01b408c80d580da096452f80d5057e276206aca5f201e07241af81cd01aa16344e8846b0e1e394a06ac35f0392403c0e684ff062a1a1c52f80d50a5e274406b895d02ea05cc40a40d78b9e16fc2e989d513a627243c18b0c81ab0d7c0e4900f039a13fc18a86870e0e297c480836506ae0d844eb8a6f0ed2036c4ed870f062e16f42e885c713a627244e8838106fe0e0c30085f50bfe27344bb856d061a0bec527893f133e26d4686817902de035406b9014862f297c0e489d70efe273c3b489db201e0d7c3838a6f01b62af456889d1160e16c418b89d295a318040ba881592ee0c344cf4317872a297c807835f06c60d842ca83810bb227342d68f68839b0724807831506be1a1c3838a5f06ca00741b18361062e275c53786c70ed21a743bf89db139e20540e68b45157a2c1c2c285b105363c8c4e989b5033a0e044e6856d093a25f649f8a67121920560e4900f06be1c1c52f8a6f1686036a18bc1c9201e0d7c18b80db0e1e1a1c7228495803a170c2e78b44862f0724807831506be1a1c3838a5f002e27543c189cf0936273418b84951e6d0c5e52f801d062e07ac5628194862f072400e8317160e27242e98192862f00745878381032616fc4e9425980da0c5c12c835f0392403c0f8868689ff35ac3878d64862b0d7c1b08e330e1e38b2156c0171e4d09660e48785201e0d7c12c88150a5e2b4418a80db0b9e1c3c6b282ad12fa07946d943158a5e25fc50b84ff0c020c544d64ad1a01e14bc1af8ad112d625fc50b860102e635aa568d00f0a5e07241af80db0e1e359456884ff0c021fd44b34ad186be359480780db0a5e005c4aa897d0fea0ab478f835c902b07243c0870714be403c1af8a6f1302036c3878db303ca359212cc35f0392403c34387850e0e297c00e8017038a2d1412c8f3d1611125625a9038862f0c5c24a881495730714493c98302da0724516877514621b4414b86c714be29bc0328b011422403c1b2835f003a0d8c4b78191031e1b042c48fb91e4616c437489c5157608dc18d82d1033a06cc40088331e5e3dfc0ea8acd023e18c4460cf6512a120561e8881500ad224e1b2835f02e205cc4d88a1b0d82164240ac1c914be29bc11381c9145a1dd45188b011422297c5378815123a01a40a78951067e02c4294814280d3005c1eb806900d618c47b24815817a2d823e2c30d0d161cd60aa891c892b01b418b917708d212542d4c30d21c5125623481c906be006c1b089b1092a1abc7bc82bd0b7e174c5148a2313d61e3c50884b5094e126c48e85a913f6281c370c08b0702)) (q (ReplayFast.packedGroup 6 0x3ee40e382de830f07248078a5f00da035406b811702de047c08880db0a12119437986d10a1605b4275836506c60a5c3c6878b141a27c403286a10e463cfc0dd838b0db9036e0b6835f003a29bc57080db0a0e061c5658193052616c455d819d031a1e043f989fa831b26bc4fc8a2d0d4e1c44532418794de0d941b085c70b7a2aec0c388ad10ce1f2446e818d135e162c516418d8f0241444d84187830e1e044fd8a1b0ac21a842be4187943228b435282be8223047c0b7811702da035c06a806d14be403c0e4836506be061c2c4867f0d7229bc06d818d135e28b4573828b0e221c242c58ad9167a206c4108abb129e20cc40282ad159606244c081d5138641c419c811105950ab60cf81b2831b403c1af81c902de297c0c383650b121ae453780d70cfe1a6c08b816d0f021dd455c8a3103122cf4565882d129d061e08f816f022e035c06a806d14be072400e8193032a061c0c6822714dd06363c5878d0a12089c5064187823e045c00e8195032605bc06b80d500da07240c38509141e089c235418786ca0d8408b811f003a064c78a816f144228642b089af0d5a05b406b8a2d05fe162a08fc16f022e035c06a806d14be403c0e4835f003a0ab453780db030e047c0c68711039a2d146f841cd86ca0d7c89b418d82de403c03680d501ae0ab40c3811703da249a08fc187022e007408f86c103da06420c3d00f06be07240b78a5f00da035406b82ad14de036c08b818b030e2ae43c08a190c02260208fd00f06be07240b78a5f00da035406b82ad14de036c08b816d06ca0d8c5658293039a06342d8892715761e0438887090d96067457389811e46270c0d98237063620044198f2f1d9a3dfc566811f0c622b944a641cd803a2d147c48017207105be08b900f003a0c340b7837f039a064a1bfc36506be1acc1bf41cd80da045c0e680171e6e43d481c437f8b8616220b7c1cd01ae0354036900f039205bc2848a43062b0dfc3c78779142505be186811702da035c03681c9003a0d840b7826d032611a479c8785143e26b44b5819d05160b9c341430d839a045c00b830d15fe3cda186c1c908c6035c0d88315055e045c0b680d509d601b413684690f0a1e1c1864463822e3d74113826c839b045c0e681eb04d90c364d68a0d142e1ab42c585070936208c4fb8a0310f6112c231426d803a2b0c0ca41cd84da05be06a8117002e3cdc54e9038822f0354036816f039a438c08b835c839b05bc06b80d500da403c0e483d1039a1e0415687c500ad0ab60e4850906220ab20e6c16f01ae0354036900f039204640e68509055b1af47a38464839b07248078a5f01ae05bc036868b16c20d7c53780db145a06c40e686010ab905be06a806d14be403c0e4835f02de0ab41868a6f01b615cc51689af0c021c444c081191a9e05d41138aca8ae70ab40b7856f061a01b406a81c901ae2b8428386c514be29bc1b283630f021dd44d88a311e462714167811906be353c0ba817712de089c4c1430d855a035c06a806d0392142418684ff88d629ac506446b8f1e1e34513430d8392035c156806d01aa142423286d102de0d941b180650e4611ac3c689af09fe05d40bb830d0abb089c4c044ff86be0d146a7446b80ca072423286d10de63ee434d8fe3134e283c4c8846b12ca05d4416446b80ca1b443798fb90d360a2c36e88dd1e663aec113897a88cb11945098775141d11963c6877b145d0c364b2878d12d90ab606b80d500da403c0e482ad0a121ac4186826d14860c5415e89650ef625c218ad00f04da290c03680d50a12035c0e483df06be0f5c18a837f1e5a16fc70e86350c8d0dfe515877b14190c564b5878f12c909b636780d506ca0d7c1b183d70e462c7c0328e1d04d90c3615686b100da0354284816f0ade035c80781c906be0c343488b4f0e6e0c4c3fa430d8d621b3c1b2835f06c61c8c7dc8a430df229dc0ba8d4f059e26ec3bd89c6855b05bc2b780d714be072415689b105161ab418a830d12de2c8c0ba837f0b72288c0ce85610afa22b421fc80903650dfe1b0856f06ca29cc2eb8ec104610c3635680d705160354275806d03920d941b1837f0a0e27ec1868a730936281c225846310fa1f2475d89830d5e2a74791891d138a0b3c7b8437f83920f741e88a110a1a1e3c35a82bd14510c5606a83dd07a212ac258850c855b05bc06b81c90f0e0c54156837f134d0ab60d882ac870706c40fc437f82ea162c18bc821100a06d218ac16f0d4a035c0e487870f0a0354275806d062a26b4506849b0a0e280c4fb844b08c621f43e4900b096a246218ac16f0d4a035c0e4878701aa13ac036900f06be036c384830d12b2259411a8507093625844b186cd0896118c43a887d0f961f242b9858a861b0f741e882bd0d6a14342588259896a29a20b7c0d701aa01b452f900f03920d941af801b06c205e40b781cd0a5e286c4d489670f0a1e1c50b8a090b7a141c258849b142a12d44f989e31402245405386e0839b0d7c5378acb039a286c3c08a18839b171c2c6417986ca0d7c2848179234a06ee504878d143105e61b283630d9e14bc504878f0ef6285c5b88a1c82df035c06a806d039205bc50d89a90f021e1c3548a191412141c24d84b5159d05be0d88a5f201e07241af80170a5e29bc87e804481af297c80781c906ca0d7c0b780d70b2216b42c6852f0d72) (ReplayFast.packedGroup 6 0x29c28d808b0a8e33720c1c37f02de286c036801713d60da40c989fb0b9e3cea0b7c37f00ca05643a081c90eda05bc50484a7044212d41bf89a90962005c0c185cf008d060e25389f3122a0a3c4f1849b1402060c56a82d1870209ea0b7c1c90eda1d041ee83d106be0f5c00d816f096e12c42e684ab1226127c79b89f10a1a14b44d380a70116338c66f87450e1e3f2c32b8cec82df07243b68159002e05bc12c89f1095e1ad43d480468307005c0d8804682df1bac0e4876d00ca05643a086c900da11641b489e102de16e42e789e512be08844d08175051a06740368369087e060a110c6cf07be0f7400d84b50d6e3ee4382832d05ea158c05283f6830722dc34a8223131505be036836908b21a941bf80650d9e07241af801b096a3cdc24d890f1342029c4ef82350116112c0b7887d0cf6119c2ba85710e263f2c0288183197905be147806d06d21f24174822912f105663a080ab00da07244ec816f0ed6129c4ea89cb022f0dfc25889d101ab0da44e440ab80da07241a180ab0e821dbc0b780d514e612c4253837f13d627ec1b48a1a815702ac51881c9022e0d0c516829702b2286c34f822104be22bc46d86dc844302ac51881c9022e2b841a18a2d052e056450d82d115561264503869f0d8e3d9480f8951138a0c7c11b80af104e0724537836506c2066415285af1596088455d42d1945a01b40e4836913f6405c46d88e7115e3c5c12f8f6512a2407c4e282d10922281a168c6c7015e20c415ec1c906ca0d840cc85af1576067c1c08acd090a14647a5425f94de187c318862d159a2aec0cf8f7482b307241a18117015628c45708a2d052e056412f81f8855b16c456c42a594de06740cd8abb04ca2b3212fc1c914de0d941b085bd1576097c110c19f04422b3212fca2d03922aac537836506c216f455d82a5055a097c4fd42ad8d421b7446d88af1e2e127450383810b3a234430f88c0854b28b40e48a6f0d8e247412f89fb10ee239c25f83610a4e15b417b895110d2271212fc5c706ca0d7c1b186bf1e123c8c2c78611138a05b40c582d1103a26c20acc0ab022e072457084b30e69045e0558a3103920d941b1836102b20abc3598f3906fe25bc7918a23022e0a4c0ce89c50d96126c25a82370636281c48e80ad20dd0566055806d0392286c0ac825f022d05660558a1b00da0564508825f896227ac1b484a713f505660558a1b00da097c2e689eb06d227ec257815884bf02ac0c989eb096e05660ac891c83273cdc50d806d003a0da44fd86b5057a064c59141bb8d6a097c79b40ab83920d941b0878702a60bfc05581bb125a2c1408b8ec1167a0dfc505867f0dfe282415e89bb12ca11ac16a8293033a17344f082ad10e6269c12fc2a50142097c24a8260837702ac17f806d094e06ec23484b104ca119424d833d0c622cf47b287630cfe1ba437f8519096a0af42848449063e15cc4b089f5122227bc2ae89b88ae70da44b38a15122a28044de855d852606740568381046e227a284c95f13ba278c48789df136e2794149819d0d4e02b4366844b046e0c6c85e4469837607243c2806d063b063423441bb83921e141a1836506c60d8415786b31e7212d41bf8a7313ee25ac48c8a1f09363c8c35382930d96067450189c1089602b411b831b05aa3cbc135881b110e3dc424189ad07022c2479b40ab85fe07243c2806d01560c7425381bb0a1229cc258837f08c914260e4878500da0f7c1eb836109362cec7b282bf0dd212d425885091e720dfc31c45098c3e14244f3895f13ba278c4ef89b70c5a1a9c225823711622792284c18d0c5a15741b4899312ce285448a8a010a1226f22aec98d12c227d448889ef1372142636580ad0ae506ee03682af0962119415f867f057a3de40dd89e688cb27b450e836913f90c760e4878700da0d941b08b05022e26442b6831d13fe1b3423282af1eba173c7bc85bd1412269c35a8a0b046a0a2c4f8819f06d2278425b8913015a4332232c1c9022e25942358293033616e42e185cd141628244f083811e36166a055c2ff03921e1c2328117132225142848965015611ae2ae8a0906ff0dfc23540ab8392045c582836506c616e42e68a0b13c21b2c15684af0d6a244c79180ab137615ce11b882e8abb15bc4b2801d1e6e064c6a989a68a130c740e4878700da0d941b082af1eba173c7bc85bd1412269c35a8a0b046a0a2c4f886cb033e0da44f084b71226402c0558edc88d70abc2e18ac888d312c44f3446585fe12c4232437f8c220dfa232c0170716011403682af094e118e0a78449928e0da44a1438b829e250217dc2fb20e10bfe17f81c90f020c360a7894c85ff072406a8ae1068629bc3c08361067e2b9459d85290ada3f1431889c3140a2aec4638acd1d7208dc16a819f05fe246c14a80ad105220dc88280d100d301a409e42ff83920d0c5378ae101aa14a419f80b100d2050a165c33f08910afe19f8e28855b01b40e4811713e2170c0eac369141106ee03682af0b9e063650b836913ed061e361847a82df2c144ed89d90eda273a08fc31513b61ddc4ea4117822e28a43c78a10822f1e143c38a0c82231af456940db88ca3faa06bc3dd003603bc59d80ea81ab2b9c3c08775146101b603680f316a501b652f900f039201b406a80d7022e05bc08f811101b6142423286d10de6061c507846b00ca))))) (q (q (q (ReplayFast.packedGroup 6 0x51c7998adc830f045c06a81c902b2011c06b877d00b60aa414f834f123226b482888dd1e66051c16d90711381051e4448af0822f072402381170d0a03540ac80d709322814366805b066602ac1e88b53060e015c1c78563044a42e41448adb135e246c17d819b046a02b44e1832320dd045e02d83d10436015a06ac04701aa045c51389e900b601b40e483df07a20f5c1b0838312da08942218b490c3617f40e890c4822f035402d81c902b2011c06b833301561a743be8117060e0d5208bc36506c20a9c7a2819b033a1a147608a1e81af28bc3be8a2a81ab016c11581f880d312c42324047808e12c403440d38fea259c4ac817712a901a612c804780b601a435a85ef03a2034c03484af002e011a034c1c900d2034c547805b055605640c986cf06660d5407481fd003a035429781eb055e437c13686b311b22d4a06ac06d039206343c181d513e1034e25b805b055612ac0e4815900d2064c1998355003a006c06980d51e6e0c0c18085d30b9202940c8835c81ab269c3c189ac81a7090c02d82ab0392056403481930d9e0ccc1aa80e903fa0b341ee83d10036143405380d313e2244c506808b01aa06f4387892d071e0884136852f193e05dc50440d599c217e450485c919bd034e354878313ee246427888890116208c43d849f08ce280a034cb3300b702ac03481c900b6273c3c189d505a2055c486405b80d202ac02d899f0e6202ac04d849b139a129c4e5806d06d227441578b0f12ba12d4146827b1219026e25389cb022e01b2034c0ab00b6267c354823502b2276c0e4836306c229bc4eb877f0522273c03482f7136a0b6c04d89cd0ada123c24e893f092209fc48689cb0ec63f147b886311576206c4388acc81370724055815913b6016c4cf86a914de275c148877f139e01a417b89b505b61bb4069809b15c60b2c31880d1159a0c8c2ab8f7e8137034c05589d7039205644ed805b133e1aa453782910efe273c03482f7136a0b6c04d8aab00da24fc25489cb06d227441568abb0702234441286dc81a70724055815913b6016c4cf86a914de275c148877f139e01a417b89b505b629a404dc43d0932157c4e684eb0966129448689cb01163dc4233887b104501a605581c913ae1dfc4e7805b133e0a44354823502b2276c28c85270a52273449f80af013626d416d8069121a034c55580d7114a035206bc0ab13ae0a444408f331ee2035625289ca81a702ac4eb82350522026c4da80d3110e239482840d38156275c05786c7039229bc0ac89db090a0e044e98a670c5a0af204dc0af0156275c36381c914de05644ed836506c61bfc791901f167a187c3168acd15760ca40cf882b04d622d44438f75114a274435f89ca80d302ac0ac89db0392275c3bf89cf0a4e2734294893f015e146402d899f052212a443f89ca80b7056405589db0da207241b283630476016c4eb869d0efe273c04d892901aa3ee479186e9136a0b840c389cd00d21464294893f01a602bc0a28837121a220c25488a5139501a6055815913b6016c4eb869d03921dfc4e7809b01ae29bc0a38069127d051e055805b13ae1a740e4877f139e026c0a38928830f056405589db00b6275c34e81c90efe273c04d892906c215b424e893f028a243206ac0ab00b6275c34e81c90efe273c04d892914de05644ed806d07ba0f4433f86c30d820afc4e5851513a224fc27b8369155610f424c855f139a146425980af09020224486409b8156275c0e4815913b602844e5809b155612644e680d50cfe1b0415f89d1127e02bc259890d053a21dc43f88db0a3222bc12f875c81ab275c5558499139a1b1c537823b0da20d941b18fb91e461ba44da823701aa2c1c2e885bb13a22b2c55d85610536164c21340d586c60d9479189b5046e1b4411d8fb90dd212644e68a6f13ae1b1c56c8abb0966243414e80d513a2158443b859311b9035614e835f22a205b40c58acb054a1f940db409b815602844e589d7039201b41b2839506d2026c4e886c107fa05b40c58acb054a4302050c35f06c602842838186813702ac4eb81c914de08ec0ac89db0da201b41b2836306d2274415686c10b8e2aec7dc8f23159626d414d851d11c6201406a890d01360a8c130816d214d03560e48a6f0b8e2b2c15280ab13ae0a6c363835f14ce06dc49f816d15c6194c2d6405b815601b40e4836100b603544ea8783139e129c24d84b50962272c4e6890d13920da422580ad13a20abc79c8b0f12ba274c2418299033a221440281b881ab3cdc036837f0b9a06ec06a89d080b702ac79b81c900b6273c3c189d50b9a27241ca80ab002e0b447ae804681ab03544e542d186fe274403684af13960da425b89c8844325ec3c1897e832728ac3c18a1282df005c115804082b3056405581c903261da44eb874102de2ccc5b54193839205643a0816f16d602ac59989d88307005c254804282df1dc43b58a2c82b31d040e4815902de060c253819304420ba44d8806d06c2126c25884b5140e27ac48e8369051e286c79c82d114450886253823b04410ba60e4876b02de060c253819300da0d844d6849b096212d450189e7123206341478f3905a2287a0c9c9fb0ed627da0c1c1830ed61db4506418394521ddc508416f8e8207241ee83d107ae006c0b78183096e12c42e684ab123a127c5088f3713f61434503852d1362) (q (ReplayFast.packedGroup 6 0xd8436988ed1d7e1a6415589910dd20caa181c64107be0f5c30f86350c9e16d415543018c820d941b183611886175434c86e90df203944dd8991064e445c75f42ff85ba031c350804701d20bbc15e82f505361ae435e8a09134e0bee0ba88f485eb1dc43c48a12857b1a840d8879903f22b4c0e486b90d7a0b7c3c48a09134e05d402886330579031e17782dd0c823d8407481b108b2011c00b8a0f0872031c3cc833303f23ddc56986b90d7a0b7c50c89af02ea014431988e9132e08bc60e830900c225348a284bc818f0bbc507843905ba19047b080e90362011c1b28363145e1ddc0e482f50da60aec06382f71026177215dc36506c20aec2d340c785ba0d7c3208f6101d20bbc5078a2f0eee072402381b108720bd4369871908b20f441b28363003616d450c82f70d321c9c35e82df135e05d46bf8d791ac60d342fd845f1302325c0a88a95014e3ea44a680c702750bde1b283610dd21be419589c3132e0c9c6b642f5945e0d7c0748641008e0f7c1e8836507ae18d45108621179e3a3438c85d50d723b1c2c842ef85ba06c40f742dd85c20b72174c99b13290b861e88b3080cf0b840338a2a85c318943138a1e85bb0b74023836506c60b844b886d10de607e40e682ef00ca0ba434c88af0d621af446d896d20a22562177c96512d61e240f7896c85d3187c37986d106ca0d8c0328fe30c5a1a644ab89690d72067c7ba896685c3011c16e82e1039a2592170c76700da1dcc3bb896d12d60dfc0fe89670b9a0da44af42dd954a011c0e487a50f4e3d843cc83d116620d841b282bb0b4e25ac4b8896512d2188421c8e8c83730a6c0ce866503710b2e4e5815312550afe488815513950af6507882d13210aee1ef801707ae006c1b081ab108218d2156c8f11b0d0aae1558a0d086a279a155c4370872278214ec36506c22972111c14f128902e61b183610172123a0c4c29d052a275a0abc18902aa055c4e74189921a056c489406b82aa247a023c06b008e0f44113805680d7011c0e8806a82fb10dc51e406b87be0f440c48617008e06c41b2835f002e0f5c1b08f1522ee0784112821900d618e41118e5319063abc76381f100a237740fa80250412058483989991312203c173817c8447011c8bb81890446285c10c899506c20d9478a83d707be18e400b806b06be2afc0e291bc84470f5c1ef836106ca011c78a9177043218e400b806b044a06241118a1b142a27444c98623190a01844a383d100aa07c41bd8e2105aa26f2111c36106ca011c78a83d106be17e451189990c46395476391bc8313011c0e8804707be0f441af81890c363d8a0c4c04706be0624807858c83df005c5638044839b005c7958b6082e7086c4c840b381622f72033c6231449016e0b685f10b21011e00b8f1d201e02ac0b68067008e0d941af801d06c6005c1b0858d22ee02cc07480450082032425b84b3095a1ed43d5821b069a00f436886c500b61a640d7874d0b4d02ce8bb80ab06c20d9403380470cbe169c00b801d043a06bc114806506be05b42c68363008a010425680cd019e12dc25987af0da2016c3a786990d8a07c412d40ab87a23b1c028406781662a8c02880b30156286c0338a2d12de05cc0ba8983136207c487140b387a23b1a055c067145a0f7c1e8836506be1acc05580b303de16248458ac4816702ac0338a2d002e172476c40ab80ce28b4359836506be005c2c785c90089019e4b7829b015602cc3b380671332066c0e68231045e0d441a98b7b13623d3c6c341cd8ece0d941af86670cda16242c6869b02da1ec2033c0b301560d7c00e80670cce087433681cd031e1632033c0b312de0a6c36b836506c2019c10d87ad1d82288c0ce8f4f057625ba033c96f01661d9c055829b07be0f441b289830c36088c033851f0d3623d2033c0b304660d444b783d107be186c4c182230ece02ac14d86d722aa1b0403387ab055627ec35088f48557005c25488ee80cf28a43b3829b06ca0d8c1b0879b1d823c8c7b08a111446271421c819d00f2019c16e8809126a239c831901913f5088e0b68892815725bc50d80ab133205660cd868e815725bc50d86d706ca0d840558767223a238c46781590332067451185af04ca3b0430f8a290f5a193410d85fb1305056650d896f0dae02ac3b3911d11c6201414d81b88157286c4b78365003a0d84055815913b228c4111821b1d8217544c1819106490aa61f087608327041c0c9411f8a72047a153c6a108cd0a961f8875e85330fc43344289853a1b720f9c1f30e5508561ad821484f700cc380426d87de40da135c4250fc1098618988b284bf1a8428e42598a9a313a115c7a7073108861f98d1483fb1ac43a9403b884a00ea0fcc3332331011e38380468023008400840f581ea0f1a0eac04d0e2d06f60f287028377008c22e41b787da42c20c9c3f11ab106361f88f92830f0f545c2416f8bb63fca01ac3f10069051e0f382ee828b0fc47f241178e663a3206ac35b10bd02ce0238017015627640ac8a3106660c1c597405b802e4622023c05b0392011c0598b33152102ce06a84b30165035e0ba8a1c816702cc0b7805a81670354023805b02b2072400b80d70666045c3be8147135a158c54984b3123205144a58f650a5223a40594147822e03540e4877d14c6045c06a81c902b2011c06b877d00b60ccc0c38355059a) (ReplayFast.packedGroup 6 0x1cb41b2836304761a6413a86d900e211d46cc407187ba0f447d78f588057011c01583d100aa3ebc02b830f16c100ae807811f0a32006c06b804707a2015c02a8313013a276c06389d70de612ec4cf89cf0e760cdc3b387950ea2272c6c38f6113aa236c47188e5087222bc78b87d5119e22842a5815109de13b449f852b139a112c452847f005612e44ea89d10ca224041ca81cd082203543e7885b070e447c5448070839b0eec746411f8036035c1e88057008e0154189809d13b61bcc08f873b0f2a27544e78439066e272c3b3899f051e236c4718f17119e07bc30f864e823f006c06b899f008e0f4402b8055062602744ed80c713ae0a4437984bb13a2273c2f8861313aa10e408f81c908aa07344718277119e1d9430f864a818f1bcc3589048813b006c06b8251136a273c1e88057008e0f741eb874104d2184c06381c901721ecc47b88df055614b4052809c84d31d0400d80d704a226d44cf89cf008e0f4402b805506260f741eb873b0ece02e447b88df055614b4052809d04d10aae3b3801b01ae267c00b8d8713ae127c2518042813b006c4e7804707a2015c02a8313148a3d844ea84391cf20aac04e815685570d7c71c801b1396117c66980cd02ad0a3e023873b0ece006c39e86b104d3361c4eb40b98de20c9c3a090f90e9202e449f42518036273c02383d100aa088e12081f982a224fa06bc04707a2015c02a831302b6269c14580d703f2291450786a30db6239c42488a31376090411141f981ae0724128828b008e0f4402b805506263d84506826913760c6c1678803141e1ac43c9873d03f2284a134c0d70392094402383d100ae0154189801b0df209a47de40d7808e0f4402b80550ece035c02dc0e900b509a6023879507a2015c02a831300360ce48d8422b845626b2128c04707a2015c30980e9039907e637481f8845726cc0fec36506c203943a389870c3e188475f89aa83f30b3c451807903ea210c322910083df0d8c1b087651c1609fc49f848f2242273202dc01b008e031c02d811e839b006c02391b70e3106e64ba8241127106ce4d782e31301067635089a282e70c8418d89c682e30d941af860f0b21047e27f89cf13ae1e244ea40d786263d32069c01705a20102063c11f062a273a062c61f0c423afc4e940b98a3202e405240ab8d9e1b4406d40a5939a146c4ed409f82b624b202dc6b115a5006e5a980470036403c115401b80b6027c023830b003627c4285900f0e75016e04f80470616006c3b387a50f321e9c3d0834d141a284c4f88a0f20c61aec02d809d134e021c489828f1b0e1a8c46d88dd1ef63ccc12880a5113a26ea052c6f105ae03940b9897a813b0274052409f87a2034c04f8f0505c22d8204fc3d100ae011c00d809f01561d9c3d089f9018e031411288f70a1e2582069c01b008e3d4c05289a3013e02ac3b387a113f2361c46d8f7b018a031e0a88942818b09044dc90fb0a32146c05c89ee8157006c0e48b330155027e023830b003627f43cc81c91666403c04f8789148627e2055c77713ed029635d805a813f27dc51586f3147d016e1af83630a1611ea00dc2dd0362005c02d804700363ebc020401b808e016c7a9845900360294062803c80b70f4402a805b05ba011c1e880ab0ece1e943d089ad144e0a3404f88e3100a015c10d8c4b132902ae59982dd0362005c020804706164514055805b1296054450640ab85ba06c40e64067836200740c7836506be034c35c85910c1e26b40b8897e80b70b740d881ef05ba011c02d80e9018e02ac06b89af0332019c48d4199862e094a033c2dd008e016c3d380e9018e02ac06b89af0c820a3403383072171019e1b2836104fa0c641978b5f06620ccc4cb85af129a066c0338061102e06ca06bc2dd008e016c0d8801701ae09fc01e804081af1e9c18240ab808e0b7402d87a701d2031c0e4864105361dc405580d70d7a2b4c3fb82e9065e0c1206bc7a713660ccc7bb8ec91e0e14640cc40ab808e016c3d381c90ee20b7407480ab018e190406b86b9033a0f440f08056833b1e9c0d8819d066607e47bb8f070c66146435090510fee430446d898f04d23c5c452419d839226143fb821b05d1035e3d381c90ee21a8407480c70c822b4c3fb80d705d2086c4c240d795a61dc41b28363218220740ce82d71582271c36986f90d31031e3d381c90c820d941af816d221a031c06b86b90b222b4c30a8b1302e229d2063c16d06ca0d7c4d7817502e228644c086b9163102ae16e804700b61e9c07481c903fa02ac0b6910d018e1ae406b89af02ea286206bc16d221a1e9c0e4864105361dc406b83331eee3b247838519033205d44a38f6f1401066649e8f6f1349035e06b8b12818f05b4320836506be2b4c2c78b1302ea2c6c50e405b85ba011c07482ef018e0a6c35082bd05ea23d4320804705ba0d7c07482ef018e0af402d82bb05ea1a841b2816d221a45340dc8a1502ea26aa02dc2dd018e1a84023835f01d20bbc15e82f52236238c467836500b610e432885f1055605b48d282ef008e190416e80c701d20af417a86a100b610e40d8829b147a187c1b283610baa16bc0cc8f4485571a8452b405b85ba031c350804706be03a417782bd05ea446c47188cf100a236c7bd829b03620d9450982ff06020c0c1558a0b033a18840d9805b0c990aae320836506c6))) (q (q (ReplayFast.packedGroup 6 0x26cc6c388e71092228c4e380c5063e254c1208153126d03166c388e71092228c4e3829710060b940a789370482254a05cc0ab0ece031406382ad00b600ac02387a30172034e4e08153029e24c4120894a817302ac02d8321052e01c43b383d10c421d1c6c388030cee236c4578599033e05540a7805500b60b8c05587670056011c0dc80d3017212cc48540d3848218f449d40c780b6011c4ce8153029e2494120893c818b016c19080ab0056011c3d187670de2031c4d680c503f9031e14b82cf1005031614b88f711f6237c42488a302aa242436d84a9033902ae038805b0056011c3cb879f0f461d9c5138a2f0c420c8405589af018a270c37891031145031602d802b008e1e7c0558797145e0c8403887a3144e18841eb83df0b2a18d43b3836506c608f437c80c705fa18f44cb819f018a1a6435c8a19114e447c45b881900de082a063c6f9047a26bc14583210ece0f7c1e8836506be0d8c0d98981068e211c421881f1ef63aec3a38a190ce61ae4127869902da2e240f98590815700ac02387970f3e28bc03887a3144e188402d876706ca0d8c11d86bd0156270c37c82f90d32031614082c481570c84378874711f62124069829512363ebc0a9893280e3016c01580470f2e1e7c3d1876706ca0d840388a27145e288419082bb018e1ba437c82f7138610dc06289e9135e17044b682930156034e1a382d302aa24cc7d7891a818f00ac023879f00e22884369836506c6031c4d7823b0d7a1a62063c02b008e1e7c0388a210da6016c3d18a270f2e28bc3b3836506c6090c06289c3047a1c7438c86990d722864063863d036623ac4c040c780e200ac023879f0f4628843cb801b07be0f5c31d829d04610316190836506c2228c37880ab90863dec88387471ad2265a038c05b0056011c3cb87a30ece0d941b08071143e28ac19080ab135a361c46d88dd11ce3dec7998849018a031c11e8279138216bc3789116818f011c01587a3135a1e5c369805b0ece0f7c1b2836307ae1a6435c8a171d7625fc45189c10c7a18ec14e80c6818b016c01580470f461d9c37c88a3138102ae023802b0f461e5c02d8a2b06421b4c14b876706ca0d8c11d86bd0d321be44e086df11ce212404fc34705a605544988faf123101c602d802b008e1e5c3d18767013e01c405580c501a626cc4ac832101aa26a488e88db02a6053c7bd8925127a08ac12086f11339035600b8aa881a71b4c062805b052e011c3b3836506be0d8c3518d8711ce212445180d30d7203a438c86990b221be40b688f512b5034e06283d100ae016c3b38d8711ce212445186a3052e011c063863d12b60bec4de40c78056011c3d1801b04610316055805b0056011c3cb87a30ece0f7c1eb829d0b8216dc30f863b04320a5c06286a31b0e28f446e84371e66278c75d8978818b26a44d0869f02f902e614b86a3059e28f421b89b6815700ac023879700b61d9c04e88db1ef61b4c35e836506c608ec34c86f902e61ba41b0815302aa053c0558faf123e03943a38d69120d02ae37489371206248407282a301621bdc49140a1814212a448140a58036011c1658faf057d027602d8297013901c602d802b008e1e5c3b38070813f016c01580470f2e1e8c3b382bb00e3289419080711356054c0aa892f1f5e245a04ec7670dbd01c614b880305ca0b3c49789bf0482053c4a4405b80361d9c023802b0f4627543cb89db00b61e7c4eb809d06ca0d8c04f86990df226d403888f711be0f446c3899f09ea272c0508054813f006c01580470f2e276c3cf89d70f4627543b386bb0d721af44e589d1133e28dc46d88e3115e3dec44b8071136a027c4e9911f131218f44bb81770af5027e3b3801b0056011c3cf89d70f46275435e899f0d72274451b88dd1e661aec4e5805b0f2e276c04e871906be0aec04f82df12ba46b40ba82530966243204fc04700561e8c3cb801b0ece27544ed879f13ae1af44cf86b913a228dc46d8f7b00e226d41ef83d107ae0a7431d863d00ad027611d823d133e26d414886a300e2444c47b40718de20c9c1b2836101ca1d1c062898880b7006c01580470f2e276c3d189d507be0f5c1b086d50da633e44e689d30c422ee45f0838114b500ae00d8047013e016c0e4802b0f3a01c44eb402b808e00ac02d81c90e361c9c00d836506c646dc074869880e3006c04f805b039201c44cf86a30522011c015871b0e4e273c1ee836506c60f5c1b080650f2a1a644ed86d50da63e6c4e680a513a62ecc04e86db0702236c4e48f7b095a02e40d382231369016e00d809f0056011c1b283630ece02ac02d80650e46031c06d89d70de62b4c7f18f3f0d761af44c489d11396267c069895d02ea1fda069c09f00361d9c023805b00ca031c06d8ad306ca00ac05583630e461bcc79f89d10d7a267c4eb8fe31312273c1b085bd13a6067c82888db115e3dd430f85cb03f1031e02d87670036027c0238b1501a5027e0638345018e006c055802b008e0f7c1e8836506c60f5c04f80e90e46136c0fa876700da011c1e88ec702f215e42d240c78056011c1b2836303921c9c38d80e90d32031c285809f82a6027a063c02b034e0724038804707ba0f5c36a828505021b3c3688f9b02b6269c4f88a1313fe283c1458d870a42236c4a28833048226ec09f82cf02cd027600d815680e3011c015871b0e4e) (ReplayFast.packedGroup 6 0x403c677418b831630d20dcc473212906ce3df83cb21c906be016900f17f1069e0168c72834700b45f3419f81f601dc0268161056a1eec3f588f28317062c6104199885206620cecc4d184e076461d4099802a00bc04c818e83370eec5b1419989c217b40634191850a0a0409d8f9c831707645b4405b8802016a0c4c285050204ec298418391963f62085c0cd00fe042c7ca41818bd641120bec5e503ce00d20bcc02d186d05de0168c1882eb00b45ff417383e205c6086805282cf00b462d4159805a30920abc1850a65038600580e0806b1c541ff90c906ee11642b78ff90069054e38a80a482871c547d140d780fe2cac06b413f885235247cd411f90da21ac427885906de40241c34111820a1f8a07bc0f71f6d03ae0f591ee802f005c19d40bb802e02ea072c0170de9036e00b8ee281af005c5be40d5802e3ba2069c0170301031e00b83e2803f005c00f40c5838a45c48fb905b002a3bac7e840c383c637da05cd0e1242d02de2b780a4816307441d98511009102be3e688590aa102962f281e3014902160e28084815b09247b580f31df607841ff81d10766435402490c90ade02f422c89730ff60002055c397173d02a622f84fa814b45a44b940a3911e1f6c00040a183c625ca04fc47106f1027638a83eb0c120ef445d409b834616dc79a4097a0460dda049c4e71015023635f8fe081170e848798e2716ba3af424b8bc48113005c03f907f01d62cac0a18273016202dc830825d0145000604b8001012501c6150818b22a501b600b833d050d01ae2d98f3480d300c40d74067806610941d2838c80cb02a425680a280b704642ad40478daa1c82020cc4902262fda015cfd500f1007603c83971bfd006e1468872802f006c02d81c90056011c00e80170962129403240178056005c7c1801d0036016c0e4802b008e0104032c9f90eea27f4764814f128501060c1802a803b116400d805b00da0724015801d008212d4032806708ca1dd44f483691431019e00e80470056006c764838b0056011c764845900b601b400e806508c6006a032c067008e1ae403480171db205c2020ca69003b006c01584b10966007414a82971235007600d8047003a010435c81551229010600d806700b60724023836506be01043ba8a190c1e17142c4404180ce01940238ad30082171450e404180ce01940238ad300d2287200ec6ab0036019c015804700820074046808b1206246c13086dd120a23747998eba803b0104043856f00ce00ac023801d00d626bc48d86bd011224cc13083110db2098c150819080d7006c02d81c90eea01ac0aa801a80d7019c03280471212044448f40418036019c0328047008201c40358ad30d7a0554484406b80b6072400d877500d501c6038801a8083006c020807182aa246a020c6ab0036016c0e486dd11ba3ccc1a291228037019c02d806d0056006c023809b13ae010434d86bb0d721af44e589d1133e0da414889c9087a126425986dd139a243446e80ad01163d5443f82a70a3213ac2af40418036019c02d802b0136275c02080710b8a274434f85d112ba0a6c2dd89d300ca011c56989db0392129424c84b30dba272c4e6890d11b602b4457887f0e8a22a2038c0410036019c02d802b0136275c036804706be0d8c4e4807112ba171c4e883691396141423d84910952021c4e6890d015a06247a48ae880e3006c020807113a6019c02d802b0136275c023835f06c606c414d85d902e205b4853880710121f1c473825f1396141423d84910952021c4e680c3121901c600d806700b600ac04d89d706ca0d8413285bd0b6226244ae815913a1010600d806700ca011c56989db00d22744038801b00ce016c015809b13ae1a7c36381c9002e12944e58499096627344868041089602b40c48289036221fc46d8ad70e8a1d0c457856104ce1f2a038c01b00d2274402d806d0056011c1af8363002e27241b489cb0a0a3dcc23d406980ce011c1b2866280cf016c036802b0036027c03489d100ce129c4e583690e61019e00d807100d2267c11a809f13a2019c02d806d039200ac02383df07ae29c44eb86f31d921b1c148809d127e272c1b489c909322734057887f0a3241447ab82c311b60c6419e85ab1eb63cbc4c485c103362572034c09f00ce016c0e4802b008e1e2c07480691d922b4c358830c80d3016c0e4877900da00ac00d8a71094e01a204fc06700b60724015801b008e005c35c80e915a629c425a82af0081019e00d89d5008e00ac02d81c900ce289c3ba8a2b1d92053c4a5409d80b600ac02383df07a20d7c1b186bb0a0a11ec7fb87390c322ce2033c05b00da00ac253831d008e00ac25a891900b6129c4fb86b10d9e01c44d6836506be0d8c157896b01d2066434c816d00ce18542d6407180b60724015801b008e08ec35e8ad300e227545158775144e12d40aa891880e3011c35e823b15a6016c0e4802b0036005c59a8a7080b7011c01587a300e202e435e823b00b602ac14b83d707be1e5c2ca86350ece0d941ab8363018a0c8404e8347059a054c0aa80a1014a1a8436d88db11c63dec467809f0c421d1c3a58a3d0c9a1ba437886ef086210cc34c81d50be21cf44648b4c813f027c069409d908e237c04e40c58172016c01580470f2e054c0aa89371f5e247a04ec09d015502e6055805b0056011c3cb87670172)) (q (ReplayFast.packedGroup 6 0x5de01080d380de069a050c06f188901f6016802107d6000403e81ed01a603641d380a1018a05cc0378297180a314461681fd009a132c1ad886081a700b4096407d81b206d401691f9014207440748001077647dc02291c5166e2d8c037802702ee31445f6835b01a6045c0b9807d1809034e000802d17da040c0bb871503d2092406984e3026a03c461682b102c20bc2069c02d0002034a0dac02d004204b6000806f18a90366016800100de3162050c001080e103462840938cfa1a242c88c4280430284214812d09b200b4200914311923b1c0c8802100de426c01684d90126074432e854d0369024e0bc805118ca0b3c62440218802015c0f080db0bbe23248a1805501e63b1c77e802d000201bc60c8c3f012630145f68c2d056a01dc010816103be203c40887db0fda023c0a480d8836b066c10992150eb503d61f582ca8163043c28940a1a286426c106802d0142232477e80f5036a02c40cec397033906d6200805703c23bf4464802d036a16948c0839700de31020dac35903a200b40da8207072a0114013806f1836088c5f7420780de0a9a0dac40b06b2074401683eb072e01bc8c0825302ea2c8458e8c150ade15dc2b8883509a613542a683bb23561f2c61488010a9206d455640f58002045c07a806f18b9045e000806f187d03d6000820701ea01bc62840f5800200a407a8c18814300b421788c91dfa100402b81e1048e028408b819d80de0672050d1bd005a094c1cb80a084a72e8c45e885107d60dbc8c0806f0046068a123c02d0002091c0378c1918ba03d65f68c2d01ea3012123c0011be1081e000806f01a7314460c8bed185a0a6c6024093983239c461f408d884a3e5c2d18033073a0a14470859f07fe226c8648587011a09d40498af501a5073e24688d704a50006302909707f605fc0168001201e3bec1d88af51fb6226c32a847708de080c0e7806f201e320a101c3b103a21974707905b0b02176c018802f019e423434c88cd23ca48043ac82c104620f6c1a68fc0839f0fac1d8889b0ade2bd432a8fdb1df607841ff805501e610bc0bf802d0002403c2b380971e1e035434485650382098420d8251040e080c38a8035039e2c42103c06f18e5073e1e581ce8407068439f84dd16d103ae32f80ea83f301bc63240b180de31a2000c3fb000102866328051199e37046ff80758142030a000c02d0c0a000403780751889028689580a080eb31cc84b81ef186602c40568bf28003403c2a283e9000201bc77d8c89187607c40fc8c85076605f2000c2d300ea19140378001190501d61698efb1ed607840f880f300de000464185e1186e31242a283e9050205f2000cf6b01e63bec0f881e1212e0ffc2a283e9076607440588e0f21aa012432a80270ade02f406882d706b6000461281f5187202b45fc4001a1921164205854507d217845d18035117222f460b8c2b164a2ca45f58ef70fb60584813804f10ba450401080010f76081c10184c91efe091c03a87bc85af319c62085e100690b561a791f085a70e7444d8bc721910b461e08854859f0e5c0ec42cb8a9246e2161c0c3225615e405042bf8bca3e9a15ec3950c550aee1cf888b06e102260848fa900a60f4c04442af855e2fe20cec19d1911050e2f28142855f2f9c5f581d917d10ab661481d918790aae42e8c2a854f306c61781d918810a8e5cf8c108277101c02785e509960daa01cc13b00710a0e025816103ca37dc010906484b307940f385a4830f0efc292413b821e137c22b8401084612242a68b2d1e223e6c852818680731004211848909b2064412c82a30072031c7be833f072604ec141883e854715342f142858daa0a120a1c0f90996079c0a142a18bc208240f28161170e0024768429b86b6067a0a1c29b02850a761e9907e80fb01f4616429b856a2252006c1e700190a5e62c841518bd053603b8023099603e410c8b990fce053478942958cb20d2c0cd42938e2a0a461f68579066a0a4442a83cb211d0a461f68b5b06690a3e07d812b00ee1c2c51d9074813b0fac04e83bd07963f3421d428d87d6101c1cb8f8722590a2e1f790d117310a2629d84c5072e06ca143c7d31511073e1ca8437039d0a16369839085030e5404e427b981e2e9c5fb4279872e319213bc1931122130a13ac03308a6114413d801e84e735e41248cd081373cd404d855284bf117c12f84c281a700cc24b80b501a62f120a0d02b028211ea070c0e1099d060e2f482090306030a134c4c50431099e3b1875d04de19fc37340a987da02a2105c4290415050e1f8814280730e8c01c40ff87e203fa132c0c90915023636a808c84c3197c8d441b7880e06da12fc3f10c0500e628b803881eb078c07a425d83ca13a2100c04b040105ee20c817a841f07942024099841e026205dc0bb091d09461288549241d094e212803304820e9401d8e2284a3455c243424f816a007a120c6d522c508f611e88f9160508f611e82e705b62bea11ecaeb05aa2bb211dc10304330fb410c42358a8a04845d5422b80de306a111cc07033e30ba10ccb99112202a20dbc409081a318a04cc1c501322ad20d9c45f004606da0cfc04f0042058415a81e3033e01dc0d940af909a14e4057420b8eae18fa07fc4cb01fd07f607c84cb028907e60168c4c83e700b461041ef805a307a0eac2b120d107361a687548393) (ReplayFast.packedGroup 6 0x474341fd800239fa0fcc0011a4907ce0008b6683df000468541df8002323a0dec00119f906de0008c08836b000469341b3800234a20d7c00119e9069e0008d2283470004690419d800234aa0c8c0011a2d062e0008e82830b00047474179800237120bbc0011b7505d60008db082cf00046e34159800237220a6c0011b9d04ee0008c30825b00046e641238002398a08fc0011cb9045e0008ccc820f00046b740ff8002397a07ac0011cb5039e0008bb081b3000473240d38002358a058c0011af502ae0008d82814300046a1409d800235e203ec001192d01be0008d8080db00045aa404f80022fc2026c001183901160008c6c802731bc000d00f00020114016801300de40ec0f6820d0d0231d46338545072e013422280c5035e0434151404d805a01bc0098c82802f08bc00b823280030114016801300020134037804f00da05cc2a2845f182205340558c2323f2319a026c02d00260134037920517f10136026801303ea0114016806f02b201f41cb8c6723f2320a03ec249008a117c082802d07ce004c0dd80bd20b6320a026c02d0026013400981f5008a00b41ac806f02b231d44648c111872067c01385e7190501b63068bf8809f450c63a404d80de31d477e8bf8808b0004009806f02cd010632f8f030a021eca010c40109be02c2009c02100260fac217802d03a247e40db806f008a40ec0f68ec701e61004020804d06b2013c0b9860d082a04f42af806d0776416c77381a500fa02f40c7856f0cd62fba03ec541072e0a245f28123152d01b66198c0b057e2fca027c1ed018901368fc802d07d60004628835b009a05cc3068c2d180a0afc5f6404d805a3b1c200800118aa1314628835b07d6045c800888b10ba30b2020cec7080200b48fc800118ae318c63883970a8a01046068b9f23ee2fd2022c06f002600b401091f9036e01b40278541008a450c0f8860d00a603cc0268c1b18c22fbc2bc8268809b18340b99143059a15040e8802d072e01f4896828d03be213432086491daa01348298bfc80fb00b40f780a117cd0116009802100de01b48fc802d036e013c1ac83eb008a01f404e8c4118c200748fb8bee813b15041ac802d07d60e5c896884d013a311426282aa813b07640738c3280fb07bc2d284c52002222c42e8c14808b004c010806f00da47e401681b7009e150407481d107d6000421788c91dfa0eec82d80c9019e47140228027006202741cb807d055e0674011865d23ca047c118843b01ea3c0c156873e813b310460d8c07041e30ba03ec6450bc215041ac802d07d60e5c14682af1f4e05d2027d1f9005a0fac0008c5118320d6c616804f0bca01f46028fa7041e2fb4306811680fb00b41f581731192045c8a7812c80db00b48fc81b703a2000462b81f318c644b41cb885110de03d4640866d031601360f891ee808307b40b980c4807f0b54119402180260364016803f009a40ec010806f008100860108ec7080201342a0806d02e601bc0d3821f181d01b67638401002a0af4709404d80421024763840106b20b3400a8395009a01f4044806f034e303c1088c36809b09dc069403f805a00042c691bd007e0134036809d00fa18340378c48813b150406984c5047501b601680010b1a00fc026805100da01f42a0806f034e0ae40da407d80de2fda036c051003a034a026c40906b20fac200914311923bf402a813d01e6013465e8c91230e32aa026c40900a201346248d091b5204a426881bc809b01448de8249009a0e5405c8a7f00de048c607404d83b201bc0bc403f805a00860378c7a803b07a422f81070525005e1098098802b40ec0f683c480270084217802d01d201f400e81c51d8e07b41e783d3009a2dbc8b880c50192033c0098015006205cc20a818f032200f4116801700da061401f404da1363b1c1ea83cf207603cc0f681c501d200b4069804d0c1a03348c88545078a23bc0428395002a00c4017856f04aa01bc04e86410c8a4804642409d813a30ac620813b16ed02761f58715013a079c60080ff185d0136069909b207603cc0f681c5005a15140378279005a2fdc026871511a901362a2802d07d6130c0d988d500de21441e1870f10de10ec320823318920d44643401d80fa03a40168021000200740e891f9077647dc8e28b3716c601342a281770af2068c1cb81f903fa01bc5f78a49180d07f62bc817309c604d465a80f117323684158885504b21c920fcc02d0e2a07a4082829108be01bc5f741a3a3f2151407481d107762d8c59b91f7005a3bbc0738855109a214c3e08ef300de068c0ef817309c604d46208beb01e20a3446a8c2b056217f48ec41a386b232740fe8ba717fa2fac14a8bfa82ef00b40d180a1072e08aa050c02d173e2354037871517fe05cc2d2404d83a20eec022802720b602f48fc91f7005a05dc026839700de3182026c02506b200b4777885703f201340b980a0809b00b40378c0b17e6013403b87c302c230ca0fcceef10a61f7442a87fd0af207a40ec80e11951077e777885110de47e40e8802d16ee301c0f88407051a03d432091ef182505de03781ee803b01f4016842f213605dc2a28051036a077c1cb801d18ca05cc3068d1d046a333a0efc02d1dde214c779806f189205cc306827a836b1c540f48105108a0e5c0fc413188be053207fc407026203fa0d1c06f0345)))) (q (q (ReplayFast.packedGroup 6 0x177c0ff81d70e520c3c2f940178132005a059c0df1186182a00bd09b003e183408a80170cbe057403c80b301ea0c142a380d8816704540ae860d0191005e00f860d2136057403c83ef022a03a4059813f002e46f40648107032203d40bb871501970ad412e40c980f2104c17f828c816b06bc00680a0816701e429c81430519028e0158099003e138c0848b2b00fe03bc051909b0165028e214909b014502ce2718109165601fc07780cd02e6464481d905f058a0874138820a814701540b983d5058a41c43468d38813347dc00f406786b20fb4780402ba01e00ac0ae801e8057019c01540938c1a01e2015c01f057247dc0154069863e0c3c149402b80ba007c044860d00560ab400f860d00f201a40d3811f050a0c640b3406987de007c306807906b2012c20b806909a2436c0ac401783da005a034c19103460c8417e40679dfa007e807801e80c30074058403fa28601e2017c7510cbe10a431d81ab23ca3c0c3729174803f007c0178a3904f6091c58f825304f20d6c014803d007e096200bc1c5002d00fe1dd865d03a201842f3803f002900f61069143119205d40698079033e07ba017ca39005d00ce2bc81308063012c2658121019500be019803d00ce0a5414982ab08be0fb415682d701d219740e885e720b6066c018802f017a084c081822f046207c47818079052e0924051811080cf019c03082ae80cf0184033807905420a32033d1bd02e60a3409881f880c303a432e81d10776179c82d809316c600c40178213046208bc19982d51e063f048a28079063e010c2148b5707c2055a021c55f04a22b7c0308aa0807b00cc074801f20763b1c0f680f3079e0f941e983d500860a5414982a7007a008c22f90c506da213442988590fba3bcc1c2846d08fa15bc315829b196e0a5c033811100f1019e0b981310369010e76383d5079e07b40748043007a0aba021cec707aa0f3c0f680e9003e00f402180ff03da40ec0798ec707ca03a41e783d5007a019c0e2806902e603ac146806b9732214c779845f0262148c0ce4067838a15bc0338395034901a607481ed1d8e0f3c1ea803d00460f4c1f2903b01e6071403c8015072a019c1b7884d10b20e1427c847d0b2a32dc034825f0c8208bc1198f5b19f20262034c179051217940f54067838a15bc7e88197051a23bc121845f017a06ea021c0e903da3b1c1e783d5007a007c07f80e903da3b1c1e783d5007a0f9481d81c50086104c025805d023604f417880eb0abe0944536835900ce2a6c3498a9908be05e414282bf0345019e2fb818b03520a32021c173002a0e54020c18b0c560a3201ec1c50cba45c40628cf9007d00ce1ac801f00660a54153820d1192450c01482a305560c5c0da403381d20fbc019821f041a10044649143047601f40ef80790af20ad4189825d01b6066438385eb037100ce00f820d00460fbc07480330b1a46f401e842909b215347cd840101b6450c02b81990bbe17ac03c81e108e642543838eff02d202940ac403d841a46f41f7805d1192450c09e8079007609241788a7f1a26096c51a829f02aa2a32019c20d01d219740e883bb01263b9c82d80cf01924794118803d00664234781834906660cb446480790c6e010419884d90a9a1d6a020c3ef00ba02cc178803b0af2092453f8a8114f62a1c03582e10ee22a0a01dc0b1014203ec0d740338b4201a200fc6750d02167c12c859f0b1a167c156859f237a093c1d2803b04d605ac1be82e300ce123421283a521e200ec135909b006609042cf81cf003e3fec02180b5094605cc020807904a21cec18f8b16849f0e9401d826b02d6019c01988c9049d0c960fe822d00f2007403743238b061c7206dc40101b50c862f281bc863f1c4438a8288863b46f412c431b84ea05d40f78417001903ee15a84d103ce105c03b80fb118a436c3f7800f07810c66209800c862f067c03c4315a37a3932107c2df040e01bc0968079041e06ca0f5c1e70e223bfa01fc1eb007d0c4e11d829500fa077c107823486233e44291430f8e260a5a0a1c159028607e206bc42909c6042406b430da2fa01e2178c12105e10c2e0398f9e86133d9c13186c306f10c1e0868078860b0a9c0bb8143032105be33a83b902dd095e2bc833503d2095a181d1a103b90c06006817485ff056400681f885430abc028801d055908fe20c82a0806f0fc401b408d847e023217ec3f1229d0bee7ab875d0dfa1432100c3f104010be61048a5285ef3e4409b42f58a060efc27e42f18252069a173c1e305cd0bbe2b7807482df19bc22381d11dca05bc02442e9875607443378e0f0092111c0b7c031096a05ba173c16102f509ce06981ef049a05d2000c00104e50b96000915e8057000401542e380021872170c0011fa50b7e0008e9085bb000474642db80022d2a16bc00117950b3e0008bbc80f3000403c42cb80022eba160c001167d0abe0008cd4855b000474542ab800235fa153c0011cc10a8e0008dca85370004742429780023a4a14ac00119ad0a4e0008e7c851b000473d428980023a02142c0011cf10a060008b9484f7000471e4279800238aa13bc0011c6d09d60008e3884d300047204259800238ea12ac00118a5094e0008cc2848f00045cb423b8002329a11ac00119a508b60008cd88457000466842238002336a10fc001168108460008e3e840f) (q (ReplayFast.packedGroup 6 0xdc8fb8050806f07a430591f70639009e033827a8037004411a4019a132064a007c01f00e6007c096801f004e06cc0b9801f003200dc01381b300ba02240074019803e00dc03780270366004400d8019045a04b408181e5001e043434b821108be07c45264037803e009c0d981ed2076043406282dc804f007c013803703f60b7a01bc01f006e08b403b80fd00be081c46287f1082e009c025808d00ce425c00b405f803e00dc116801107e2426c091835b082602340184037803e00dc20b82070826426c0914037803e00dc1038011004e426c091812d06b60fc42658835061900de00f8027099600dc1f283ff0806084416f835900be222c42e812c80bf400418640379d8e009e01b8027003e01bc80782df0af20d9c01b801b040e04ac068805d027a03e402f80790226291c8fb858c80bf007c166820e806f007c037822d01fa01dc01b8207118a3b54445805f06e2084202fc01f00be01ce80782de80bf007c116807701fa01bc01b8207118a3b5444583f11fb611648214037803e08b426580d109d60044090902d0fd6214401b8655002d00de2bc8b988037006c013c72f002d006e00f812d003e01bc00885e5003606cc05680928037004400f806f03ca0584012857909c6006483f8fd70562090c8a490ac8033004400f812d00de07940b084e308b2006423c907f04220ac4168833480331164008801f025a01bc0f285e50be213ac1168103001e043434b8211052215e47cc87070c8207c48128a50801f007c116806f07e213ac03c83250e2a029400b856f11360ebc16e40038006138c06480191a06003c11d4019800607cc0748135025e1282007c087000602840f980110bc203a41f88173017201e400e824903d205d401a81c102b605442a3827f04fa29f4781814c80171b8c33681cc8007138c008800b0f9e216c00d909b0412106400180631512009c2f380fe8007040c10485e108320fc408e8151024e049402f814f029201ec040817300f21c540f38083056208dc15b80f1003201cc01b90ab0006003c0b18165011e1f7c3eb883d10ba0bcc263824504963b82047c091011e118422d91cc806f079c38a81030bc20fc440788111dee1f6c41d8ef31172133c17980370c16090c22f856f019e034a041cfb103b902061f88f6b02fa0c1a00dc4190412002c3e7801b00220fc484d8117151205440b9801500f201f438a817d04da094a00dcdeb023a018c0138f728017082400885e1101a002c271907f02120ac4181400b8022002c0f3817300f1002e1048011101a409c005807d043e0b047c080bb0bc2138c27590ab027207740af822305620abc2aa86e3003601e408681f701de03b40408083026a06fc0a0871f06460baa00dc5e107e21c5414c860b0c8215bc0e385dc801700447c08209101a409c05d87d90bc210641f8801b00f21c5414c81e70c16190c85581dd047215bc001800b001e057c0b18165056e0acc21684c7019a025412180ce812b040c04a808f08be118405f80c105023b82067c1ed0329033602880ab03a246aa00dc01b03c205c200dc05d11a60434166810300223e04104880d204e02ec42787d90bc2138c855813903ba000c0058163056203bc0768081026a459c03680ab01a6117c5cc91bd012a006c371881d0386292a05dc5e107e2226c2b780bb0c161c5434b8078817707840f383070a69004680782a321360a9c05d80cd002206d2066c029003e0b7c104841909960484051806307da1f3c13d87e915ea40b414a40118176403c84d82a700520d6c00f82df0546138c00840c982e60052008c04b02e601e400a81050556058406181e3102205ec41d811d029e05246818295049200440ea82ec8177403c1dd82ac815b05840f182b521ce43a2053c1e920f5028e10482870429026e262853c81330edc8f54097889a113c048408d8bca04b203dc6cb0d9a0e241654017802e0842017c103005d01c61be90c9113611bc8108f0f0aca15a45578ab301760e0455840438bca2174102402b8bca2174704401f802e007c01583f30752198429b402b802e010c275802b00d30ffc80e86548057005c1d8806908f201fc066802a80d3005c1d8900f02fe007c1ff8605212e035403480790ace087c03680ad03e501a61d880d506ea06640c04043802e010c1d883fb15ea1952021c017003e403c0bf83b107f60b3c84b83ff00f6159c06a401f802e2e2c00b872f003d00ae1bc810b014e01c4024401f803e403c00b826b0b3e0ffc046839a803f007c015402f81f2077a015c0171fb611dc23783b111360ffc807817f212e181432a805504c601e402b8203012e3c3c04d86890ad2070405d826f0426098437382510abe13040158069008500ae07191450479007e1fd8017a01e007c0ae8017003e09ec0158099005e028c03c81ef003e045413b909b04f2104c18040a38c1a007a017c0d3022a09dc2148b1f048e09ec0848deb09c604bc83f817300f2035c0f481050e2a0f5401782690e762a9c1a28a5914aa2984114821b167618ea04cc017003e00ac13d81750ffe07bc08a827709960fc484d80cd038a09e40e5835b082620d403c402b803e09ec02e8efd0c1a022413b831b00f1005e807801f02ba00ac08a83590096028c00b81b50526426c09084cb01f20fb4153860d082601e415182b501ba1fb43e883cd1512) (ReplayFast.packedGroup 6 0x3a9a003c01f000600247518129000a001c0018675109639ac6e981f5001b00a41734009800a0edc002855923d6357c75880050ab2111c32080071abe450c0fa801f1d5e060c6ee4005a01e0a8c00f82df00060a4c00380090536450c77e88c900f2001414a400980060a4c1fd827b21360a9c014803f00060a4c08a8295000e00941ac82a302c2007c16f804b0186078c0cf880f02f606d43dd811d021e0c2a003c007001207ec00182930802015c0f6800680134364003c0071a1e0022003c0070013403c155400782ba000c00f900f1b36327c6c48d9122861694464809919f636742a1828e8007000c0ae90d9001a001c004900f193d0026003800d000643640ae8011083213ac08180090752413c32a8221219247ac02c8d9108b236742d2853f02521c4c04d90a305e90026003800d0006004486c8d0f0012403c6b54009a1b2403c6c882bb1a95001e0018d0f002217841f8800d000643640ae841907f2012c0038c9b0252002464a8359171a006c44590010b4900261d491eb00123282003c0110bc20fc4006800321b2057427580070a7e00641d486551df601640f080350b490066006800321b2004420c804b0036169453c80190cea3582003c00321b2007c003856f1c4e05bc18a400780064364006801b0b4a001c6a3401b9096000a003c011041217841f8800d0006436420c871503ce182c45c88bd0f9a3bdc42881db1732001c6b383b700c6054401a400d8006057400883f909d6003400d83a90caa088486483771ed647ac02c84590ade03cc5b4803107e2009c38a8ce9014a376a018c0030036088400684eb02ba195402c8b6907f20ea41bb856f201e00446ec807519c9006e0018d0f0062006c006900f1d4d00c6001802f803e05ba00dc003003e05bc00d800d000643640ae80111a1e178418a8ce31d563934321870f0515006e04c8002801b04a429f800302ba004420c83f909d600341d486551df647ac02c81e100360fc42f08009006a068200dc01b09d6403c001800d075247ac0ae865500b21cec86c830907f20ddc2b7817f025200440fa824900ea37945b987450e26070457c833f1509006e006801b201e000c0ae801f02de33aa00dc003075247ac09484c502ba004420c83f907e2002411f8cb0801b04a4262900f00060574008802f001a332465283f1047d00360018ecf03c2212c807815d00221064025835907da0034656801b194500be0018099005e403c0088419003e000c025816f1096068472b82bb00323772017c1030252131480780110832000c04d8899111a20341b881451d9e07846db402785ee148a00dc3ed0bc21c5401340118006007c687801b002200bc86c815d076e0264807816f109602e401884eb0e760edc33a8ecf03ea39646cd8e771d6609241a2871300e20894577403180620fc401b870f00a238840528dde806f0fc46cf81a102a6379a00dc011003e000c687801b005f05740e48ccb19ce0fc41d486050a7e32bc0be8cbe8037000c86c80110362007c76783b70132403c0b7884b009200bc32082291d52000c7d5868b1d9e078433a8103003e105c29f803700360f241ad818d1c0500de72c81f51b363acc7ed8345049212a4576401b803600c62b78e271ca900be1db8049088e12a45ae8e5480370fc426284dd0086379a008c01f00060574008816f19d900460018d0f0006436400f816f02063aa480784c50a7e3abc8de8218801f0aa429684e10df6031a006c41905f1002600488630135002644588b9026e0dcc1524005849a06d2001c003001a00bc004800501d2003c20c84eb0caa00441f885e1002a00c416d81ef03f20eec0e88b63001601ac2b785790f6e06ba005c555001500561ac835b213609e2004c0050a32000c006800f03be006c265812107e2426c08b80a304750016001800d0012077c11a82f1001e1064275804b201e195414a82530bc2019c3e987f1216e001403182090475002600182f105ca0034007841909d6005410485e9201e195401b90310fda1fc43e88063001200c410083ed04f500de0d382bb03dd005600182f105ca003400784eb002a069c81887f1201e195414d827506b2080200ac003001a13ac29f8655037a06b40ba4003801a05cc03c8003001e012c8078015047608d414a84c5025229e41f88117047e1a0403e4015a01e000c0b98079001e106400f804b002a059c151801914f205d41698176802b403c0b980790006003c00a829b057609ec84b83b105560bbc44d4015801a05cc03c800309d6017c01b81ed018a00541ca804104b100de1f8800f0832012c030803701a61314094823e80bf0fc400790970762226c0be856f0a7e01d4058400380ca05cc03c800d001e004484d805f00060e5415781590e2a17c4007820904b20a8407f84c311aa02bc7634065801e0ec4001406184ea018411a405f801e0eec0014037803a02c400cc4c507da0d642f08018801b024c082800c804f0d640e980a6801b403c02e800d054600440448026801b003402981e100aa0f4c1f28f6b2076003c02e8715006e22fc41d805f00fe022400180ef1e4a019202fc00f001a01541f2903b1ed61c5401b88b91dee106402f8d1101690036007805f0212403c20c8027001a47dc0fc4027801e17a420c84eb009606d400891b500d20a6c3f8802680bf47dc0ac40378bc2))) (q (q (ReplayFast.packedGroup 6 0x4002804d201e004c003800900f1002e0008005009a403c009800700f20e54004c009009e002c09d80011dfa011438a83f1019609740db82b1053a3ea2005c0010ade15e444d825480130004002804d201e004c003807903d209240808009008a23240db813b00ee0ad40b0814b2159002600083f10e2a007412a889b016e04ea003c001000a0134807801303e218343028bb702e6013c12a8045006606da002c001038a425c106903b03da095402280f3000a0e540d28edf00920f142b7818f017a183412184f3009d0016000903b01e60834022909704aa07b4003860d021a013c00281b70986008c09888530ade4212003c001207603cc10680451d8e0f940f6900f002601e438a8007009e042409d81b7010a17940f384cb056a15bc059400780020834022900f002601e438a903b01e63b1c1f2909704aa07b4261802308be2154429813b1e621f742f281e7042e182a002c001009e117c12a40038c3e0004016804502de31ca000c00f000a00040068471001643640018007062a450c5b484750012338c02880751bad002e005800f8006000400383b502ce000c0038001099a0ed413a8009000a3bf41069143046a02c41618b68801b000c0008401003e0174074914300ae232409e800b0ab20edc04c913d00620f6402382fb043a089c2868b6305920d02005c003000e062a001c01500021004763800b001a00a41ad80010802002400283fb00aa450c464805701e601e40f0801920b602f4008803d001e15e400180750c860532007c00109b2153400280090bc202ac0d780a1001e0d1410482b501050046000914300f223240068115001201f40ef81210021000e000840100ae07848a1807900aa03cc1ad802907f60df400280090bc21064025803d07de008c30388b9117a22fc3e6885910ca2dfc3ed87f9107601ec04b80e10156000c05040198002450c03c800b022a002400291c7030a0abc00d813300a1002e00084011d8e002c028800b0036000426c805b022a0064157401b800200142b7809f0639006603c800900ea0562005c00109b2016c03c854d0802001400485e100ba133400582470312043c00c8e0d00d9002e074800a801b000400d800d076a03a4073802101b2002e00583bb04ca1282010c01b000200341da84cd04f213642a68005001e05dc00084010012001481f8ec7020d003e20087070e22144c08c8078801b006c00084d90a9a1004002801f0be203fc8a1841d0ad61394063800f092600342a7400f801e031a00dc001003e0174074803880070d1400287110202190c2f08419000e000c10481e701ee051c31480630106475c26b8597024a091441840178c8604ca00acd0700010036072920c801300040048b5900120004003801f00ba03a401c82068013000400f8009076a048c00f8007040e0454116802906b608348a1806f00f223240d9819f02590026003801f1d52007c68782dc8003001c00f8003000207f46878e988003001c00f8003000200240b78e948013343c000c009000603a41468079000a000c010809d03d20b3c00382850be2416c8fb81d10336344c000800b05120c7c39d8643068a2bdc55b822915dd002600380050006212c142860502e6426c3068015034603d400d8121005201dc004809d050605e2004c0030c0a09dc306801b004605cc0d18077000e0a1484d80f5005207c402980f3002a012c0e2817904122a243e787d90f72057c0c7828d04863f7c5b740078012001c001800d23ee0a32006cefd000d00260ae8007800e026400680070a3200142f8805d00120d9c86c88c9027a04a42ac8d5f237a163454d815b00622a32004c009001a44f40034009801a001c00b8009168e007c72a4009800e003400b851900ba15645a388c9027a395c094801f0011005e3378006801b001c04c8007001a007c001816f1d3d0036003800d1d9e212c0f080031d4204a420b80050a861d143218017068a1c443c888ff11fa3e0443181872315005e0018e12801b00bc003c003002e001c13b86050006005c0038277212e01e40018017000e09dc094801f03fa027416980f5001a05e2003c005003e000c00b81fd0bc2001c20b835907de3e9c0d18003000a007c0fe817300f2009404e857900ea05e2012c1730043000c0f680c50519005e2008fdd0a32005c002801f0be20834464820e802f001c03c8005002e0fbc1ac84170a3217847d38021041a232401d4021800a01e42bc8075119206f200cc3ef058e008422c870704ad005e00383fb002e08348a188c904e601e2004c5430a3219e48c98f5704ce2a2c41c8781153d001e00c90d90036006400385190252007c02e816f1192009c09e8025168e0022012c0050be20d9c2bc858d02b6156454d40198032006a003c01b000e006628c80050be2009400c803e800f001c018cecf045244f2004c55900110096001820d0455001e0038003004a212c1154025a286001e001800700f232e42ac8d5f1979001e0038025080200c4763807c80634364013c5591abe0142012c0030456436464c4007800e006e00f8003045605bc66f4007800a05b428c85f1000e00664648312802300a4173823a800f2d1c2ac80070013357c6634007800a15e42ac8b47025205b428c85f100ba357c2c68a8d119204f2002d00f000a0fe48f380050006001c74b85591abe) (ReplayFast.packedGroup 4 0xfe433a8fab000e03cc054888b00220004005401187da0d6426280110072103c00b40098012006400a40098012001400c808b0072403c000803e80332e2c002400f8cea0012004c00507522e6c004800e800f14e4003844080131164002800d00063eac07984c5201e103c1ad800900220fc4821888b002f21740134009a01e0014000837d05d20022007cb5d0009003680780050ab20fd41db8ed71abe003c00283b500020022005c39f0015000e0018024800f001c20f8421001a14fc00ac029201e000400c400d885610740024001802a00141db861f008617c40f881ed02ba05bc8f580010062008c02880170019005600283ad219211640028fab01e6010c0f085e107f6343c00183f10082011402380350a7214fc22386710029011e8f581a0808b212c00240439d9e0012020c311027100060008c22807f0004633403d8002316a01dc00117f100e60008c68806f00046164033800231ca018c00117ed00be0008bfa8053000463f4027800230ea012c00118ed008e0008c488043000462f401f8002317200ec00118f5006e0008c568033000463e401580023202009c00118a100460008c88801f0004642400d8002321a005c001187100260008c82800f00b4002c001201e004c002804d000e01e40058009027607641d882548013)) (q (ReplayFast.packedGroup 2 0x4c207835b000e000400283f914820084807803d0e1e0fc42628005083e0b64021864103c200ac01b4003800e000400580030039002e005800507f24774018400b857a2e6c0024007801a000401980038cb60012000c00d00060054004900f000e00bc000803a800f001c00f80010079001e00283b7098a) (ReplayFast.packedGroup 0 0x16800102ba0012000c0051a1e0024001801b001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26791 : (runProg 6 (evenMask 217) (s26791,get4 s26791 0) p26791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h52 h68 h70 h80 h85 h88 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s26791 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3508,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1160,Z4628,Z1160,Z1160⟩,⟨(R u101 (R u70 Z1940 70) 101),(R Z7055 u85 85),(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,⟨Z2771,Z7702,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z443 65),Z3718,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1389 91),Z5243,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2193 u44 44),Z7166,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2932 121),Z7807,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u16 Z683 16),Z3930,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1537,Z5690,Z1537,Z1537⟩,⟨Z2354,(R Z7329 u85 85),Z2354,Z2354⟩,(R u121 Z3149 121)⟩,⟨⟨Z913,Z4360,Z913,Z913⟩,⟨Z1773,Z6504,Z1773,Z1773⟩,⟨Z2570,Z7544,Z2570,Z2570⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3568,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1234 88),Z4700,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u101 Z1988 101),Z7090,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2811,(R Z7728 u52 52),Z2811,Z2811⟩⟩,⟨⟨Z504,Z3762,Z504,Z504⟩,⟨(R u91 Z1422 91),Z5296,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2258 108),Z7214,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2949 57),(R Z7839 u52 52),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 Z726 16),Z4124,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1560 27),Z6115,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2401,Z7371,Z2401,Z2401⟩,Z3193⟩,⟨⟨(R u91 Z967 91),Z4432,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u68 Z1851 68),(R Z6554 u52 52),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2627,(R Z7579 u85 85),Z2627,Z2627⟩,Z3303⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3613,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5011,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2059 u72 72),Z7119,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2859,Z7747,Z2859,Z2859⟩⟩,⟨⟨(R u16 Z577 16),Z3816,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1489,Z5494,Z1489,Z1489⟩,⟨(R u108 Z2274 108),Z7248,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z774 u80 80),Z4216,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1603,Z6204,Z1603,Z1603⟩,⟨(R u16 Z2444 16),(R Z7491 u85 85),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3211⟩,⟨⟨(R u88 (R u68 Z1021 68) 88),Z4500,(R u88 (R u68 Z1021 68) 88),(R u88 (R u68 Z1021 68) 88)⟩,⟨(R u37 Z1876 37),(R Z6613 u52 52),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2683,(R (R Z7601 u52 52) u85 85),Z2683,Z2683⟩,Z3326⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3663,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1357,Z5176,Z1357,Z1357⟩,⟨Z2136,Z7139,Z2136,Z2136⟩,⟨(R u88 Z2895 88),Z7773,(R u88 Z2895 88),(R u88 Z2895 88)⟩⟩,⟨⟨Z645,Z3861,Z645,Z645⟩,⟨Z1510,Z5574,Z1510,Z1510⟩,⟨(R u101 Z2316 101),Z7280,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u108 Z3092 108)⟩,⟨⟨(R u1 Z836 1),Z4280,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6410 u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2490 57),Z7522,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3260⟩,⟨⟨Z1095,Z4564,Z1095,Z1095⟩,⟨(R u101 Z1901 101),(R Z6696 u52 52),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2703 37),(R (R Z7629 u52 52) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3515,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1164,Z4652,Z1164,Z1164⟩,⟨(R u37 Z1960 37),Z7060,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2777,(R Z7708 u52 52),Z2777,Z2777⟩⟩,⟨⟨Z472,Z3741,Z472,Z472⟩,⟨Z1394,Z5252,Z1394,Z1394⟩,⟨(R u108 Z2201 108),Z7170,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2936 121),Z7811,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u70 Z702 70),Z4072,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1541,Z5740,Z1541,Z1541⟩,⟨Z2371,(R Z7349 u52 52),Z2371,Z2371⟩,Z3160⟩,⟨⟨Z922,Z4380,Z922,Z922⟩,⟨Z1791,Z6528,Z1791,Z1791⟩,⟨Z2588,Z7554,Z2588,Z2588⟩,Z3281⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1242 88),Z4716,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u101 Z1998 101),Z7094,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2829,Z7732,Z2829,Z2829⟩⟩,⟨⟨(R Z510 u66 66),Z3780,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u91 Z1426 91),Z5337,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2262 108),(R Z7221 u85 85),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2953 57),(R Z7844 u52 52),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z733 16),Z4148,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1570 27),Z6127,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2418,Z7375,Z2418,Z2418⟩,Z3197⟩,⟨⟨(R u91 Z979 91),Z4448,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 Z1855 108),Z6562,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2642,(R (R Z7584 u52 52) u85 85),Z2642,Z2642⟩,Z3308⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3619,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1324,Z5072,Z1324,Z1324⟩,⟨(R Z2063 u72 72),(R Z7124 u52 52),(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨Z2873,Z7757,Z2873,Z2873⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3824,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R Z1498 u85 85),Z5510,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u37 Z2284 37),Z7254,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4236,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u88 Z1634 88),Z6262,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u16 Z2455 16),(R (R Z7497 u52 52) u85 85),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3234⟩,⟨⟨(R u68 Z1029 68),Z4516,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1883 37),Z6618,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2687,(R (R Z7608 u52 52) u85 85),Z2687,Z2687⟩,Z3339⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3670,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u27 Z1374 27),Z5190,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2141 u44 44),Z7143,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u88 Z2901 88),(R Z7783 u52 52),(R u88 Z2901 88),(R u88 Z2901 88)⟩⟩,⟨⟨(R Z665 u69 69),Z3866,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1518,Z5584,Z1518,Z1518⟩,⟨Z2325,Z7286,Z2325,Z2325⟩,Z3105⟩,⟨⟨(R u65 Z866 65),Z4296,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1726,(R Z6428 u85 85),Z1726,Z1726⟩,⟨(R u121 Z2523 121),(R Z7527 u52 52),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3265⟩,⟨⟨Z1113,Z4580,Z1113,Z1113⟩,⟨(R u37 Z1907 37),(R Z7040 u85 85),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u37 Z2716 37),Z7688,(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3522,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1182 88),Z4668,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u37 Z1970 37),Z7065,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2792,Z7718,Z2792,Z2792⟩⟩,⟨⟨Z481,Z3746,Z481,Z481⟩,⟨(R u27 Z1398 27),Z5264,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2250 108),(R Z7184 u52 52),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2941 121),Z7815,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z707,Z4088,Z707,Z707⟩,⟨Z1545,Z5772,Z1545,Z1545⟩,⟨Z2378,(R Z7358 u52 52),Z2378,Z2378⟩,Z3173⟩,⟨⟨(R Z932 u66 66),Z4396,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1815,Z6536,Z1815,Z1815⟩,⟨Z2592,Z7558,Z2592,Z2592⟩,Z3288⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3579,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u88 (R Z1252 u72 72) 88),Z4732,(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨(R u8 Z2021 8),(R Z7099 u85 85),(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2841,(R Z7737 u52 52),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z544 91),Z3786,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1447,Z5395,Z1447,Z1447⟩,⟨(R u108 Z2266 108),(R Z7226 u85 85),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2973 121),(R Z7850 u52 52),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z764,Z4176,Z764,Z764⟩,⟨(R u91 Z1585 91),Z6138,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2431,Z7386,Z2431,Z2431⟩,Z3202⟩,⟨⟨Z989,Z4464,Z989,Z989⟩,⟨(R u108 (R u68 Z1859 68) 108),Z6572,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2674,(R Z7589 u85 85),Z2674,Z2674⟩,Z3314⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3635,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1330,Z5096,Z1330,Z1330⟩,⟨(R u121 Z2093 121),Z7128,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2885 u24 24) u52 52),Z7761,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨Z618,Z3830,Z618,Z618⟩,⟨Z1502,Z5529,Z1502,Z1502⟩,⟨(R u37 Z2291 37),Z7266,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4248,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u88 Z1647 88),Z6364,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2464,Z7513,Z2464,Z2464⟩,Z3245⟩,⟨⟨(R u88 (R u68 Z1034 68) 88),Z4532,(R u88 (R u68 Z1034 68) 88),(R u88 (R u68 Z1034 68) 88)⟩,⟨(R u101 Z1890 101),Z6626,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2692,(R (R Z7619 u52 52) u85 85),Z2692,Z2692⟩,Z3386⟩⟩,⟨⟨⟨(R (R u8 (R (R Z376 u4 4) u6 6) 8) u24 24),Z3692,(R (R u8 (R (R Z376 u4 4) u6 6) 8) u24 24),(R (R u8 (R (R Z376 u4 4) u6 6) 8) u24 24)⟩,⟨(R u91 Z1380 91),Z5224,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2154 108),Z7158,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u88 Z2905 88),Z7789,(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨(R Z670 u69 69),Z3880,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1525,Z5635,Z1525,Z1525⟩,⟨Z2341,Z7309,Z2341,Z2341⟩,(R u57 Z3118 57)⟩,⟨⟨Z894,Z4312,Z894,Z894⟩,⟨Z1737,(R Z6438 u85 85),Z1737,Z1737⟩,⟨Z2547,Z7533,Z2547,Z2547⟩,Z3269⟩,⟨⟨(R u88 (R u70 Z1135 70) 88),Z4596,(R u88 (R u70 Z1135 70) 88),(R u88 (R u70 Z1135 70) 88)⟩,⟨(R u37 Z1913 37),Z7045,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2753,(R Z7693 u52 52),Z2753,Z2753⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3543,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1228 88),Z4684,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u37 Z1974 37),Z7085,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2802,Z7724,Z2802,Z2802⟩⟩,⟨⟨Z488,Z3752,Z488,Z488⟩,⟨(R u27 Z1402 27),Z5278,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2254 108),Z7209,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2945 121),Z7835,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u70 Z717 70),Z4108,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1553,Z6102,Z1553,Z1553⟩,⟨Z2382,Z7364,Z2382,Z2382⟩,Z3186⟩,⟨⟨Z936,Z4416,Z936,Z936⟩,⟨Z1845,Z6546,Z1845,Z1845⟩,⟨(R Z2616 u52 52),(R Z7563 u52 52),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3598,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4968,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u8 Z2031 8),(R Z7104 u85 85),(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2855,Z7743,Z2855,Z2855⟩⟩,⟨⟨(R u91 Z557 91),Z3810,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1467,Z5458,Z1467,Z1467⟩,⟨(R u108 Z2270 108),Z7242,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z770,Z4196,Z770,Z770⟩,⟨(R u91 Z1592 91),Z6162,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2435,(R Z7392 u52 52),Z2435,Z2435⟩,Z3207⟩,⟨⟨(R (R (R Z1014 u4 4) u24 24) u52 52),Z4480,(R (R (R Z1014 u4 4) u24 24) u52 52),(R (R (R Z1014 u4 4) u24 24) u52 52)⟩,⟨(R u68 Z1863 68),Z6596,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2678,(R Z7595 u85 85),Z2678,Z2678⟩,Z3319⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u72 72),Z3642,(R (R u70 (R Z297 u69 69) 70) u72 72),(R (R u70 (R Z297 u69 69) 70) u72 72)⟩,⟨Z1351,Z5146,Z1351,Z1351⟩,⟨Z2117,(R Z7133 u52 52),Z2117,Z2117⟩,⟨Z2890,Z7766,Z2890,Z2890⟩⟩,⟨⟨Z639,Z3854,Z639,Z639⟩,⟨Z1506,Z5538,Z1506,Z1506⟩,⟨(R u101 Z2304 101),Z7270,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R u16 Z796 16),Z4264,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6386 u52 52),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 Z2472 108),(R Z7518 u52 52),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3252⟩,⟨⟨Z1055,Z4548,Z1055,Z1055⟩,⟨(R u101 Z1895 101),Z6682,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2697,(R Z7624 u85 85),Z2697,Z2697⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z417 1),Z3712,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1384 91),Z5234,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2158 108),Z7162,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2926 57),Z7803,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u16 Z675 16),Z3884,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1533,Z5652,Z1533,Z1533⟩,⟨Z2350,(R Z7316 u52 52),Z2350,Z2350⟩,(R u121 Z3138 121)⟩,⟨⟨Z903,Z4332,Z903,Z903⟩,⟨(R Z1762 u66 66),Z6495,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2560,Z7540,Z2560,Z2560⟩,Z3273⟩,⟨⟨Z1139,Z4612,Z1139,Z1139⟩,⟨(R u101 (R u70 Z1935 70) 101),Z7050,(R u101 (R u70 Z1935 70) 101),(R u101 (R u70 Z1935 70) 101)⟩,⟨Z2764,Z7697,Z2764,Z2764⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3510,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1161,Z4636,Z1161,Z1161⟩,⟨(R u101 (R u70 Z1941 70) 101),Z7057,(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨Z2774,Z7703,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z450 65),Z3719,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1390 91),Z5244,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2194 u44 44),(R Z7167 u52 52),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2933 121),(R Z7808 u52 52),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u16 Z684 16),Z4052,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1538,Z5691,Z1538,Z1538⟩,⟨Z2355,Z7345,Z2355,Z2355⟩,(R u121 Z3150 121)⟩,⟨⟨Z914,Z4364,Z914,Z914⟩,⟨Z1775,(R Z6518 u52 52),Z1775,Z1775⟩,⟨Z2571,Z7545,Z2571,Z2571⟩,Z3278⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3569,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1236 88),Z4704,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u101 Z1995 101),(R Z7091 u52 52),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2813,(R Z7729 u52 52),Z2813,Z2813⟩⟩,⟨⟨(R Z506 u66 66),Z3763,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u91 Z1423 91),Z5297,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2259 108),(R Z7216 u85 85),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2950 57),Z7840,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z728 16),Z4136,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1564 27),(R Z6118 u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2404,Z7372,Z2404,Z2404⟩,Z3194⟩,⟨⟨(R u91 Z971 91),Z4436,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1852 108),(R Z6556 u52 52),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2632,(R Z7580 u85 85),Z2632,Z2632⟩,Z3304⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3614,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1307,Z5065,Z1307,Z1307⟩,⟨(R Z2060 u72 72),Z7120,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨Z2861,Z7754,Z2861,Z2861⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3817,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R Z1494 u85 85),Z5496,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2276,Z7249,Z2276,Z2276⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z775 u80 80),Z4220,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1606,Z6214,Z1606,Z1606⟩,⟨(R u16 Z2445 16),(R Z7493 u85 85),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3214⟩,⟨⟨(R u68 Z1025 68),Z4504,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u37 Z1879 37),(R Z6614 u52 52),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2684,(R Z7602 u85 85),Z2684,Z2684⟩,Z3327⟩⟩,⟨⟨⟨Z326,Z3665,Z326,Z326⟩,⟨Z1358,Z5177,Z1358,Z1358⟩,⟨(R Z2138 u44 44),Z7140,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2897,Z7774,Z2897,Z2897⟩⟩,⟨⟨Z647,Z3862,Z647,Z647⟩,⟨Z1511,Z5576,Z1511,Z1511⟩,⟨(R u101 Z2317 101),(R Z7283 u52 52),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u108 Z3095 108)⟩,⟨⟨(R u1 Z842 1),Z4284,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6412 u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2511,Z7523,Z2511,Z2511⟩,Z3262⟩,⟨⟨Z1100,Z4568,Z1100,Z1100⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6698 u52 52),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u37 Z2706 37),(R Z7630 u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3517,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1173 u24 24),Z4656,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u37 Z1961 37),Z7062,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2778,Z7709,Z2778,Z2778⟩⟩,⟨⟨Z475,Z3742,Z475,Z475⟩,⟨(R u27 Z1395 27),Z5261,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2203 108),Z7171,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2938 121),(R Z7812 u52 52),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z703,Z4076,Z703,Z703⟩,⟨Z1542,Z5744,Z1542,Z1542⟩,⟨Z2374,Z7354,Z2374,Z2374⟩,Z3167⟩,⟨⟨Z924,Z4384,Z924,Z924⟩,⟨Z1801,Z6530,Z1801,Z1801⟩,⟨Z2589,Z7555,Z2589,Z2589⟩,Z3282⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1245 88),Z4720,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u101 Z1999 101),(R Z7096 u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2830,Z7733,Z2830,Z2830⟩⟩,⟨⟨(R u27 Z518 27),Z3782,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1427 91),Z5338,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2263 108),(R (R Z7223 u52 52) u85 85),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2954 57),(R Z7845 u52 52),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z739,Z4156,Z739,Z739⟩,⟨(R u27 Z1571 27),Z6130,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2427,Z7376,Z2427,Z2427⟩,Z3199⟩,⟨⟨(R u91 Z980 91),Z4452,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1856,Z6564,Z1856,Z1856⟩,⟨Z2644,(R Z7585 u85 85),Z2644,Z2644⟩,Z3311⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3620,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1326,Z5085,Z1326,Z1326⟩,⟨(R u57 Z2067 57),Z7125,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2880 u52 52),Z7758,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u68 Z605 68),Z3825,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R Z1499 u85 85),Z5518,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u37 Z2285 37),Z7255,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u16 Z783 16),Z4240,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1636,Z6264,Z1636,Z1636⟩,⟨(R Z2456 u44 44),(R Z7498 u85 85),(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3236⟩,⟨⟨Z1030,Z4520,Z1030,Z1030⟩,⟨(R u37 Z1885 37),Z6620,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2688,(R Z7609 u85 85),Z2688,Z2688⟩,Z3341⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3689,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u27 Z1377 27),Z5197,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2143 u44 44),Z7144,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2902,Z7784,Z2902,Z2902⟩⟩,⟨⟨(R Z666 u69 69),Z3868,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1520,Z5591,Z1520,Z1520⟩,⟨Z2329,(R Z7287 u52 52),Z2329,Z2329⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z878 u85 85),Z4300,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1733,(R Z6430 u85 85),Z1733,Z1733⟩,⟨(R u121 Z2525 121),Z7528,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3266⟩,⟨⟨(R u88 Z1132 88),Z4584,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u37 Z1908 37),Z7042,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u101 Z2738 101),Z7689,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1183 88),Z4672,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u37 Z1971 37),Z7067,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2794,(R Z7719 u52 52),Z2794,Z2794⟩⟩,⟨⟨Z482,Z3747,Z482,Z482⟩,⟨(R u27 Z1399 27),Z5265,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2251 108),Z7204,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2942 121),Z7816,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u70 Z714 70),Z4096,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1546,Z5805,Z1546,Z1546⟩,⟨Z2379,Z7359,Z2379,Z2379⟩,Z3174⟩,⟨⟨(R Z933 u66 66),Z4400,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1817,Z6538,Z1817,Z1817⟩,⟨Z2593,Z7559,Z2593,Z2593⟩,Z3291⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3589,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u88 (R Z1253 u72 72) 88),Z4930,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨(R u8 Z2027 8),(R Z7101 u85 85),(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2850,Z7738,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z550 91),Z3787,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1449,Z5410,Z1449,Z1449⟩,⟨(R u108 Z2267 108),Z7238,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2974 121),Z7852,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z765,Z4180,Z765,Z765⟩,⟨(R u91 Z1586 91),Z6146,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2432,Z7387,Z2432,Z2432⟩,Z3203⟩,⟨⟨(R (R Z1011 u24 24) u52 52),Z4468,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u68 Z1860 68),Z6584,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2675,(R Z7591 u85 85),Z2675,Z2675⟩,Z3315⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72),Z3637,(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72)⟩,⟨Z1331,Z5098,Z1331,Z1331⟩,⟨(R u121 Z2100 121),Z7129,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2886,(R Z7763 u52 52),Z2886,Z2886⟩⟩,⟨⟨Z621,Z3833,Z621,Z621⟩,⟨Z1503,Z5530,Z1503,Z1503⟩,⟨(R u37 Z2294 37),Z7267,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4252,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u88 Z1650 88),Z6370,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u108 Z2466 108),Z7514,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3246⟩,⟨⟨(R u68 Z1035 68),Z4536,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u101 Z1891 101),(R Z6658 u52 52),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2693,(R Z7620 u85 85),Z2693,Z2693⟩,Z3390⟩⟩,⟨⟨⟨Z406,Z3694,Z406,Z406⟩,⟨(R u91 Z1381 91),Z5228,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2155 108),(R Z7159 u52 52),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2915 57),(R Z7791 u52 52),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z671,Z3881,Z671,Z671⟩,⟨Z1526,Z5636,Z1526,Z1526⟩,⟨Z2342,Z7310,Z2342,Z2342⟩,(R u121 Z3132 121)⟩,⟨⟨Z896,Z4320,Z896,Z896⟩,⟨Z1759,(R Z6440 u85 85),Z1759,Z1759⟩,⟨Z2548,(R Z7535 u52 52),Z2548,Z2548⟩,Z3270⟩,⟨⟨(R u88 Z1136 88),Z4600,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u101 Z1932 101),Z7047,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2754,Z7694,Z2754,Z2754⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3563,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1229 88),Z4688,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u101 Z1985 101),Z7086,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2803,Z7725,Z2803,Z2803⟩⟩,⟨⟨Z497,Z3754,Z497,Z497⟩,⟨(R u27 Z1403 27),Z5292,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2255 108),Z7210,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2946,Z7836,Z2946,Z2946⟩⟩,⟨⟨(R Z720 u80 80),Z4112,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u27 Z1554 27),Z6106,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2388,Z7365,Z2388,Z2388⟩,Z3187⟩,⟨⟨(R u27 Z941 27),Z4420,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1846 108),Z6548,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2618 u52 52),Z7564,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3602,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5006,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2032,(R Z7105 u85 85),Z2032,Z2032⟩,⟨Z2856,(R Z7744 u52 52),Z2856,Z2856⟩⟩,⟨⟨(R u91 Z558 91),Z3811,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1469,Z5474,Z1469,Z1469⟩,⟨(R u108 Z2271 108),Z7243,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z771 u80 80),Z4200,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1596 91),Z6178,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2437,(R Z7393 u52 52),Z2437,Z2437⟩,Z3208⟩,⟨⟨(R (R (R Z1015 u4 4) u24 24) u52 52),Z4488,(R (R (R Z1015 u4 4) u24 24) u52 52),(R (R (R Z1015 u4 4) u24 24) u52 52)⟩,⟨(R u108 (R u68 Z1864 68) 108),Z6606,(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨Z2679,(R Z7597 u85 85),Z2679,Z2679⟩,Z3321⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z3644,(R u70 (R (R Z298 u66 66) u69 69) 70),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨Z1354,Z5165,Z1354,Z1354⟩,⟨Z2124,Z7134,Z2124,Z2124⟩,⟨Z2891,Z7770,Z2891,Z2891⟩⟩,⟨⟨Z640,Z3858,Z640,Z640⟩,⟨Z1507,Z5539,Z1507,Z1507⟩,⟨(R u101 Z2307 101),Z7271,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4268,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6388 u52 52),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 Z2473 108),Z7519,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3257⟩,⟨⟨Z1065,Z4552,Z1065,Z1065⟩,⟨(R u101 Z1896 101),(R Z6690 u52 52),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2698,(R Z7626 u85 85),Z2698,Z2698⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z424 1),Z3713,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1385 91),Z5235,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2168,(R Z7163 u52 52),Z2168,Z2168⟩,⟨(R u57 Z2929 57),(R Z7804 u52 52),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z677,Z3886,Z677,Z677⟩,⟨Z1534,Z5656,Z1534,Z1534⟩,⟨Z2351,Z7317,Z2351,Z2351⟩,(R u121 Z3142 121)⟩,⟨⟨Z904,Z4344,Z904,Z904⟩,⟨(R Z1763 u66 66),Z6501,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2563 u52 52),Z7541,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3274⟩,⟨⟨(R u70 Z1140 70),Z4616,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u101 Z1936 101),Z7051,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2766,Z7699,Z2766,Z2766⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3512,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1162,Z4640,Z1162,Z1162⟩,⟨Z1958,Z7058,Z1958,Z1958⟩,⟨Z2775,Z7706,Z2775,Z2775⟩⟩,⟨⟨Z455,Z3721,Z455,Z455⟩,⟨(R u91 Z1392 91),Z5245,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2195 u44 44),(R Z7168 u52 52),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2934 121),Z7809,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4064,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1539,Z5715,Z1539,Z1539⟩,⟨Z2367,Z7347,Z2367,Z2367⟩,Z3155⟩,⟨⟨Z918,Z4368,Z918,Z918⟩,⟨Z1787,Z6522,Z1787,Z1787⟩,⟨Z2582,Z7552,Z2582,Z2582⟩,Z3279⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3570,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1238 88),Z4708,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u101 Z1996 101),Z7092,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2815,Z7730,Z2815,Z2815⟩⟩,⟨⟨(R Z507 u66 66),Z3773,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u91 Z1424 91),Z5301,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2260 108),(R Z7217 u85 85),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2951 57),Z7842,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z729 16),Z4140,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u27 Z1565 27),Z6125,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2406,(R Z7373 u52 52),Z2406,Z2406⟩,Z3195⟩,⟨⟨(R u91 Z973 91),Z4440,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z6558,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2639,(R Z7582 u85 85),Z2639,Z2639⟩,Z3305⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3615,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1319,Z5066,Z1319,Z1319⟩,⟨(R Z2061 u72 72),Z7122,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨Z2862,(R Z7755 u52 52),Z2862,Z2862⟩⟩,⟨⟨(R u68 Z593 68),Z3818,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1495 u85 85),Z5498,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u37 Z2278 37),Z7251,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z2998⟩,⟨⟨(R u16 Z778 16),Z4228,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u16 Z1622 16),Z6254,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u16 Z2450 16),(R Z7495 u85 85),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3219⟩,⟨⟨(R u88 (R u68 Z1027 68) 88),Z4508,(R u88 (R u68 Z1027 68) 88),(R u88 (R u68 Z1027 68) 88)⟩,⟨(R u37 Z1880 37),(R Z6615 u52 52),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2685,(R Z7606 u85 85),Z2685,Z2685⟩,Z3331⟩⟩,⟨⟨⟨Z346,Z3666,Z346,Z346⟩,⟨(R u27 Z1364 27),Z5187,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2139 u44 44),(R Z7141 u52 52),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u88 Z2898 88),Z7775,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z656,Z3863,Z656,Z656⟩,⟨Z1512,Z5578,Z1512,Z1512⟩,⟨(R u101 Z2320 101),Z7284,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u1 Z849 1),Z4288,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6418 u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2516 121),Z7525,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3263⟩,⟨⟨Z1102,Z4572,Z1102,Z1102⟩,⟨Z1905,Z7037,Z1905,Z1905⟩,⟨(R u37 Z2710 37),(R Z7631 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 Z1180 88),Z4660,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u37 Z1962 37),Z7063,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2779,Z7710,Z2779,Z2779⟩⟩,⟨⟨Z478,Z3743,Z478,Z478⟩,⟨(R u27 Z1396 27),Z5262,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2205 108),Z7178,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2939 121),(R Z7813 u52 52),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u70 Z705 70),Z4080,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1543,Z5747,Z1543,Z1543⟩,⟨Z2376,Z7356,Z2376,Z2376⟩,Z3169⟩,⟨⟨Z927,Z4388,Z927,Z927⟩,⟨Z1813,Z6532,Z1813,Z1813⟩,⟨Z2590,Z7556,Z2590,Z2590⟩,Z3283⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3577,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z4724,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u101 Z2000 101),(R Z7097 u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2837,Z7735,Z2837,Z2837⟩⟩,⟨⟨(R u27 Z522 27),Z3783,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1428 91),Z5375,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2264 108),(R Z7224 u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z2955 57),Z7846,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z761,Z4164,Z761,Z761⟩,⟨(R u91 Z1580 91),Z6134,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2429,Z7383,Z2429,Z2429⟩,Z3200⟩,⟨⟨(R u91 Z982 91),Z4456,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u68 Z1857 68),Z6570,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2645,(R Z7587 u85 85),Z2645,Z2645⟩,Z3312⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3632,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1327,Z5093,Z1327,Z1327⟩,⟨(R u57 Z2070 57),Z7126,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7759 u52 52),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3828,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1500,Z5519,Z1500,Z1500⟩,⟨(R u37 Z2287 37),Z7257,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u16 Z784 16),Z4244,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u88 Z1641 88),Z6288,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u108 Z2462 108),(R Z7499 u85 85),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3239⟩,⟨⟨(R u68 Z1031 68),Z4524,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u37 Z1888 37),Z6622,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2690,(R Z7610 u85 85),Z2690,Z2690⟩,Z3382⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3690,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1378 91),Z5215,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2144 108),Z7146,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u88 Z2903 88),Z7786,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z668 u69 69),Z3873,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1521,Z5601,Z1521,Z1521⟩,⟨Z2330,(R Z7288 u52 52),Z2330,Z2330⟩,(R u57 Z3112 57)⟩,⟨⟨Z883,Z4304,Z883,Z883⟩,⟨Z1734,(R (R Z6434 u52 52) u85 85),Z1734,Z1734⟩,⟨(R u121 Z2529 121),Z7529,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3267⟩,⟨⟨(R u88 (R u70 Z1133 70) 88),Z4588,(R u88 (R u70 Z1133 70) 88),(R u88 (R u70 Z1133 70) 88)⟩,⟨(R u37 Z1910 37),Z7043,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u101 Z2740 101),Z7691,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3525,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1184 88),Z4676,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u37 Z1972 37),(R Z7082 u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2797,Z7721,Z2797,Z2797⟩⟩,⟨⟨Z484,Z3749,Z484,Z484⟩,⟨(R u27 Z1400 27),Z5266,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2252 108),Z7205,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2943 121),(R Z7833 u52 52),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u70 Z715 70),Z4100,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1547,Z5829,Z1547,Z1547⟩,⟨Z2380,Z7360,Z2380,Z2380⟩,Z3178⟩,⟨⟨(R Z934 u66 66),Z4408,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1818,Z6539,Z1818,Z1818⟩,⟨Z2594,(R Z7561 u52 52),Z2594,Z2594⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4931,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u8 Z2029 8),(R Z7102 u85 85),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2853,Z7739,Z2853,Z2853⟩⟩,⟨⟨(R u91 Z554 91),Z3789,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1455,Z5425,Z1455,Z1455⟩,⟨(R u108 Z2268 108),Z7239,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z766,Z4184,Z766,Z766⟩,⟨(R u91 Z1590 91),(R Z6154 u52 52),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2433,(R Z7388 u52 52),Z2433,Z2433⟩,Z3205⟩,⟨⟨(R (R (R Z1012 u4 4) u24 24) u52 52),Z4472,(R (R (R Z1012 u4 4) u24 24) u52 52),(R (R (R Z1012 u4 4) u24 24) u52 52)⟩,⟨(R u108 Z1861 108),(R Z6586 u52 52),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2676,(R (R Z7593 u52 52) u85 85),Z2676,Z2676⟩,Z3316⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72),Z3639,(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72)⟩,⟨Z1347,Z5100,Z1347,Z1347⟩,⟨(R u121 Z2106 121),Z7131,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2888,(R Z7764 u52 52),Z2888,Z2888⟩⟩,⟨⟨Z630,Z3835,Z630,Z630⟩,⟨Z1504,Z5536,Z1504,Z1504⟩,⟨(R u37 Z2296 37),(R Z7268 u52 52),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4256,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R Z1655 u80 80),Z6372,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u108 Z2467 108),Z7516,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3247⟩,⟨⟨Z1044,Z4540,Z1044,Z1044⟩,⟨(R u101 Z1892 101),(R Z6676 u52 52),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2695,(R Z7622 u85 85),Z2695,Z2695⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z408 1),Z3707,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1382 91),Z5230,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2156 108),Z7160,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2917 57),(R Z7792 u52 52),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u16 Z672 16),Z3882,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1527,Z5639,Z1527,Z1527⟩,⟨Z2345,Z7312,Z2345,Z2345⟩,(R u121 Z3136 121)⟩,⟨⟨Z898,Z4324,Z898,Z898⟩,⟨(R Z1760 u66 66),Z6493,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2551,Z7536,Z2551,Z2551⟩,Z3271⟩,⟨⟨(R u88 (R u70 Z1137 70) 88),Z4604,(R u88 (R u70 Z1137 70) 88),(R u88 (R u70 Z1137 70) 88)⟩,⟨(R u101 Z1933 101),Z7048,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2758,Z7695,Z2758,Z2758⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3564,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1231 88),Z4692,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u101 Z1986 101),Z7087,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2804,Z7726,Z2804,Z2804⟩⟩,⟨⟨Z498,Z3756,Z498,Z498⟩,⟨(R u27 Z1404 27),Z5294,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2256 108),(R Z7211 u52 52),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2947 57),(R Z7837 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z724,Z4116,Z724,Z724⟩,⟨(R u27 Z1558 27),Z6113,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2389,(R Z7366 u52 52),Z2389,Z2389⟩,Z3188⟩,⟨⟨(R u27 Z945 27),Z4424,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u68 Z1848 68),Z6550,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2619 u52 52),Z7565,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3301⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3603,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5008,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2054,(R Z7106 u85 85),Z2054,Z2054⟩,⟨Z2857,Z7745,Z2857,Z2857⟩⟩,⟨⟨Z565,Z3813,Z565,Z565⟩,⟨Z1470,Z5479,Z1470,Z1470⟩,⟨(R u108 Z2272 108),(R Z7244 u52 52),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z772 u80 80),Z4204,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1597 91),Z6194,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2438,Z7395,Z2438,Z2438⟩,Z3209⟩,⟨⟨(R u68 Z1018 68),Z4492,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1873 37),Z6608,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2680,(R Z7599 u85 85),Z2680,Z2680⟩,Z3323⟩⟩,⟨⟨⟨Z300,Z3645,Z300,Z300⟩,⟨Z1355,Z5171,Z1355,Z1355⟩,⟨Z2134,Z7135,Z2134,Z2134⟩,⟨(R u88 Z2892 88),Z7771,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z642,Z3859,Z642,Z642⟩,⟨Z1508,Z5540,Z1508,Z1508⟩,⟨(R u101 Z2310 101),Z7278,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u16 Z800 16),Z4272,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6394,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u108 Z2478 108),Z7520,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3258⟩,⟨⟨Z1066,Z4556,Z1066,Z1066⟩,⟨(R u101 Z1898 101),(R Z6692 u52 52),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2699,(R (R Z7627 u52 52) u85 85),Z2699,Z2699⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z434 65),Z3715,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1387 91),Z5236,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2170,Z7164,Z2170,Z2170⟩,⟨(R u121 Z2930 121),Z7805,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z678,Z3887,Z678,Z678⟩,⟨Z1535,Z5659,Z1535,Z1535⟩,⟨Z2352,(R Z7324 u85 85),Z2352,Z2352⟩,(R u121 Z3143 121)⟩,⟨⟨Z906,Z4348,Z906,Z906⟩,⟨Z1765,Z6502,Z1765,Z1765⟩,⟨(R Z2565 u52 52),(R Z7542 u52 52),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3275⟩,⟨⟨(R u70 Z1141 70),Z4620,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u101 Z1937 101),Z7052,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2768,Z7700,Z2768,Z2768⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3514,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1163,Z4644,Z1163,Z1163⟩,⟨(R u37 Z1959 37),Z7059,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2776,Z7707,Z2776,Z2776⟩⟩,⟨⟨Z459,Z3722,Z459,Z459⟩,⟨(R u91 Z1393 91),Z5246,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2198 108),(R Z7169 u52 52),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2935 121),Z7810,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z690,Z4068,Z690,Z690⟩,⟨Z1540,Z5736,Z1540,Z1540⟩,⟨Z2368,Z7348,Z2368,Z2368⟩,Z3158⟩,⟨⟨Z920,Z4372,Z920,Z920⟩,⟨Z1788,Z6524,Z1788,Z1788⟩,⟨Z2587,(R Z7553 u52 52),Z2587,Z2587⟩,Z3280⟩⟩,⟨⟨⟨Z88,Z3572,Z88,Z88⟩,⟨(R u88 Z1240 88),Z4712,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u101 Z1997 101),Z7093,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2824,Z7731,Z2824,Z2824⟩⟩,⟨⟨(R Z509 u66 66),Z3776,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u91 Z1425 91),Z5327,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2261 108),(R Z7219 u85 85),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2952 57),(R Z7843 u52 52),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 Z732 16),Z4144,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u27 Z1566 27),Z6126,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2414,Z7374,Z2414,Z2414⟩,Z3196⟩,⟨⟨(R u91 Z977 91),Z4444,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u68 Z1854 68),Z6560,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2641,(R Z7583 u85 85),Z2641,Z2641⟩,Z3306⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3616,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1321,Z5067,Z1321,Z1321⟩,⟨(R Z2062 u72 72),Z7123,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨Z2867,Z7756,Z2867,Z2867⟩⟩,⟨⟨(R u108 Z595 108),Z3823,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1496,Z5509,Z1496,Z1496⟩,⟨(R u37 Z2281 37),(R Z7253 u52 52),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4232,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R Z1628 u24 24),Z6256,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u16 Z2451 16),(R Z7496 u85 85),(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3233⟩,⟨⟨(R u88 Z1028 88),Z4512,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u37 Z1882 37),(R Z6616 u52 52),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2686,(R Z7607 u85 85),Z2686,Z2686⟩,Z3337⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3668,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u27 Z1368 27),Z5189,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2140 u44 44),Z7142,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u88 Z2900 88),Z7782,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z660,Z3864,Z660,Z660⟩,⟨Z1513,Z5579,Z1513,Z1513⟩,⟨(R u101 Z2322 101),Z7285,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3100⟩,⟨⟨(R u65 Z859 65),Z4292,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1712,(R Z6420 u85 85),Z1712,Z1712⟩,⟨(R u121 Z2519 121),Z7526,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3264⟩,⟨⟨Z1104,Z4576,Z1104,Z1104⟩,⟨(R u37 Z1906 37),Z7039,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u37 Z2714 37),(R Z7632 u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3521,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u88 Z1181 88),Z4664,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u37 Z1969 37),(R Z7064 u52 52),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2790,Z7711,Z2790,Z2790⟩⟩,⟨⟨Z480,Z3745,Z480,Z480⟩,⟨(R u27 Z1397 27),Z5263,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2222,Z7180,Z2222,Z2222⟩,⟨(R u121 Z2940 121),(R Z7814 u52 52),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u70 Z706 70),Z4084,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1544,Z5751,Z1544,Z1544⟩,⟨Z2377,Z7357,Z2377,Z2377⟩,Z3172⟩,⟨⟨(R Z930 u66 66),Z4392,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1814,Z6534,Z1814,Z1814⟩,⟨Z2591,(R Z7557 u52 52),Z2591,Z2591⟩,Z3284⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3578,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u88 (R Z1250 u72 72) 88),Z4728,(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨Z2011,(R Z7098 u85 85),Z2011,Z2011⟩,⟨Z2839,Z7736,Z2839,Z2839⟩⟩,⟨⟨(R u27 Z531 27),Z3784,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1429 91),Z5380,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2265 108),(R Z7225 u85 85),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2956 57),(R Z7849 u52 52),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z763,Z4172,Z763,Z763⟩,⟨(R u91 Z1584 91),Z6136,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2430,(R Z7384 u52 52),Z2430,Z2430⟩,Z3201⟩,⟨⟨Z985,Z4460,Z985,Z985⟩,⟨(R u108 Z1858 108),Z6571,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2646,(R Z7588 u85 85),Z2646,Z2646⟩,Z3313⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3633,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1329,Z5095,Z1329,Z1329⟩,⟨(R u57 Z2083 57),Z7127,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R (R Z2884 u24 24) u52 52),Z7760,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3829,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1501,Z5521,Z1501,Z1501⟩,⟨(R u37 Z2290 37),(R Z7261 u52 52),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4247,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u88 Z1643 88),Z6362,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2463,Z7512,Z2463,Z2463⟩,Z3241⟩,⟨⟨(R u88 (R u68 Z1032 68) 88),Z4528,(R u88 (R u68 Z1032 68) 88),(R u88 (R u68 Z1032 68) 88)⟩,⟨(R u101 Z1889 101),Z6624,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2691,(R Z7611 u85 85),Z2691,Z2691⟩,Z3384⟩⟩,⟨⟨⟨(R u16 (R u8 Z362 8) 16),Z3691,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u91 Z1379 91),Z5216,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2145 108),Z7149,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u88 Z2904 88),Z7788,(R u88 Z2904 88),(R u88 Z2904 88)⟩⟩,⟨⟨(R Z669 u69 69),Z3875,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1524,Z5606,Z1524,Z1524⟩,⟨Z2340,Z7290,Z2340,Z2340⟩,(R u57 Z3116 57)⟩,⟨⟨Z892,Z4308,Z892,Z892⟩,⟨Z1735,(R (R Z6436 u52 52) u85 85),Z1735,Z1735⟩,⟨Z2541,Z7531,Z2541,Z2541⟩,Z3268⟩,⟨⟨(R u88 Z1134 88),Z4592,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u37 Z1911 37),Z7044,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R Z2748 u85 85),Z7692,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1200 u85 85),Z4680,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1973 37),Z7084,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2800,(R Z7723 u52 52),Z2800,Z2800⟩⟩,⟨⟨Z485,Z3750,Z485,Z485⟩,⟨(R u27 Z1401 27),Z5270,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2253 108),Z7207,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2944 121),Z7834,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z716,Z4104,Z716,Z716⟩,⟨Z1549,Z5841,Z1549,Z1549⟩,⟨Z2381,Z7362,Z2381,Z2381⟩,Z3181⟩,⟨⟨(R Z935 u66 66),Z4412,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1819,Z6540,Z1819,Z1819⟩,⟨Z2613,(R Z7562 u52 52),Z2613,Z2613⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3593,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4935,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u8 Z2030 8),(R (R Z7103 u52 52) u85 85),(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2854,Z7742,Z2854,Z2854⟩⟩,⟨⟨(R u91 Z555 91),Z3792,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1456,Z5441,Z1456,Z1456⟩,⟨(R u108 Z2269 108),Z7240,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z768,Z4188,Z768,Z768⟩,⟨(R u91 Z1591 91),Z6158,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2434,Z7389,Z2434,Z2434⟩,Z3206⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z4476,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u108 (R u68 Z1862 68) 108),(R Z6588 u52 52),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨Z2677,(R Z7594 u85 85),Z2677,Z2677⟩,Z3317⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72),Z3641,(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72)⟩,⟨Z1350,Z5104,Z1350,Z1350⟩,⟨Z2112,Z7132,Z2112,Z2112⟩,⟨(R u88 Z2889 88),(R Z7765 u52 52),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z634,Z3841,Z634,Z634⟩,⟨Z1505,Z5537,Z1505,Z1505⟩,⟨Z2299,Z7269,Z2299,Z2299⟩,Z3052⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4260,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1659,Z6382,Z1659,Z1659⟩,⟨Z2469,Z7517,Z2469,Z2469⟩,Z3251⟩,⟨⟨Z1046,Z4544,Z1046,Z1046⟩,⟨(R u101 Z1894 101),Z6678,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2696,(R (R Z7623 u52 52) u85 85),Z2696,Z2696⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3708,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1383 91),Z5231,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2157 108),Z7161,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2923 57),Z7794,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u16 Z674 16),Z3883,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1531,Z5648,Z1531,Z1531⟩,⟨Z2348,Z7314,Z2348,Z2348⟩,(R u121 Z3137 121)⟩,⟨⟨Z901,Z4328,Z901,Z901⟩,⟨(R Z1761 u66 66),Z6494,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2558,Z7537,Z2558,Z2558⟩,Z3272⟩,⟨⟨(R u70 Z1138 70),Z4608,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u101 Z1934 101),(R Z7049 u52 52),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2760,Z7696,Z2760,Z2760⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3566,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u88 Z1232 88),Z4696,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u101 Z1987 101),Z7089,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2806,(R Z7727 u52 52),Z2806,Z2806⟩⟩,⟨⟨Z501,Z3757,Z501,Z501⟩,⟨(R u91 Z1421 91),Z5295,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2257 108),Z7212,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2948 57),(R Z7838 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z725 16),Z4120,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u27 Z1559 27),Z6114,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2392,Z7367,Z2392,Z2392⟩,Z3192⟩,⟨⟨(R u27 Z954 27),Z4428,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1850,Z6552,Z1850,Z1850⟩,⟨Z2626,Z7566,Z2626,Z2626⟩,Z3302⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3604,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5010,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2058,Z7118,Z2058,Z2058⟩,⟨Z2858,Z7746,Z2858,Z2858⟩⟩,⟨⟨(R u16 Z566 16),Z3814,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1483,Z5492,Z1483,Z1483⟩,⟨(R u108 Z2273 108),Z7246,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z773 u80 80),Z4212,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1598 91),Z6202,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u16 Z2439 16),(R Z7490 u85 85),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3210⟩,⟨⟨Z1019,Z4496,Z1019,Z1019⟩,⟨(R u37 Z1875 37),Z6610,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2682,(R Z7600 u85 85),Z2682,Z2682⟩,Z3325⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3661,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1356,Z5174,Z1356,Z1356⟩,⟨Z2135,Z7136,Z2135,Z2135⟩,⟨(R u88 Z2894 88),(R Z7772 u52 52),(R u88 Z2894 88),(R u88 Z2894 88)⟩⟩,⟨⟨Z643,Z3860,Z643,Z643⟩,⟨Z1509,Z5570,Z1509,Z1509⟩,⟨(R u101 Z2311 101),(R Z7279 u52 52),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z830,Z4276,Z830,Z830⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6396,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2485 u80 80),Z7521,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3259⟩,⟨⟨Z1067,Z4560,Z1067,Z1067⟩,⟨(R u101 Z1899 101),(R Z6694 u52 52),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2700,(R (R Z7628 u52 52) u85 85),Z2700,Z2700⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z437 65),Z3716,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1388 91),Z5241,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2191 u44 44),Z7165,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2931 121),Z7806,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z681,Z3888,Z681,Z681⟩,⟨Z1536,Z5660,Z1536,Z1536⟩,⟨Z2353,(R Z7326 u85 85),Z2353,Z2353⟩,(R u121 Z3144 121)⟩,⟨⟨Z908,Z4356,Z908,Z908⟩,⟨Z1771,Z6503,Z1771,Z1771⟩,⟨(R Z2567 u52 52),Z7543,(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3276⟩,⟨⟨Z1148,Z4624,Z1148,Z1148⟩,⟨(R u101 (R u70 Z1938 70) 101),Z7054,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,⟨Z2770,(R Z7701 u52 52),Z2770,Z2770⟩,Z3496⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26791 ok26791)
