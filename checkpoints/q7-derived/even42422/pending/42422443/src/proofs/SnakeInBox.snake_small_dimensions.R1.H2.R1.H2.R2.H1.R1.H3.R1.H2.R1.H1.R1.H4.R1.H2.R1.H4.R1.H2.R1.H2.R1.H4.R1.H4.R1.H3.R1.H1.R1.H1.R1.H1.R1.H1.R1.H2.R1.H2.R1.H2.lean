import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s37092 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 8707908146763358076998) (lf 57349)) (node (lf 10625756967207516209176) (lf 7822131139562495524888) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557105825) (lf 8560009900915381501960) (lf 106115557105825) (lf 106115557105825)) (node (lf 62129722712165) (lf 107762072190996) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 106507) (lf 3342673) (lf 106507) (lf 106507)) (node (lf 15906250925) (lf 1135017067730141212) (lf 15906250925) (lf 15906250925)) (node (lf 1941701) (lf 7674512144379207122956) (lf 1941701) (lf 1941701)) (node (lf 70926083956785) (lf 9445615755937240875034) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10268893319) (lf 3359103) (lf 10268893319) (lf 10268893319)) (node (lf 16443220149) (lf 9297996777246626889772) (lf 16443220149) (lf 16443220149)) (node (lf 8389353557) (lf 8781587004781436207116) (lf 8389353557) (lf 8389353557)) (node (lf 141303956185273) (lf 108863462883376) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914654638235) (lf 138550008840236) (lf 103914654638235) (lf 103914654638235)) (node (lf 95509714830349899516968988) (lf 8855464099248444571744) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13134568226422340206660) (lf 8560172033800502018062) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 70927023743073) (lf 130853695766576) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 872488965) (lf 3408169) (lf 8781713142954398154832) (lf 872488965)) (node (lf 1008911880453062808) (lf 109961632088092) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 811075) (lf 8707655911099364409352) (lf 811075) (lf 811075)) (node (lf 16980517101) (lf 140747421515796) (lf 16980517101) (lf 16980517101))) (node (node (lf 95668115988614) (lf 3490145) (lf 95668115988614) (lf 95668115988614)) (node (lf 97318524477583) (lf 8486529180390187106332) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513271053890756686) (lf 9445426597056309575692) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507057660081) (lf 96767761055776) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88520954929289) (lf 116558433779736) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362543145) (lf 9371954890327439704108) (lf 4362543145) (lf 4362543145)) (node (lf 69825364451359) (lf 5682263785514463297550) (lf 69825364451359) (lf 69825364451359)) (node (lf 139654890217658) (lf 1605700) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 18144022454287) (lf 116560715481146) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100905971885) (lf 5239505895649074839560) (lf 139100905971885) (lf 139100905971885)) (node (lf 61029808365639) (lf 140747018862606) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304359002361) (lf 114361826410556) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1006706695) (lf 3522869) (lf 9445804944504986124382) (lf 1006706695)) (node (lf 1026919682631024772) (lf 8412490002516081475612) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 12027736550504384708614) (lf 9445669789237164769288) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 69826438291503) (lf 9445453626350655242266) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 3244397) (lf 1220629) (lf 1220629)) (node (lf 62125695688749) (lf 1080973872335814686) (lf 62125695688749) (lf 62125695688749)) (node (lf 117661972979858) (lf 129751768203276) (lf 117661972979858) (lf 117661972979858)) (node (lf 2007251) (lf 8191201133424225517600) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957988797898440714) (lf 138548935098396) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 105016045559963) (lf 1035937877941076026) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510338081) (lf 87970459942926) (lf 6510338081) (lf 6510338081)) (node (lf 1153060609606975724) (lf 130855843250256) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 122606352326807) (lf 15034024032) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228243487) (lf 5682236760618164142088) (lf 4228243487) (lf 4228243487)) (node (lf 1908841) (lf 9445426601454356086804) (lf 1908841) (lf 1908841)) (node (lf 141303419248833) (lf 114362363281476) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 13356032135) (lf 13356032135)) (node (lf 57728186064937) (lf 900822190524940316) (lf 57728186064937) (lf 57728186064937)) (node (lf 1044949476249747652) (lf 5903597691702104670220) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129856946257) (lf 8707655920994969059354) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108525703317) (lf 3506547) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607917) (lf 1080987063388209192) (lf 132504104607917) (lf 132504104607917)) (node (lf 1540282755446259734) (lf 7305793435686459179020) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 16712114389) (lf 8707800039481580060704) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537051025429) (lf 15435874344) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860085) (lf 9372081002112122585152) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564843680) (lf 140747018862606) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 140204578824415) (lf 7305793455477668479024) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8191210140077751713934) (lf 136354475212896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356162593) (lf 8559955857719852957704) (lf 35738356162593) (lf 35738356162593)) (node (lf 136905372803301) (lf 130851816718356) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227913) (lf 9445777908613570691140) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 90119) (lf 3162395) (lf 122059750096976) (lf 90119)) (node (lf 106113677910169) (lf 8855446045267516456984) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197695665) (lf 107761266884616) (lf 141300197695665) (lf 141300197695665)) (node (lf 59930565189677) (lf 9445615752638705991700) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1206980094170578948) (lf 3473751) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 15906349229) (lf 8486457122796149047324) (lf 15906349229) (lf 15906349229)) (node (lf 5436465223) (lf 9445399575458545303564) (lf 5436465223) (lf 5436465223)) (node (lf 141303419363565) (lf 122056126218266) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671546503) (lf 3506559) (lf 10671546503) (lf 10671546503)) (node (lf 1396149973103722518) (lf 9298023798844391161900) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 8389402653) (lf 129751768203276) (lf 8389402653) (lf 8389402653)) (node (lf 136905574121656) (lf 127555160834096) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 88521223348365) (lf 13423198254) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916399665325) (lf 9372026976508780085344) (lf 103916399665325) (lf 103916399665325)) (node (lf 15906676963) (lf 108861181181966) (lf 15906676963) (lf 15906676963)) (node (lf 70926889590881) (lf 8781650074967428808752) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4630618117) (lf 3375405) (lf 129757271130206) (lf 4630618117)) (node (lf 1859747) (lf 1035913683047612444) (lf 1859747) (lf 1859747)) (node (lf 1459221259480481796) (lf 8560136001704948105224) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104127590573) (lf 9445732846229017837588) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95668115988614) (lf 3424613) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403519221903) (lf 9371972895929856196636) (lf 131403519221903) (lf 131403519221903)) (node (lf 184725470445649) (lf 87970325725196) (lf 184725470445649) (lf 184725470445649)) (node (lf 141303419117745) (lf 114359947362336) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 101715631349897) (lf 94568469331996) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120639513) (lf 9372062976718496792620) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862871) (lf 7231790287708884205582) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889492541) (lf 130855037943876) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 34636831121423) (lf 131953878499386) (lf 34636831121423) (lf 34636831121423)) (node (lf 9298023808194401697964) (lf 76974940848136) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407277777123) (lf 8781695092272004923406) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358969537) (lf 130854501072956) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 2617368583) (lf 3473719) (lf 9445804952201567518828) (lf 2617368583)) (node (lf 3154452519) (lf 9371720694350722990108) (lf 3154452519) (lf 3154452519)) (node (lf 127008023044231) (lf 130851011411976) (lf 127008023044231) (lf 127008023044231)) (node (lf 140203907735783) (lf 108861986488346) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 83417800140907063963435012) (lf 3162479) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416605737) (lf 1008901980485435432) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704818709) (lf 7305703363693911605260) (lf 5704818709) (lf 5704818709)) (node (lf 137455329886418) (lf 7674728328156437577760) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 102815008776339) (lf 117658348077086) (lf 102815008776339) (lf 102815008776339)) (node (lf 104466222637210) (lf 1080973874617516096) (lf 104466222637210) (lf 104466222637210)) (node (lf 8657838161) (lf 8560009904213916385294) (lf 8657838161) (lf 8657838161)) (node (lf 1153060609204256956) (lf 1933420) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 87421577519247) (lf 16913072252) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575599) (lf 7231763262812585050120) (lf 12953575599) (lf 12953575599)) (node (lf 66528037642343) (lf 87970862596116) (lf 66528037642343) (lf 66528037642343)) (node (lf 9482770506746634698944) (lf 9445669822222513602628) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1188963496369373188) (lf 3342661) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10920940892388331929608) (lf 9150422815860589019164) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1044949476249747592) (lf 7674485122781442850828) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 70926084202577) (lf 103364428267546) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 117110136348821) (lf 3408249) (lf 117110136348821) (lf 117110136348821)) (node (lf 1080969475564880044) (lf 1035953265466703912) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122060220809366) (lf 8560172032700990390284) (lf 122060220809366) (lf 122060220809366)) (node (lf 16980549813) (lf 129753110380576) (lf 16980549813) (lf 16980549813))) (node (node (lf 4093878299) (lf 17046683688) (lf 4093878299) (lf 4093878299)) (node (lf 35738221977645) (lf 1144037464077221984) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504023779) (lf 8560081961807954444302) (lf 15504023779) (lf 15504023779)) (node (lf 1153061709118554302) (lf 8560172052492199690288) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 53328528793629) (lf 131956697071716) (lf 53328528793629) (lf 53328528793629)) (node (lf 70922862567457) (lf 5903651732698609958920) (lf 70922862567457) (lf 70922862567457)) (node (lf 1117024664621465828) (lf 96766955749396) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244301) (lf 114362497499206) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 140751448047696) (lf 77978150488493595035746308)) (node (lf 123705863938201) (lf 7895918118056491204636) (lf 123705863938201) (lf 123705863938201)) (node (lf 9445602264933595545776) (lf 122054918258696) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 68726792429613) (lf 114359142055956) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 94568470126724) (lf 3195229) (lf 94568470126724) (lf 94568470126724)) (node (lf 26941189316623) (lf 9371900838335818137628) (lf 26941189316623) (lf 26941189316623)) (node (lf 6375989319) (lf 6936669403027247153164) (lf 6375989319) (lf 6375989319)) (node (lf 132507192074417) (lf 140747824168986) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1253401) (lf 1144019866924638272) (lf 1253401) (lf 1253401)) (node (lf 1564839) (lf 1080973873275338796) (lf 1564839) (lf 1564839)) (node (lf 1567320846489042972) (lf 8707863078881247084556) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 8389615723) (lf 108864268189756) (lf 8389615723) (lf 8389615723))) (node (node (lf 6936696433977169445004) (lf 102266661453876) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100906021037) (lf 8855473108646722584676) (lf 139100906021037) (lf 139100906021037)) (node (lf 15638241477) (lf 114358739402766) (lf 15638241477) (lf 15638241477)) (node (lf 70926889394241) (lf 7305793462074738245692) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1122437) (lf 3506479) (lf 130857453863016) (lf 1122437)) (node (lf 12148121733) (lf 1144000075715117084) (lf 12148121733) (lf 12148121733)) (node (lf 13490495621) (lf 8560172030501967134728) (lf 13490495621) (lf 13490495621)) (node (lf 1957999) (lf 8781713109969049321492) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 3408231) (lf 1812127763) (lf 1812127763)) (node (lf 1071961176731410598) (lf 9298239962830412316700) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 132506252353737) (lf 8781370831999322030092) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464107209818288) (lf 129753110380576) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 828746454143238280) (lf 105563585773596) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526425) (lf 9297996781644673400884) (lf 12953526425) (lf 12953526425)) (node (lf 139653010940118) (lf 8781316789903305113614) (lf 139653010940118) (lf 139653010940118)) (node (lf 114852675792889672658419772) (lf 122059079008326) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 52231030431759) (lf 13423345728) (lf 52231030431759) (lf 52231030431759)) (node (lf 9298023808193998979228) (lf 7674476113383164837896) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 128108608413863) (lf 9445804900524521013262) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304224751841) (lf 9445777904215524180028) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 9597689991) (lf 3277117) (lf 9597689991) (lf 9597689991)) (node (lf 15503515811) (lf 7822203199355556839452) (lf 15503515811) (lf 15503515811)) (node (lf 126458200121478) (lf 9445732839631948070920) (lf 126458200121478) (lf 126458200121478)) (node (lf 139654084813030) (lf 127553684439066) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 83418980840616371656237060) (lf 3309935) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11215908654132681343016) (lf 1116998268757737512) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 117112082825364) (lf 8707655913298387664908) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121131061) (lf 8781532972581023940640) (lf 8121131061) (lf 8121131061))) (node (node (lf 102265051635858) (lf 11543085096) (lf 102265051635858) (lf 102265051635858)) (node (lf 137451705688218) (lf 9150593972437638709312) (lf 137451705688218) (lf 137451705688218)) (node (lf 12987084341976450596896) (lf 107761669537806) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 69826438225983) (lf 130856782774366) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 122608365592731) (lf 138552693194836) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325087) (lf 5682263782215928414216) (lf 12819325087) (lf 12819325087)) (node (lf 62129454227497) (lf 103364025614356) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195139) (lf 130855037943876) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110511187370119) (lf 3293511) (lf 110511187370119) (lf 110511187370119)) (node (lf 1417261) (lf 8265006121918684200988) (lf 1417261) (lf 1417261)) (node (lf 876623) (lf 9445372553860781031436) (lf 876623) (lf 876623)) (node (lf 62129722695761) (lf 8781496940485470027802) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230218758660702340) (lf 3506553) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1387172460931514421) (lf 1117019159478976552) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 745555) (lf 7674737324360576057356) (lf 745555) (lf 745555)) (node (lf 9298276040562678857908) (lf 8781650066171335786528) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 2214830093) (lf 105564659515436) (lf 2214830093) (lf 2214830093)) (node (lf 68723839311917) (lf 1080990367828803686) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 7305757407988951777294) (lf 1876069) (lf 1876069)) (node (lf 2105473) (lf 108863462883376) (lf 2105473) (lf 2105473))) (node (node (lf 35736342732825) (lf 136354877866086) (lf 35736342732825) (lf 35736342732825)) (node (lf 96718788228421268019740704) (lf 7305604282303086018568) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1117024664621449416) (lf 8781442893991406600212) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3162383) (lf 122059079008326) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204359) (lf 3277089) (lf 9445732879214366670928) (lf 1204359)) (node (lf 1008894837821505688) (lf 774704900767809564) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9445602263833815416992) (lf 140746616209416) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13429788191944845590572) (lf 122055723565076) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961593105863866925062) (lf 3211615) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 61026049777679) (lf 8855446047466539712540) (lf 61026049777679) (lf 61026049777679)) (node (lf 6375989263) (lf 84671790792716) (lf 6375989263) (lf 6375989263)) (node (lf 141303419347177) (lf 8707908122574102265882) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10330428900450345598996) (lf 10200875032) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515577) (lf 8486511174787770613804) (lf 1515577) (lf 1515577)) (node (lf 53332690034775) (lf 8781695091172493295628) (lf 53332690034775) (lf 53332690034775)) (node (lf 8255266875) (lf 129754989428796) (lf 8255266875) (lf 8255266875))) (node (node (lf 846763051944411276) (lf 131953475846196) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 139101174472885) (lf 9150666050922397696102) (lf 139101174472885) (lf 139101174472885)) (node (lf 1892455) (lf 122055320911886) (lf 1892455) (lf 1892455)) (node (lf 70926084087873) (lf 9445615774628938547260) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1220741) (lf 3326257) (lf 140753461313646) (lf 1220741)) (node (lf 98967590551684) (lf 7084324429206577840156) (lf 98967590551684) (lf 98967590551684)) (node (lf 1630279) (lf 8191246156226359771144) (lf 1630279) (lf 1630279)) (node (lf 69826572574823) (lf 6936696432321592819738) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10403111059) (lf 3309929) (lf 10403111059) (lf 10403111059)) (node (lf 1071961176664227982) (lf 9372080982320913285148) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6107619411) (lf 107761535320076) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 96767761055776) (lf 811091) (lf 811091))) (node (node (lf 17044376608787) (lf 125354795368476) (lf 17044376608787) (lf 17044376608787)) (node (lf 1531963) (lf 1135017069340753972) (lf 1531963) (lf 1531963)) (node (lf 139652943757470) (lf 7231817309306648477710) (lf 139652943757470) (lf 139652943757470)) (node (lf 141304224719085) (lf 1704016) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521357615247) (lf 136352327729216) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523358271) (lf 8707493781512778776584) (lf 8523358271) (lf 8523358271)) (node (lf 1071984270166999206) (lf 7231817312605183361044) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 141304224555201) (lf 108864805060676) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10134610055) (lf 3440961) (lf 10134610055) (lf 10134610055)) (node (lf 1035923583015338118) (lf 6862999529118679597084) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614601) (lf 9445795890026731372552) (lf 114912455614601) (lf 114912455614601)) (node (lf 139654017630382) (lf 7305703371390492999706) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 99516339626131) (lf 3359091) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124835161333661736) (lf 126457259802664) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1761367) (lf 103363488743436) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 9445624766435030515744) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143888236557) (lf 1638440) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738222026781) (lf 9298239982621621616704) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345375905) (lf 122055320911886) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358985967) (lf 140753058660456) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8191075032088930599054) (lf 139652339056726) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325151) (lf 6936642379230459625480) (lf 17114325151) (lf 17114325151)) (node (lf 132506789404901) (lf 1212436) (lf 132506789404901) (lf 132506789404901)) (node (lf 3547567) (lf 8781650085962545086532) (lf 3547567) (lf 3547567)))) (node (node (node (lf 109960357789828) (lf 3211601) (lf 109960357789828) (lf 109960357789828)) (node (lf 59927477723149) (lf 1026930676673052700) (lf 59927477723149) (lf 59927477723149)) (node (lf 12175328519692063621130) (lf 6493920523659648335884) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 62129722499121) (lf 8191237158922709663770) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5838675991) (lf 3375485) (lf 5838675991) (lf 5838675991)) (node (lf 103916265447573) (lf 6862999537914772619308) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376087579) (lf 114358605185036) (lf 6376087579) (lf 6376087579)) (node (lf 1693419988130267192) (lf 9445795903220870905888) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 4093878293) (lf 125355869110316) (lf 4093878293) (lf 4093878293)) (node (lf 68723570810909) (lf 8855446078252865290324) (lf 68723570810909) (lf 68723570810909)) (node (lf 59930430971973) (lf 8781496933888400261134) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023841345) (lf 8560226095687728234544) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10625612834976808796184) (lf 138555109113976) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 141300197744801) (lf 8781343808202534502408) (lf 141300197744801) (lf 141300197744801)) (node (lf 7449960547) (lf 8191201126827155750932) (lf 7449960547) (lf 7449960547)) (node (lf 3326223) (lf 140750776959046) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 90117) (lf 3424537) (lf 9445777909713082318918) (lf 90117)) (node (lf 88521357631641) (lf 7822284261949826400280) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197728433) (lf 8707583853505326350344) (lf 141300197728433) (lf 141300197728433)) (node (lf 68727060930667) (lf 8560172037099036901396) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 122891) (lf 3359063) (lf 122891) (lf 122891)) (node (lf 103915728511117) (lf 1144024266984898588) (lf 103915728511117) (lf 103915728511117)) (node (lf 1613965) (lf 81373255860236) (lf 1613965) (lf 1613965)) (node (lf 111225898279995991999184944) (lf 8191246166121964421146) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 14429659287) (lf 3383707) (lf 14429659287) (lf 14429659287)) (node (lf 16443154581) (lf 8265006130714777223212) (lf 16443154581) (lf 16443154581)) (node (lf 6107602973) (lf 9445669791436188024844) (lf 6107602973) (lf 6107602973)) (node (lf 140754200461544) (lf 114361021104176) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 86322065875085) (lf 139649520484396) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557187765) (lf 8855473106447699329120) (lf 106115557187765) (lf 106115557187765)) (node (lf 13134604255219359170628) (lf 8707745986390446866446) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 70927023743041) (lf 140749300564016) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1409359877) (lf 3424553) (lf 9445795929609149972560) (lf 1409359877)) (node (lf 1335331) (lf 954848888546983964) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 7231970428395444469768) (lf 1613893) (lf 1613893)) (node (lf 139104396091565) (lf 8560289130689348747284) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10604372102) (lf 3514795) (lf 10604372102) (lf 10604372102)) (node (lf 131403519221927) (lf 8855464061865049227292) (lf 131403519221927) (lf 131403519221927)) (node (lf 184724396580942) (lf 87970325725196) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419314385) (lf 103364830920736) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 88520954912905) (lf 131951596797976) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120705081) (lf 9150666019036560490540) (lf 8120705081) (lf 8120705081)) (node (lf 69825364418591) (lf 81373390077966) (lf 69825364418591) (lf 69825364418591)) (node (lf 2072701) (lf 122058944790596) (lf 2072701) (lf 2072701))) (node (node (lf 34636831121435) (lf 123157785346106) (lf 34636831121435) (lf 34636831121435)) (node (lf 139100905971869) (lf 5460866824533992112136) (lf 139100905971869) (lf 139100905971869)) (node (lf 61029808136231) (lf 8707863079980758712334) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304359002337) (lf 122058407919676) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1543577607) (lf 3359031) (lf 8781713156148537688168) (lf 1543577607)) (node (lf 125356406571140) (lf 8855211860285916020764) (lf 125356406571140) (lf 125356406571140)) (node (lf 98531217821735768159698950) (lf 122054918258696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110620845065368920025317422) (lf 96767358402586) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46731190509587) (lf 3260781) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737416622121) (lf 8855446048566051340318) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 130851279847436) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 8560136014899087638560) (lf 2056419) (lf 2056419))) (node (node (lf 87421711769747) (lf 139648446742556) (lf 87421711769747) (lf 87421711769747)) (node (lf 138001528627387) (lf 1080973874214862906) (lf 138001528627387) (lf 138001528627387)) (node (lf 70925010329681) (lf 6936696425724523053070) (lf 70925010329681) (lf 70925010329681)) (node (lf 1153060609606975676) (lf 140751448047696) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 105014166282383) (lf 15436677222) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341871) (lf 78074452492296) (lf 8523341871) (lf 8523341871)) (node (lf 62129454243941) (lf 87970862596116) (lf 62129454243941) (lf 62129454243941)) (node (lf 9482770506747171700960) (lf 8191291225207982391364) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128457) (lf 7822257242551085383708) (lf 57727649128457) (lf 57727649128457)) (node (lf 936859236700815496) (lf 78074720927756) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856946225) (lf 8781442897289941483546) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 99516071190661) (lf 3539315) (lf 99516071190661) (lf 99516071190661)) (node (lf 105564995961004) (lf 1117015860944044072) (lf 105564995961004) (lf 105564995961004)) (node (lf 122609976631495) (lf 7674728317161321299980) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114357) (lf 9445669802431304302624) (lf 16712114357) (lf 16712114357))) (node (node (lf 1946378261) (lf 16107044904) (lf 1946378261) (lf 1946378261)) (node (lf 33539064438813) (lf 1080987069293920352) (lf 33539064438813) (lf 33539064438813)) (node (lf 140752589553824) (lf 7231916388498450808846) (lf 140752589553824) (lf 140752589553824)) (node (lf 140204578824383) (lf 7674728336952530599984) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1318945) (lf 138553498501216) (lf 1318945) (lf 1318945)) (node (lf 35738222010401) (lf 8707529810309797806088) (lf 35738222010401) (lf 35738222010401)) (node (lf 132506789388489) (lf 140747421515796) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326217) (lf 8781713136357328388164) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155655) (lf 3195163) (lf 127557308317776) (lf 155655)) (node (lf 123705863954585) (lf 6346391615862070296604) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197695649) (lf 108860778528776) (lf 141300197695649) (lf 141300197695649)) (node (lf 68726792478765) (lf 108861583835156) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1206988890263601156) (lf 3490135) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15906218125) (lf 8855392004271011168284) (lf 15906218125) (lf 15906218125)) (node (lf 6376005711) (lf 5903651734897633214476) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107185) (lf 127553684439066) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429708439) (lf 3539327) (lf 14429708439) (lf 14429708439)) (node (lf 1564857) (lf 9371810775139363586092) (lf 1564857) (lf 1564857)) (node (lf 8389304349) (lf 130851279847436) (lf 8389304349) (lf 8389304349)) (node (lf 140754200363192) (lf 129754184122416) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 103914654638229) (lf 123156980039726) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399665309) (lf 9298276029010826690656) (lf 103916399665309) (lf 103916399665309)) (node (lf 15369789637) (lf 8191246159524894654478) (lf 15369789637) (lf 15369789637)) (node (lf 70926889590849) (lf 8707908134668730171440) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4630683653) (lf 3440941) (lf 130856782774366) (lf 4630683653)) (node (lf 12148121763) (lf 1080949679992406044) (lf 12148121763) (lf 12148121763)) (node (lf 11953940565910645915652) (lf 8781496930589865377800) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676909) (lf 8707908119275567382548) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 3457381) (lf 1204243) (lf 1204243)) (node (lf 131403384938639) (lf 8855473069064303984668) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206729) (lf 8191075021639542636556) (lf 15101206729) (lf 15101206729)) (node (lf 9445818464107210014928) (lf 1310752) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 6789122479188201341064) (lf 95667980976156) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526453) (lf 9372080991117006307372) (lf 12953526453) (lf 12953526453)) (node (lf 123710025162911) (lf 81373390077966) (lf 123710025162911) (lf 123710025162911)) (node (lf 8658067517) (lf 140750642741316) (lf 8658067517) (lf 8658067517))) (node (node (lf 52229017165839) (lf 136351925076026) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298023808194401697948) (lf 6493884492663606050824) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 128108608643271) (lf 9445777878926756741134) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358904033) (lf 140750105870396) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4764852231) (lf 3522871) (lf 4764852231) (lf 4764852231)) (node (lf 6912548903) (lf 6862972507520915324956) (lf 6912548903) (lf 6912548903)) (node (lf 126458200129735) (lf 140746616209416) (lf 126458200129735) (lf 126458200129735)) (node (lf 132507192058031) (lf 114359544709146) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 83418980732527781374738436) (lf 3211631) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695672361) (lf 109963645501480) (lf 62125695672361) (lf 62125695672361)) (node (lf 117112149942421) (lf 7674638245168773726220) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389599349) (lf 107762877497376) (lf 8389599349) (lf 8389599349))) (node (node (lf 837756402579759250) (lf 123155906297886) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 137451705696443) (lf 8265096213702441074752) (lf 137451705696443) (lf 137451705696443)) (node (lf 6510223393) (lf 8707583856803861233678) (lf 6510223393) (lf 6510223393)) (node (lf 2089087) (lf 1949806) (lf 2089087) (lf 2089087))) (node (node (lf 122606218076311) (lf 17047289982) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575583) (lf 78074452492296) (lf 12953575583) (lf 12953575583)) (node (lf 62129454243881) (lf 8560009907512451268628) (lf 62129454243881) (lf 62129454243881)) (node (lf 9482770504547611443392) (lf 122058944790596) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1188972292462395396) (lf 3162439) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 10920940896786378440712) (lf 9297996768450533867548) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1044949476249731208) (lf 78074720927756) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 70926084202545) (lf 8191201130125690634266) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 6641530511650192507012) (lf 3424633) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131954281685166) (lf 1080989262411497512) (lf 131954281685166) (lf 131954281685166)) (node (lf 118211594469526) (lf 8707745985290935238668) (lf 118211594469526) (lf 118211594469526)) (node (lf 16443547861) (lf 130852622024736) (lf 16443547861) (lf 16443547861))) (node (node (lf 18143888187405) (lf 95669054717996) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738221977629) (lf 1035953272043389028) (lf 35738221977629) (lf 35738221977629)) (node (lf 15369789603) (lf 8707655914397899292686) (lf 15369789603) (lf 15369789603)) (node (lf 1153061709118423230) (lf 8707746005082144538672) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 35736342749209) (lf 136354743648356) (lf 35736342749209) (lf 35736342749209)) (node (lf 35737953509409) (lf 84671522357256) (lf 35737953509409) (lf 35737953509409)) (node (lf 1080992019110461640) (lf 8191147083631627206676) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260685) (lf 8191291226307494019142) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 8560289163674697580624) (lf 1106053)) (node (lf 123708011454621) (lf 8264852999531353325596) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595545760) (lf 127552476479496) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13429788193594314408036) (lf 8560226080294565445652) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1171471) (lf 3277149) (lf 1171471) (lf 1171471)) (node (lf 34637904994319) (lf 8265105201110486532124) (lf 34637904994319) (lf 34637904994319)) (node (lf 7449731143) (lf 7231817308207136849932) (lf 7449731143) (lf 7449731143)) (node (lf 141303419363537) (lf 8560289133987883630618) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 18143619768329) (lf 1080987063388209163) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564823) (lf 8265105209906579554348) (lf 1564823) (lf 1564823)) (node (lf 1567320846086340636) (lf 8781650055176219508748) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 8389615675) (lf 1540156) (lf 8389615675) (lf 8389615675))) (node (node (lf 720662262378037388) (lf 105565196386356) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 139100906021021) (lf 9150621013826612281444) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443613413) (lf 8560226076996030562318) (lf 16443613413) (lf 16443613413)) (node (lf 70926621089889) (lf 107764756545596) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 13221568645) (lf 3178801) (lf 140753058660456) (lf 13221568645)) (node (lf 15369412781) (lf 6420241642551826022428) (lf 15369412781) (lf 15369412781)) (node (lf 125908377215173) (lf 8707745983091911983112) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129856929895) (lf 9445795896623801139220) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10134659219) (lf 3424615) (lf 10134659219) (lf 10134659219)) (node (lf 1071953480082833550) (lf 9372026939125384740892) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131956429430984) (lf 9445453618654073847820) (lf 131956429430984) (lf 131956429430984)) (node (lf 9445818463007429755056) (lf 130852622024736) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 828750302635278472) (lf 13423050780) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711688377) (lf 9298023803242437673012) (lf 16711688377) (lf 16711688377)) (node (lf 123160269340830) (lf 84671925010446) (lf 123160269340830) (lf 123160269340830)) (node (lf 141304224768237) (lf 127556637229126) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 86440483642843358226989070) (lf 116561118134336) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1564735) (lf 76974940848136) (lf 1564735) (lf 1564735)) (node (lf 131407143526599) (lf 5903651739295679725588) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224751809) (lf 8781713131959281877052) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 10134560903) (lf 3309885) (lf 10134560903) (lf 10134560903)) (node (lf 11745419399) (lf 8264925057125391384604) (lf 11745419399) (lf 11745419399)) (node (lf 128106595147973) (lf 8707908112678497615880) (lf 128106595147973) (lf 128106595147973)) (node (lf 131957436235950) (lf 129752707727386) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 86321931657363) (lf 3441009) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124826914795126824) (lf 1144019866924613672) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 134154714497172) (lf 8781442889593360089100) (lf 134154714497172) (lf 134154714497172)) (node (lf 8389566565) (lf 9445615759235775758368) (lf 8389566565) (lf 8389566565))) (node (node (lf 102265185853586) (lf 11677319208) (lf 102265185853586) (lf 102265185853586)) (node (lf 1548349) (lf 9298167925027583557696) (lf 1548349) (lf 1548349)) (node (lf 141302345490641) (lf 108861181181966) (lf 141302345490641) (lf 141302345490641)) (node (lf 14093889002893577404478) (lf 140752387571806) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 122606218043535) (lf 139652204838996) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 5903624711100845686792) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738601) (lf 107762072190996) (lf 66527500738601) (lf 66527500738601)) (node (lf 3252619) (lf 140750642741316) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110511187370117) (lf 3162443) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538393350157) (lf 9298023790048298139676) (lf 33538393350157) (lf 33538393350157)) (node (lf 647179) (lf 5682263784414951669772) (lf 647179) (lf 647179)) (node (lf 62129722695729) (lf 7305793443383040573466) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7822230220957683957892) (lf 3539321) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11363716799950966136852) (lf 1117024657037197352) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1007707) (lf 108861046964236) (lf 1007707) (lf 1007707)) (node (lf 1693423836756607080) (lf 9445732852826087604256) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 4093911069) (lf 13423181868) (lf 4093911069) (lf 4093911069)) (node (lf 68723839311901) (lf 1117019164847833190) (lf 68723839311901) (lf 68723839311901)) (node (lf 57731139264581) (lf 103363622961166) (lf 57731139264581) (lf 57731139264581)) (node (lf 70927023841401) (lf 8191246178216592326704) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 53328528777241) (lf 136355548954736) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691421857) (lf 7674539163777948139528) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449976939) (lf 7231970434992514236436) (lf 7449976939) (lf 7449976939)) (node (lf 3211535) (lf 127556637229126) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335431) (lf 3326241) (lf 8707908152260916215888) (lf 1335431)) (node (lf 8265006124671624773784) (lf 783712100156768284) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 565315) (lf 7231916385199915925512) (lf 565315) (lf 565315)) (node (lf 13429788193594314358828) (lf 127553281785876) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9961593105864873598986) (lf 3318163) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 61027123585039) (lf 9150593952646429409308) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449731087) (lf 8191048000041778364428) (lf 7449731087) (lf 7449731087)) (node (lf 132507057856689) (lf 8781695098869074690074) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10330428896601853558792) (lf 94568200896536) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543157) (lf 8855446056262632734764) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701911) (lf 9445777877827245113356) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114833147) (lf 130854501072956) (lf 17114833147) (lf 17114833147))) (node (node (lf 846764701413179532) (lf 138550545711156) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115557073053) (lf 9298276037806919712880) (lf 106115557073053) (lf 106115557073053)) (node (lf 57731273482311) (lf 127552879132686) (lf 57731273482311) (lf 57731273482311)) (node (lf 116061638510497148659695712) (lf 108864268189756) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 13221666949) (lf 3375413) (lf 8781695136252470034526) (lf 13221666949)) (node (lf 125356406571170) (lf 900814493943431196) (lf 125356406571170) (lf 125356406571170)) (node (lf 12027736550504854511682) (lf 114358336749576) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129856897071) (lf 87971265249306) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161207443) (lf 3539307) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 7895981169550786134046) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 114358605185036) (lf 14430150867) (lf 14430150867)) (node (lf 1666398940121808978) (lf 8191147090228696973344) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 32437673631771) (lf 126454307012636) (lf 32437673631771) (lf 32437673631771)) (node (lf 67624059232283) (lf 8855446060660679245876) (lf 67624059232283) (lf 67624059232283)) (node (lf 1843297) (lf 84671925010446) (lf 1843297) (lf 1843297)) (node (lf 141304224719037) (lf 122059750096976) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 105014166282395) (lf 138551351017536) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341807) (lf 8781280757807751200776) (lf 4228341807) (lf 4228341807)) (node (lf 1044962122311188646) (lf 84672327663636) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 141303956250849) (lf 8191246189211708604484) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663433) (lf 7084360458003596869660) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147913) (lf 9445804897225986129928) (lf 128106595147913) (lf 128106595147913)) (node (lf 1974385) (lf 96767358402586) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283283) (lf 3391859) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783085) (lf 131954818023464) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641372183) (lf 8191201122429109239820) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564533) (lf 114359947362336) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477275) (lf 14227767336) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311931) (lf 9372026958916594040896) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589668560) (lf 127552879132686) (lf 140752589668560) (lf 140752589668560)) (node (lf 141304358887647) (lf 140753327095916) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8191210140627843104918) (lf 125359358771296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9371810785588751483038) (lf 7231790284410349322248) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108608659657) (lf 122055723565076) (lf 128108608659657) (lf 128108608659657)) (node (lf 3383707) (lf 9445732872617296904260) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900803497552822404) (lf 3244369) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1351139265865973805) (lf 1035937875927810076) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 1712325) (lf 6936642381429482881036) (lf 1712325) (lf 1712325)) (node (lf 70926084153425) (lf 8560172040397571784730) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 5838725143) (lf 3391869) (lf 5838725143) (lf 5838725143)) (node (lf 12416622741) (lf 7084360466799689891884) (lf 12416622741) (lf 12416622741)) (node (lf 6510305365) (lf 8191291194421656813580) (lf 6510305365) (lf 6510305365)) (node (lf 1693423836756508728) (lf 9445804910420125663264) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 4093878285) (lf 126455380754476) (lf 4093878285) (lf 4093878285)) (node (lf 68723570745373) (lf 9150593983432754987092) (lf 68723570745373) (lf 68723570745373)) (node (lf 64328477483077) (lf 7305793436785970806798) (lf 64328477483077) (lf 64328477483077)) (node (lf 70927023808625) (lf 122057602613296) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 10625756950164884652056) (lf 139654620758136) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557171377) (lf 9445426594857286320136) (lf 106115557171377) (lf 106115557171377)) (node (lf 8255299691) (lf 8560136008302017871892) (lf 8255299691) (lf 8255299691)) (node (lf 3227925) (lf 8560289158177139441734) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 155653) (lf 3490073) (lf 8781713137456840015942) (lf 155653)) (node (lf 106113677910173) (lf 8265096191712208519192) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197728417) (lf 96766150443016) (lf 141300197728417) (lf 141300197728417)) (node (lf 62129722712109) (lf 8707745989688981749780) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 221195) (lf 3408215) (lf 221195) (lf 221195)) (node (lf 130304812916909) (lf 8265096193911231774748) (lf 130304812916909) (lf 130304812916909)) (node (lf 1941645) (lf 8559955859918876213260) (lf 1941645) (lf 1941645)) (node (lf 111225898279995991730552880) (lf 8560226083593100328986) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10671546515) (lf 3441023) (lf 10671546515) (lf 10671546515)) (node (lf 1098981675520925844) (lf 8855301941074556616748) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 8389402709) (lf 122055186694156) (lf 8389402709) (lf 8389402709)) (node (lf 1153058410180968632) (lf 1441840) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 103914386186389) (lf 102266258800686) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557187741) (lf 9150666047623862812768) (lf 106115557187741) (lf 106115557187741)) (node (lf 13134604257418583777348) (lf 8781532962685419290638) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 70927023611969) (lf 8560289146082511536176) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4630585349) (lf 3457321) (lf 9445804936808404729936) (lf 4630585349)) (node (lf 159435763007523) (lf 1008892084880736284) (lf 159435763007523) (lf 159435763007523)) (node (lf 1459221260487139394) (lf 7305757404690416893960) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16175177901) (lf 8707863083279293595668) (lf 16175177901) (lf 16175177901))) (node (node (lf 11678113926) (lf 3375461) (lf 11678113926) (lf 11678113926)) (node (lf 105015240155279) (lf 9150611967044938924060) (lf 105015240155279) (lf 105015240155279)) (node (lf 184725470322766) (lf 6936696424625011425292) (lf 184725470322766) (lf 184725470322766)) (node (lf 141303419314353) (lf 107762877497376) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 101715631349909) (lf 86871887822876) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825541145) (lf 9372026947921477763116) (lf 3825541145) (lf 3825541145)) (node (lf 105784551419033653416149022) (lf 6493920524759159963662) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8389615725) (lf 127556503011396) (lf 8389615725) (lf 8389615725))) (node (node (lf 52229017165851) (lf 125356808634426) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100905906333) (lf 5682227753418909384712) (lf 139100905906333) (lf 139100905906333)) (node (lf 13208364209916567371814) (lf 8781650056275731136526) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 141304359002305) (lf 127555966140476) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4764803079) (lf 3408183) (lf 9445795942803289505896) (lf 4764803079)) (node (lf 1368103) (lf 9150359765465805717532) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 127552476479496) (lf 127008023060679) (lf 127008023060679)) (node (lf 110621361578709332567638062) (lf 103364428267546) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 46731190542357) (lf 3309933) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695688745) (lf 109962705862696) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704933445) (lf 140746884644876) (lf 5704933445) (lf 5704933445)) (node (lf 2056403) (lf 8707709967489032486944) (lf 2056403) (lf 2056403))) (node (node (lf 102815008792731) (lf 13423067166) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001394393243) (lf 8265096210403906191418) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332689952801) (lf 87970459942926) (lf 53332689952801) (lf 53332689952801)) (node (lf 1153060609606910140) (lf 1818718) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 122606352326799) (lf 16107765872) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341855) (lf 6493893499862860808200) (lf 8523341855) (lf 8523341855)) (node (lf 66527500755045) (lf 6936696429023057936404) (lf 66527500755045) (lf 66527500755045)) (node (lf 9482770506747171700928) (lf 8560226106682844512324) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1122313) (lf 3260741) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 8264979100320919928860) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560226109437932765320) (lf 6936615359831718608908) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129856913489) (lf 7231970438291049119770) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108257235077) (lf 3252619) (lf 117108257235077) (lf 117108257235077)) (node (lf 1080969475564880044) (lf 1135030259721961512) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 118211661586583) (lf 107761535320076) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 122056528871456) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537051025421) (lf 16643981352) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860077) (lf 1117015866312949856) (lf 68723570860077) (lf 68723570860077)) (node (lf 6913040483) (lf 96766553096206) (lf 6913040483) (lf 6913040483)) (node (lf 140203773386943) (lf 107763951239216) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18144022470681) (lf 139653010145376) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738221944865) (lf 8781316786604770230280) (lf 35738221944865) (lf 35738221944865)) (node (lf 136904835899593) (lf 7231916391796985692180) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178765) (lf 9445795923012080205892) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548871) (lf 3277083) (lf 129756331606096) (lf 548871)) (node (lf 123708011454623) (lf 6862900449926877265948) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197630113) (lf 114358336749576) (lf 141300197630113) (lf 141300197630113)) (node (lf 68727060930661) (lf 8191246162823429537812) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1206988891270258698) (lf 3539287) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1062952877965025420) (lf 9150539909450900865052) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449747535) (lf 84671790792716) (lf 7449747535) (lf 7449747535)) (node (lf 141303419363561) (lf 129752707727386) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14429642887) (lf 3309953) (lf 14429642887) (lf 14429642887)) (node (lf 1515687) (lf 1008916279237279788) (lf 1515687) (lf 1515687)) (node (lf 1567320846489043028) (lf 140746884644876) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 2056315) (lf 130853695766576) (lf 2056315) (lf 2056315))) (node (node (lf 103914654638221) (lf 131953073193006) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021045) (lf 9372063005305799114848) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906709733) (lf 8781541969884674048014) (lf 15906709733) (lf 15906709733)) (node (lf 70926889525345) (lf 8781695110963702595632) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 9463472261) (lf 3440943) (lf 140752387571806) (lf 9463472261)) (node (lf 15369347235) (lf 1116978477548240924) (lf 15369347235) (lf 15369347235)) (node (lf 14295834821) (lf 7674728314962298044424) (lf 14295834821) (lf 14295834821)) (node (lf 16980484269) (lf 8781695095570539806740) (lf 16980484269) (lf 16980484269))) (node (node (lf 1543675923) (lf 3539301) (lf 1543675923) (lf 1543675923)) (node (lf 131404458745999) (lf 9150620974244193681436) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948553) (lf 8560009903114404757516) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107210014896) (lf 122056528871456) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 720660063086346376) (lf 98966515908636) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12416622745) (lf 8265006131814288850990) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862815) (lf 8559955861018387841038) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389566573) (lf 114362497499206) (lf 8389566573) (lf 8389566573))) (node (node (lf 52228882915343) (lf 138550948364346) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401632412) (lf 6936606350433440595976) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131407277777095) (lf 8781713106670514438158) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358904001) (lf 8560289152679581302844) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 4764917767) (lf 4764917767)) (node (lf 6912598055) (lf 7084333436405832597532) (lf 6912598055) (lf 6912598055)) (node (lf 117661167575174) (lf 8707863076682223829000) (lf 117661167575174) (lf 117661167575174)) (node (lf 140203907735727) (lf 1261594) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83418980840616371656237074) (lf 3244399) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 62126769446957) (lf 1008908577555300392) (lf 62126769446957) (lf 62126769446957)) (node (lf 134704470204565) (lf 96766418878476) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131109) (lf 8191237162221244547104) (lf 8121131109) (lf 8121131109))) (node (node (lf 86871888846994) (lf 131951999451166) (lf 86871888846994) (lf 86871888846994)) (node (lf 1126004373065261210) (lf 8412724209487914467392) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8657838113) (lf 96766553096206) (lf 8657838113) (lf 8657838113)) (node (lf 70927023726687) (lf 2097280) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 105014032031887) (lf 123159530176596) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114341567) (lf 8559928836122088685576) (lf 17114341567) (lf 17114341567)) (node (lf 66527500754985) (lf 8707583860102396117012) (lf 66527500754985) (lf 66527500754985)) (node (lf 9482761497348356702400) (lf 127556503011396) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1188972293469052934) (lf 3211591) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 89464347826477860678582280) (lf 9371783744745506291740) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 647235) (lf 8559928838321111941132) (lf 647235) (lf 647235)) (node (lf 62129856716849) (lf 8560136011600552755226) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822122132367603810436) (lf 3449251) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 131954281685164) (lf 1117018059967332392) (lf 131954281685164) (lf 131954281685164)) (node (lf 122060220711062) (lf 8781532961585907662860) (lf 122060220711062) (lf 122060220711062)) (node (lf 16443547829) (lf 140748226822176) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214830101) (lf 98967589650476) (lf 2214830101) (lf 2214830101)) (node (lf 68723839311925) (lf 1080989268317175908) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504007331) (lf 8781442890692871716878) (lf 15504007331) (lf 15504007331)) (node (lf 1153061708313116862) (lf 8781532981377116962864) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 53328528793625) (lf 139653278580836) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862469153) (lf 6936669400828223897608) (lf 70922862469153) (lf 70922862469153)) (node (lf 1117020816129425608) (lf 8560081965106489327636) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3293453) (lf 8781587036667273412678) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 8707863116264642429008) (lf 1204357)) (node (lf 123708011454617) (lf 9297870667660967264284) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933595480224) (lf 129751499767816) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13429734148749317144620) (lf 8781587009179482718228) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9961448981879698046982) (lf 3342685) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 61027123601455) (lf 9371909845535072895004) (lf 61027123601455) (lf 61027123601455)) (node (lf 5302181903) (lf 7305604284502109274124) (lf 5302181903) (lf 5302181903)) (node (lf 141303419363505) (lf 8707863086577828479002) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 18143619751945) (lf 1080987063388209219) (lf 18143619751945) (lf 18143619751945)) (node (lf 1368215) (lf 9371909854331165917228) (lf 1368215) (lf 1368215)) (node (lf 1567320846488993820) (lf 9445732841830971326476) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 8523833435) (lf 122058407919676) (lf 8523833435) (lf 8523833435))) (node (node (lf 846764701413228692) (lf 13423247412) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115557138605) (lf 9150666049822886068324) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906676933) (lf 8707800029585975410702) (lf 15906676933) (lf 15906676933)) (node (lf 70926621089857) (lf 8560172059089269456956) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 10000375941) (lf 3211569) (lf 130857722298476) (lf 10000375941)) (node (lf 15369347205) (lf 6641602571436743295004) (lf 15369347205) (lf 15369347205)) (node (lf 15369674949) (lf 8781532959386884407304) (lf 15369674949) (lf 15369674949)) (node (lf 69826572574827) (lf 9445804903823055896596) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10403094675) (lf 3457383) (lf 10403094675) (lf 10403094675)) (node (lf 1071961176731410574) (lf 9298275991627431346204) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5839167571) (lf 96766418878476) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 140748226822176) (lf 958563) (lf 958563))) (node (node (lf 828750302635262088) (lf 116558702215196) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622809) (lf 954873084245606452) (lf 16711622809) (lf 16711622809)) (node (lf 139653010940062) (lf 6493947546356924235790) (lf 139653010940062) (lf 139653010940062)) (node (lf 141304224768189) (lf 130855172161606) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 86441664369572614550798358) (lf 123158187999296) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592315) (lf 8190984947447971807240) (lf 4362592315) (lf 4362592315)) (node (lf 131407143297191) (lf 84672327663636) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224686305) (lf 9445804925813288452156) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (node (lf 15503581351) (lf 8412499009715336232988) (lf 15503581351) (lf 15503581351)) (node (lf 110514274869385) (lf 8781695088973470040072) (lf 110514274869385) (lf 110514274869385)) (node (lf 139654084812974) (lf 130852219371546) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 99516071190675) (lf 3457393) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124835161333678124) (lf 123158724870184) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1098995421161226388) (lf 7231970430594467725324) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389566549) (lf 108862389141536) (lf 8389566549) (lf 8389566549))) (node (node (lf 1286173) (lf 12482723880) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 9371954901322555981888) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025113761) (lf 114358739402766) (lf 123710025113761) (lf 123710025113761)) (node (lf 14093889002893577273406) (lf 129757942218856) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 122608365592719) (lf 123159664394326) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819226783) (lf 81372987424776) (lf 12819226783) (lf 12819226783)) (node (lf 66528037642281) (lf 108861583835156) (lf 66528037642281) (lf 66528037642281)) (node (lf 3318163) (lf 8560289157077627813956) (lf 3318163) (lf 3318163)))) (node (node (node (lf 83572078723204) (lf 3195211) (lf 83572078723204) (lf 83572078723204)) (node (lf 59927477755949) (lf 954873082634993692) (lf 59927477755949) (lf 59927477755949)) (node (lf 745539) (lf 5903624713299868942348) (lf 745539) (lf 745539)) (node (lf 70926084186193) (lf 7674728324857902694426) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 7822230220957885309060) (lf 3187075) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1387172460663054356) (lf 1135043453861691432) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 745499) (lf 8560181039900245147660) (lf 745499) (lf 745499)) (node (lf 13872528070710125199416) (lf 8707908125872637149216) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 33537050976269) (lf 116559775957036) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661785629) (lf 1117024662405972080) (lf 33538661785629) (lf 33538661785629)) (node (lf 59930162520133) (lf 8560136005003482988558) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023841393) (lf 114361021104176) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 53330676293661) (lf 138554572243056) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691323553) (lf 84671522357256) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315742819) (lf 7305757411287486660628) (lf 7315742819) (lf 7315742819)) (node (lf 3244303) (lf 129755660517446) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335443) (lf 3359011) (lf 8781695128555888640080) (lf 1335443)) (node (lf 1008911880453079196) (lf 837755296490520604) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 581699) (lf 96766150443016) (lf 581699) (lf 581699)) (node (lf 139104396091621) (lf 129752305074196) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81605370723245044522893318) (lf 3342687) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11142328850567662002214) (lf 9298167905236374257692) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1712209) (lf 8559982881516640485388) (lf 1712209) (lf 1712209)) (node (lf 141303419347153) (lf 9445777885523826507802) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 88520954929301) (lf 105563317338136) (lf 88520954929301) (lf 88520954929301)) (node (lf 3825639465) (lf 9150593961442522431532) (lf 3825639465) (lf 3825639465)) (node (lf 53332690001951) (lf 8781713105571002810380) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980598971) (lf 108864805060676) (lf 16980598971) (lf 16980598971))) (node (node (lf 1302559) (lf 105565599039546) (lf 1302559) (lf 1302559)) (node (lf 139101174472877) (lf 9372063014101892137072) (lf 139101174472877) (lf 139101174472877)) (node (lf 61029942616135) (lf 129751902421006) (lf 61029942616135) (lf 61029942616135)) (node (lf 116061638510497148122693696) (lf 8191246184813662093372) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1613957) (lf 3391797) (lf 9445777922907221852254) (lf 1613957)) (node (lf 125355869618308) (lf 7822194192156302082076) (lf 125355869618308) (lf 125355869618308)) (node (lf 12027664488512300269574) (lf 8560226073697495678984) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 69826572574767) (lf 8560009910810986151962) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161240211) (lf 3178861) (lf 14161240211) (lf 14161240211)) (node (lf 26941189365801) (lf 8264916051025648255006) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916691) (lf 1146892) (lf 14295916691) (lf 14295916691)) (node (lf 2056437) (lf 8560081971703559094304) (lf 2056437) (lf 2056437))) (node (node (lf 85232590831888008332066826) (lf 131951865233436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 67624193450011) (lf 8855301948771138011194) (lf 67624193450011) (lf 67624193450011)) (node (lf 6510338129) (lf 8191048001141289992206) (lf 6510338129) (lf 6510338129)) (node (lf 141304224653501) (lf 127557308317776) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 122606352326811) (lf 139650862661696) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228341791) (lf 9445363544462503018504) (lf 4228341791) (lf 4228341791)) (node (lf 1071984270166769830) (lf 8707556838504631844884) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 141303956250817) (lf 8560181070686570725444) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 9297969746852769595420) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 5460875833932270125068) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856946281) (lf 8191147086930162090010) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86321931657349) (lf 3424627) (lf 86321931657349) (lf 86321931657349)) (node (lf 132503030849709) (lf 136352864600104) (lf 132503030849709) (lf 132503030849709)) (node (lf 1540282755446358038) (lf 8560136003903971360780) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 16980582645) (lf 8191291205416773091360) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214830107) (lf 15033172008) (lf 2214830107) (lf 2214830107)) (node (lf 33539064504365) (lf 9298276011418640646208) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709957996704) (lf 129751902421006) (lf 123709957996704) (lf 123709957996704)) (node (lf 141304358887615) (lf 140753461313646) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8191210140627843104910) (lf 126458870415456) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1581121) (lf 81372987424776) (lf 1581121) (lf 1581121)) (node (lf 132506789404873) (lf 127553281785876) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178761) (lf 8707908145663846449220) (lf 3178761) (lf 3178761)))) (node (node (node (lf 109961364447366) (lf 3260753) (lf 109961364447366) (lf 109961364447366)) (node (lf 12685025453) (lf 1080973872201596956) (lf 12685025453) (lf 12685025453)) (node (lf 1941713) (lf 7231790286609372577804) (lf 1941713) (lf 1941713)) (node (lf 70926084153393) (lf 8707745992987516633114) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10268893331) (lf 3416479) (lf 10268893331) (lf 10268893331)) (node (lf 16443187381) (lf 9297969755648862617644) (lf 16443187381) (lf 16443187381)) (node (lf 8389402715) (lf 8560226075896518934540) (lf 8389402715) (lf 8389402715)) (node (lf 141303956283625) (lf 103365904662576) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88521223397525) (lf 131952938975276) (lf 88521223397525) (lf 88521223397525)) (node (lf 95509714830349899919622172) (lf 9298167936022699835476) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 64328745918533) (lf 7674728318260832927758) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023808609) (lf 127555160834096) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10625756967207516225564) (lf 139654889193596) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557171361) (lf 87970057289736) (lf 106115557171361) (lf 106115557171361)) (node (lf 13355992209000642732130) (lf 8781496937186935144468) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3277077) (lf 8781650087062056714310) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 548869) (lf 3522841) (lf 9445804931310846591046) (lf 548869)) (node (lf 123705863954589) (lf 8855392002071987912728) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115288670369) (lf 103363220307976) (lf 106115288670369) (lf 106115288670369)) (node (lf 68726792478821) (lf 8781532965983954173972) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1155085) (lf 3424599) (lf 1155085) (lf 1155085)) (node (lf 12684992653) (lf 8412670146501176623132) (lf 12684992653) (lf 12684992653)) (node (lf 129756332327052) (lf 8707529812508821061644) (lf 129756332327052) (lf 129756332327052)) (node (lf 132507192107241) (lf 9445669799132769419290) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429642899) (lf 3473791) (lf 14429642899) (lf 14429642899)) (node (lf 466983) (lf 9150449846254446313516) (lf 466983) (lf 466983)) (node (lf 6510256157) (lf 127552744914956) (lf 6510256157) (lf 6510256157)) (node (lf 140754200461496) (lf 122057602613296) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 103914386186381) (lf 105564793733166) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472891) (lf 9298240000213807661152) (lf 139101174472891) (lf 139101174472891)) (node (lf 15638241507) (lf 9445615749340171108366) (lf 15638241507) (lf 15638241507)) (node (lf 70926889590897) (lf 8707863098672456384560) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1409392645) (lf 3522857) (lf 127558247841886) (lf 1409392645)) (node (lf 1368227) (lf 1026906483658653724) (lf 1368227) (lf 1368227)) (node (lf 1459212463387459588) (lf 103363220307976) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16980484325) (lf 8781650059574266019860) (lf 16980484325) (lf 16980484325))) (node (node (lf 11678236815) (lf 3391845) (lf 11678236815) (lf 11678236815)) (node (lf 131404458762415) (lf 9298185919634883772444) (lf 131404458762415) (lf 131404458762415)) (node (lf 1513271053890756686) (lf 7674566187574735667212) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132506789224625) (lf 108862389141536) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 101715094446217) (lf 10469310492) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639529) (lf 9298276000423524368428) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424664121374) (lf 6936642382528994508814) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8658067565) (lf 129755526299716) (lf 8658067565) (lf 8658067565))) (node (node (lf 18144022421519) (lf 126456320278586) (lf 18144022421519) (lf 18144022421519)) (node (lf 7084401006900703232156) (lf 5903588682303826657288) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13208337187768711561254) (lf 8707908115977032499214) (lf 13208337187768711561254) (lf 13208337187768711561254)) (node (lf 141304358969569) (lf 129754989428796) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1543626759) (lf 3424567) (lf 9445804950002544263272) (lf 1543626759)) (node (lf 2751782947) (lf 9297933718055750565916) (lf 2751782947) (lf 2751782947)) (node (lf 127007083520135) (lf 129751499767816) (lf 127007083520135) (lf 127007083520135)) (node (lf 110621361578709332299202606) (lf 107762474844186) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 46732801155093) (lf 3342701) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446959) (lf 1008900880973791272) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852433477) (lf 7231916387398939181068) (lf 7852433477) (lf 7852433477)) (node (lf 1859795) (lf 7305793446681575456800) (lf 1859795) (lf 1859795))) (node (node (lf 102814874558611) (lf 116558836432926) (lf 102814874558611) (lf 102814874558611)) (node (lf 138001528610971) (lf 9150611983537613340730) (lf 138001528610971) (lf 138001528610971)) (node (lf 70925010329633) (lf 8191075022739054264334) (lf 70925010329633) (lf 70925010329633)) (node (lf 1139548161054703804) (lf 1900648) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 122608365609119) (lf 16644636792) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575611) (lf 6936615357632695353352) (lf 12953575611) (lf 12953575611)) (node (lf 57731273498665) (lf 7231844334202947633172) (lf 57731273498665) (lf 57731273498665)) (node (lf 9482770506747171569856) (lf 8781587035567761784900) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 9740061028098481635332) (lf 3293509) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 10920940896786848227366) (lf 8855274910680699322396) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1044945627757707400) (lf 7231763265011608305676) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129856913457) (lf 7305757414586021543962) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136316053) (lf 3375481) (lf 117110136316053) (lf 117110136316053)) (node (lf 131953275027628) (lf 1144037459110920232) (lf 131953275027628) (lf 131953275027628)) (node (lf 122609976533143) (lf 8191237151226128269324) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549845) (lf 127554087092256) (lf 16980549845) (lf 16980549845))) (node (node (lf 1946378253) (lf 16912449576) (lf 1946378253) (lf 1946378253)) (node (lf 68723570860061) (lf 1135030264822464608) (lf 68723570860061) (lf 68723570860061)) (node (lf 7181475939) (lf 8191147080333092323342) (lf 7181475939) (lf 7181475939)) (node (lf 1153061709118554334) (lf 8191237171017337569328) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 35736342749213) (lf 126459138850916) (lf 35736342749213) (lf 35736342749213)) (node (lf 70922862567473) (lf 9445399573259522048008) (lf 70922862567473) (lf 70922862567473)) (node (lf 136905372803273) (lf 7305703368091958116372) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195149) (lf 9445804930211334963268) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548883) (lf 3326235) (lf 130855843250256) (lf 548883)) (node (lf 106113677893785) (lf 7822131141761518780444) (lf 106113677893785) (lf 106113677893785)) (node (lf 7121298999747529801888) (lf 1114120) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 62129722662957) (lf 8781541973183208931348) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9887652997285959254020) (lf 3178845) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1433647) (lf 9298113862040845713436) (lf 1433647) (lf 1433647)) (node (lf 5436465167) (lf 6493947545257412608012) (lf 5436465167) (lf 5436465167)) (node (lf 132507192074449) (lf 130852219371546) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7895918115861830975622) (lf 15033171979) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515671) (lf 1035937877001551916) (lf 1515671) (lf 1515671)) (node (lf 1567305452923551772) (lf 8560289126291302236172) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 8523849851) (lf 107764756545596) (lf 8523849851) (lf 8523849851))) (node (node (lf 103914386137229) (lf 138550143057966) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916399599773) (lf 9372081019704308629600) (lf 103916399599773) (lf 103916399599773)) (node (lf 16443580645) (lf 9445624756539425865742) (lf 16443580645) (lf 16443580645)) (node (lf 70926889525313) (lf 8781713125362212110384) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 10000343173) (lf 3457327) (lf 129757942218856) (lf 10000343173)) (node (lf 15369412771) (lf 1134992876326158364) (lf 15369412771) (lf 15369412771)) (node (lf 15369576645) (lf 107761266884616) (lf 15369576645) (lf 15369576645)) (node (lf 1135039063399366828) (lf 9445777882225291624468) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1812111379) (lf 3359079) (lf 1812111379) (lf 1812111379)) (node (lf 855780697969049742) (lf 9150666010240467468316) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16175079633) (lf 8707583855704349605900) (lf 16175079633) (lf 16175079633)) (node (lf 8892402629997261095088) (lf 127554087092256) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 828750302635278484) (lf 102265050841116) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622837) (lf 7084387492795500675124) (lf 16711622837) (lf 16711622837)) (node (lf 140202699579551) (lf 8707529813608332689422) (lf 140202699579551) (lf 140202699579551)) (node (lf 8389500989) (lf 1622086) (lf 8389500989) (lf 8389500989))) (node (node (lf 52228882882575) (lf 139650460008506) (lf 52228882882575) (lf 52228882882575)) (node (lf 9298010295745849426076) (lf 7231754255613330292744) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 131407277777063) (lf 9445795893325266255886) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224751857) (lf 8781695117560772362300) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 4765048839) (lf 3522875) (lf 4765048839) (lf 4765048839)) (node (lf 11745419427) (lf 900815593455075356) (lf 11745419427) (lf 11745419427)) (node (lf 126457260597382) (lf 8781650052977196253192) (lf 126457260597382) (lf 126457260597382)) (node (lf 140203773452463) (lf 122056126218266) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980840616371454885892) (lf 3285391) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 62126769446953) (lf 1008911876090232872) (lf 62126769446953) (lf 62126769446953)) (node (lf 134154714497220) (lf 8560081960708442816524) (lf 134154714497220) (lf 134154714497220)) (node (lf 8121131093) (lf 8707745996286051516448) (lf 8121131093) (lf 8121131093))) (node (node (lf 102265185861787) (lf 139648580960286) (lf 102265185861787) (lf 102265185861787)) (node (lf 137451571470490) (lf 8855446067257749012544) (lf 137451571470490) (lf 137451571470490)) (node (lf 70925010214945) (lf 103363622961166) (lf 70925010214945) (lf 70925010214945)) (node (lf 69827243663455) (lf 127558247841886) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 122606218076303) (lf 131955623329876) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325103) (lf 8707502788712033533960) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642341) (lf 96766955749396) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162371) (lf 129755526299716) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188972293469052932) (lf 3227975) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 10920940896786848227336) (lf 900825489059872796) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 745551) (lf 8707502790911056789516) (lf 745551) (lf 745551)) (node (lf 70926084186217) (lf 8707709964190497603610) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7822230220957885309074) (lf 3473785) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482805) (lf 1080990361923141672) (lf 1482805) (lf 1482805)) (node (lf 778331) (lf 9445615748240659480588) (lf 778331) (lf 778331)) (node (lf 16443416757) (lf 8707863089876363362336) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537319477261) (lf 102266124582956) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738221912093) (lf 1117018065336205412) (lf 35738221912093) (lf 35738221912093)) (node (lf 126459139874978) (lf 7231970431693979353102) (lf 126459139874978) (lf 126459139874978)) (node (lf 1148555359906676926) (lf 7674737344151785357360) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 53330676293663) (lf 131956831289446) (lf 53330676293663) (lf 53330676293663)) (node (lf 96718788228421268288241696) (lf 7231817306008113594376) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117024664621465800) (lf 8707655917696434176020) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3326221) (lf 9445669823322025230406) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3211553) (lf 8781650092559614853200) (lf 1335429)) (node (lf 864779649745649816) (lf 9371657643955939688476) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9445602264933327044768) (lf 130851011411976) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13429788193594314407980) (lf 9445669795834234535956) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9961593097067773902854) (lf 3162463) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 61026184060943) (lf 8412724189696705167388) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449862223) (lf 7674539165976971395084) (lf 7449862223) (lf 7449862223)) (node (lf 132507191877809) (lf 9445732849527552720922) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 31338296188937) (lf 85772107743256) (lf 31338296188937) (lf 31338296188937)) (node (lf 104465954029718) (lf 8412724198492798189612) (lf 104465954029718) (lf 104465954029718)) (node (lf 1826911) (lf 8707908114877520871436) (lf 1826911) (lf 1826911)) (node (lf 8523833403) (lf 127555966140476) (lf 8523833403) (lf 8523833403))) (node (node (lf 846764701413228684) (lf 123157382692916) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557138589) (lf 9298276031209849946212) (lf 106115557138589) (lf 106115557138589)) (node (lf 9003074085041039229124) (lf 9445669792535699652622) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70926620958785) (lf 8781532987974186729532) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1155205) (lf 3309873) (lf 140753327095916) (lf 1155205)) (node (lf 15369412741) (lf 6862963500321660567580) (lf 15369412741) (lf 15369412741)) (node (lf 1026937276696404100) (lf 108860778528776) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 62129856929839) (lf 87971265249306) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161191059) (lf 3539303) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715618958) (lf 9372062967922403770396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107603027) (lf 103363488743436) (lf 6107603027) (lf 6107603027)) (node (lf 1007715) (lf 7674638256163890004000) (lf 1007715) (lf 1007715))) (node (node (lf 1269787) (lf 123155772080156) (lf 1269787) (lf 1269787)) (node (lf 1116998273120764056) (lf 1008916279774150708) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1144037465621446814) (lf 6936669404126758780942) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 139105067180221) (lf 140750776959046) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88521357615255) (lf 131954281152576) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592303) (lf 8559919828922833928200) (lf 4362592303) (lf 4362592303)) (node (lf 1071984270166999238) (lf 6936669407425293664276) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 141304224686273) (lf 7674737355146901635140) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 13355786375) (lf 13355786375)) (node (lf 15503515783) (lf 9297942725255005323292) (lf 15503515783) (lf 15503515783)) (node (lf 128107132035271) (lf 8781713103371979554824) (lf 128107132035271) (lf 128107132035271)) (node (lf 1144046262788341934) (lf 7231916395095520575514) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117108257235091) (lf 3482023) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124835161333678120) (lf 125357748158504) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 134154714382484) (lf 7305757406889440149516) (lf 134154714382484) (lf 134154714382484)) (node (lf 8389566517) (lf 8781541979780278698016) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143888236565) (lf 12885426216) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738222026797) (lf 9150666030031676768320) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345490593) (lf 1163278) (lf 141302345490593) (lf 141302345490593)) (node (lf 14093889002892771967038) (lf 130857453863016) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 7010483411371519295630) (lf 131955757547606) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325167) (lf 6493920521460625080328) (lf 17114325167) (lf 17114325167)) (node (lf 13282196226605860044840) (lf 114359142055956) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3514795) (lf 8707863109667572662340) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900803497552822404) (lf 3178833) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926672416781) (lf 1008916278163537948) (lf 59926672416781) (lf 59926672416781)) (node (lf 876635) (lf 81373255860236) (lf 876635) (lf 876635)) (node (lf 70926084186161) (lf 107762474844186) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 2080579607) (lf 3219847) (lf 2080579607) (lf 2080579607)) (node (lf 12685090997) (lf 1144052852273938472) (lf 12685090997) (lf 12685090997)) (node (lf 8255168603) (lf 9445624755439914237964) (lf 8255168603) (lf 8255168603)) (node (lf 1693423836756607032) (lf 9445777888822361391136) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1946329101) (lf 123156845821996) (lf 1946329101) (lf 1946329101)) (node (lf 68723570810925) (lf 1135039060915486832) (lf 68723570810925) (lf 68723570810925)) (node (lf 64328745951333) (lf 8707709957593427836942) (lf 64328745951333) (lf 64328745951333)) (node (lf 70927023841377) (lf 8191291214212866113584) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 53330676293657) (lf 139654083887216) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744817) (lf 8707556831907562078216) (lf 141300197744817) (lf 141300197744817)) (node (lf 8255283307) (lf 103364025614356) (lf 8255283307) (lf 8255283307)) (node (lf 3260687) (lf 130855172161606) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 89070240841860) (lf 3375401) (lf 9445777915210640457808) (lf 89070240841860)) (node (lf 1008911880453079192) (lf 864776894657396764) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 680003) (lf 8560081958509419560968) (lf 680003) (lf 680003)) (node (lf 16175177957) (lf 130851816718356) (lf 16175177957) (lf 16175177957))) (node (node (lf 96217938911367) (lf 3440993) (lf 96217938911367) (lf 96217938911367)) (node (lf 11142328850567594819598) (lf 9371954881531346681884) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192783) (lf 8707556834106585333772) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419347121) (lf 8781713113267584204826) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 84122774184073) (lf 13423018008) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639541) (lf 9298167914032467279916) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701855) (lf 9445804899425009385484) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816699) (lf 114362363281476) (lf 17114816699) (lf 17114816699))) (node (node (lf 18144022454295) (lf 13423296570) (lf 18144022454295) (lf 18144022454295)) (node (lf 103915996946589) (lf 9372081028500401651824) (lf 103915996946589) (lf 103915996946589)) (node (lf 57731273252903) (lf 130851414065166) (lf 57731273252903) (lf 57731273252903)) (node (lf 116061638501487749844697152) (lf 8560181066288524214332) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 1105927) (lf 3473717) (lf 8781713150650979549278) (lf 1105927)) (node (lf 125356406489220) (lf 8264916049926136627228) (lf 125356406489220) (lf 125356406489220)) (node (lf 12027736546106338197510) (lf 8707800026287440527368) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438324271) (lf 8707583863400931000346) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 945840594210685075) (lf 3195245) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 35737416622125) (lf 9371720695450234617886) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 127552744914956) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 103364830920736) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957989897477251082) (lf 136349911810076) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414197357364871227) (lf 9298023806540972556346) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 8657838175) (lf 8707556835206096961550) (lf 8657838175) (lf 8657838175)) (node (lf 139104664527037) (lf 129756331606096) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88521357582479) (lf 14228717652) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341883) (lf 5460875831733246869512) (lf 8523341883) (lf 8523341883)) (node (lf 1071983720075411622) (lf 8781343814799604269076) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 141303956119745) (lf 9445624786226239815748) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 13355901063) (lf 13355901063)) (node (lf 31339370061833) (lf 7084387479601361141788) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107132035209) (lf 5682236762817187397644) (lf 128107132035209) (lf 128107132035209)) (node (lf 70926084202605) (lf 8560081968405024210970) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 99516339658901) (lf 3473779) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607919) (lf 1026943867054456872) (lf 132504104607919) (lf 132504104607919)) (node (lf 1540278906820018198) (lf 8781496932788888633356) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16712114405) (lf 8560226086891635212320) (lf 16712114405) (lf 16712114405))) (node (node (lf 15944730714125) (lf 15301640232) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064504349) (lf 9372062987713613070400) (lf 33539064504349) (lf 33539064504349)) (node (lf 140752589668512) (lf 130851414065166) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358756543) (lf 103365904662576) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8191210140627843072142) (lf 131956428636256) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738356260913) (lf 8191020976244990836744) (lf 35738356260913) (lf 35738356260913)) (node (lf 136904835915977) (lf 129752305074196) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211529) (lf 8781695121958818873412) (lf 3211529) (lf 3211529)))) (node (node (node (lf 109961364447364) (lf 3293521) (lf 109961364447364) (lf 109961364447364)) (node (lf 11879686285) (lf 1117002669220626460) (lf 11879686285) (lf 11879686285)) (node (lf 1712269) (lf 7305577262904345001996) (lf 1712269) (lf 1712269)) (node (lf 62129454063665) (lf 8781532969282489057306) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671562903) (lf 3539325) (lf 10671562903) (lf 10671562903)) (node (lf 12685058197) (lf 7084387488397454164012) (lf 12685058197) (lf 12685058197)) (node (lf 6510305309) (lf 8707800028486463782924) (lf 6510305309) (lf 6510305309)) (node (lf 136905641238713) (lf 107763951239216) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88521223397517) (lf 136350985551916) (lf 88521223397517) (lf 88521223397517)) (node (lf 95509714816837451367415836) (lf 8855446079352376918102) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13134604257418583777378) (lf 107761669537806) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70927023808577) (lf 129754184122416) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 10625756967207516225560) (lf 7822122132363240767512) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197728441) (lf 6936696422425988169736) (lf 141300197728441) (lf 141300197728441)) (node (lf 1941613) (lf 7305793440084505690132) (lf 1941613) (lf 1941613)) (node (lf 3326229) (lf 9445732873716808532038) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p37092 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc420751918a7e14428c7c47308de22f446288f5113620243f6813d000a023a8c6c127062d4406239846f2201462e0918076a3130a344be5187838a028c02c805b0032029c2aa853507ae46140cc81530e3e0d2a8c2c125062d460e02880a4a303073c8b4517f90aa1fba40cc8cf103145ce8b988469007200c416517d91ee224214fc84711da20b414f4847908e0c228bdc013003645b28bcc55722b945de02c84eaa2eb22cc8b9c8ed120945c60b98510a2df00848b2516d87020bbc1468238a2d701440515169816a05328b3c021011545962388d7aa2c71a44329513d81121f943f388f511ee20243ef813d001601aa37fc6ff0d91127e8b1849f091e12742a4854b1b423bb48a8913ca2c7127c24485491ff1454e010806a893f127c8a98489091a123c2a58ff70a761d6c29a8d89038a3b528b0c159227202bc87c480d919e20328a9c54b093e1234247853b22a5457e2a58ecaa2bb1d6c29a47358e6a1cec364515b80ae11542275159806201d28abc68d22ab16b43285153a2a61d6c29a8d57038a3aaa8a9ceeb1b3e454602e9143838a028a6bdd1490115127e6bd849f2285453e13e82e2a29b1cbc13c817b0c2e415c046514b87f2102c18b5149a0ae185a24fc48b093e451e2a58ee4893f122c2418d052292451c8a5805d228a409c24f80a501460a3c15482ab1ef640a489b82772112310c0198455025201da8a5c48b091e36628a4c48909163fc28a3c48b091a40aa844c02104c642228a2c5ad08a6113a3e3c7cd0c9a1f1a6bdd1471af6120424f91450d1227128a3c4811da315247e94d7b8902122c6bd8fca9d8f226c41b4d7b89021224247853b1da24514344875b0a6a19442228d7b038a152c7635145891a3f428a1c48b1f953b46240848d091e14ec29985310eb636142a581c51da145060e28532a27f220444a84a308de143a879c02921e544f6808853d205944ee093807aa2730204013816b011144de0df81c3062d44d6125904aa267152c254513191362312897c03d086d44b608384e8a18b0f4c862438987120c141a48039045644ae05a801ea2531c3c3ba863d0ea5449e06f9125865a0c12891c0690fe31fc447a87dca2430c3c18581e0a23f218443c511d8052446e04591198946445e3f78855110144561e88348a2270f34208511181161fa403587e191ca1f8286fc6bd0e0d240686f8900a21f23dc45f510d866a41d2885c3cd0f5a105a884c30f0616075a883c9031201441627c81ad0279440e1898416a20302bc09e50ffa1e2022a87ec7f310c323dc43050fba13e10a287cc13d21ef416c3f250f3a1e6022287ac4bb09d543ce21390f18fde215443447f590de23943fa50ef912e23d443b485b90b6217447f484d92062132876c3d5055d36e60b38db8a1d70e348554be982ce2fa2179c1dd05e520f618f883ca1d30f5c32946f98d9e415437c8883a1be220a835c267061241ac40f50e78b1e08fa26bc1b50612135c409484182f637ea3ecc7d91081439638d8766a1c70e6419590e18dd20c12421c3090df2210c86fc90311cd23c619390de904b235c412485990b223ae47688ea8faf1f5c47850df84da437637c90db904a235c47750d986560c1286bc1591b6d20f637c82f103bb20f447441d983b20c4c0ee50d582c6322a869c6e50c3a165c3618740a1a3059c6db50cf8dd21d0a866c6e90e361d0a401c8ed1005432e44488b591ae22d246cc6e3065e1c123edc7db11b21aea864d0b31001431e2b485ba907b23f441e50c58e3e1daa861c7db10860c22860c859104723b441148af920622ba85fc119061241ac40050bd84aa192c2de4db38dba1c1246ac8d711a920160b88db28faf1f5c40250bb8e3e1b2277ec2791df942e6389833ea0a31c7c82850b7915e240c40050b5915e240c40f50b39206220a15ac71b0ed10ace1598311056942c607e8130a15f040c09850ad844e09623fec8cf0ff91d260dd81b7062d1d163a486bd0e8942ae38e834ea153040c569c4bb09d1215e1db83f1061241ac42b441984a215b42dc41358d7a1b14269412d826a0c3c096441588320c2c20a4ad195a62b3c3be8ad0a14f2d545c48795171942965ab8b9b0ef22e72851c6eb0b2d42861e6876a91730cc41048132881310241fb83168fab1f5445c509f9182218e4728862a13b0c44208509b86661c2a84cc309105a135e476884689a3134436084d6a12f1af436284ce905f235c4175095820604ca849c3350e15424619a8708a11f15a42dc46df8dbe1c0a846c10b0a5e0f64845c4e90d8a1daa844c08b210f0b4c842c7e711ee20d2841c41b0af2009421447d381161fa43e98863085142062bc86149c430454710507f8fd641f64678892a0f7012c83cc29720e5022e040808aa0ef011403550758dba1c1a839c083013141c61988416910b137435d888511fa236a435c8f510d541be00d801700f141b6331861490770c2441d906b9206210a834c3c90571419e147865b05cd41962d6844ea0c7012c04c505387b21c6c82950618fca417e47a87f0a0bb048418b505b91ea202282cc80b11ee1fca82bc8c511361fb2450c8a31141415625a84dca0a714b43d1876a81bb034c06e801ea0a30f4c1a84b998662083c0974af38c76093414e4af195e62e642e88af095e7170c2e38af2a09f170c5ba504d820613a2825c5650b49) (ReplayFast.packedGroup 6 0x3ebc351846c919f124c7d443df9e5e269c1ef88c5892212546cc43df816211fc4628155134e0f7c797849502f605a40bc8c5f00de3172449c893119e2192462c0b108fe23128bdc4c91a5523164d38f2f092a367479780b1134e1254635827508e611c43978617118a226c3f6808f005211ec6bf513da3b2053264dc17b02d2326a80ac1b922d12bde2aa81c522d6029c0518219043a0f2402d8059066215542999185215d269e0588f2f15ee269c23f9014a10b0aec8c450498042098c045908505b12c16010913c95ef02c423f8b0495eb2bd4572877d15ed347671584c91fb92c1605883df05763474146917520922c144be51758aaa071441b504984ea25f268ec3df038a029c147916b1e5e124c8ba917b1a3a412462b827307ce0084045908505a945ee1ef81c522d63cbc24982750e5e342c8b78c48a2eb02c41ef81c50146016402d8555229608748c3821ea04303c40cc43df816211fc79783df2042269a8b6c051204700bc03a50219e5e0f7c80ac4911a0a11cc238914c99670f2c81081de99630cc4645d0fb02550d361e8834c934f124481443df81623cbc249849507be269c23f8155187e322c0e7814d029e006405e80b9015213ac15685390ec20d2a645c17302f6318261fc17302f605a464549a788fe05cc0bd8cb087bf02c423f83de917f26f44da877d137120de053864d0a690f7e1ef80b11e5e12544d388bf18de352c13991cd07ca1fb43f7889b10aa20dc44a82d5051e30fc8cf8dae987f11bc3958bb18a9a144245fc9a707be02c445f83e5160a02c415d8bb1039e065c8cd91ae97630aec5d38415187e0aec5d848bf857632bc13988bf039e065c8cd84150e8a3be41f3872b14e522fe657827305762e9c20a87451df20f9c39588be960b09cc66049a7857609d44d383e5196602c41ef89a7202a0f9413a82bb0aa61a4c5825021861e103a582c75b160a14c41e5840f021613ac19986c10d8a1d1c3e1501587ca09d415d90150aa632ce20a87451965405629a875b082a1d1439789ba99671cbc45f4c3f895e2c125d8d15d082a14d48d580a6934f09d41ef80b11e5e125415d84711762269c0ce81cf032e466c20a87450e5e29cc30b83e71c82463c6594bb188e611c48a68c60934f45ac4d38ba78aa645724d3c47308e2269c8a68ba6934f09d415d84150e8a1cbc8b78cb307ce22fe1468b0887bf02c423f83de906b0f9416a43df9e5e124c81a8f2f09261cbc13a8d0b08e2185c462889b0fda4732058cf2f09123e847978495091236440588f2f092212245d88f2f092212248b58f3b181a3cbc24484931e820f7c7978489239e029c147847105aa20d447b88bf1e7e2146397861687bf214405880a30032465405382ad1e5e12248e7805900b6124c24883e7202a0f7c1f38349051e11c44d38c3f0c2d40568d89022987f0f9c1ee88bf11ee20d416982631e863cf418b85570eb61a3438087ca934f0d6c1b6896f13522644326864b046626bc4d38955134a1d5c2e3824b22ea412a459c8ed116521460588f2f092212244288bb1838a3cea428cf2f091221440aa817b02d205e48e9483990aa20e2461c21d04320cc42084851a2d63cbc244847308e22ec47978489239e12444288cfb202a1cbc8b748519e5e02c461f84892042473c15d847310a233fc04687ed113620dc42982d5051e02a4009801b00b601648b6872b2046452c8e848519e5e30fc24491cf057611c43978617117e230c47b88cf106a214416a828f22f602a261fd16b1e5e1224239847123ae2ec65d8914d187d475e7978489092211cc23891d71e5e02c48108489239e0f9c1ee91d11e7e02c4797848922de46c468151d1891211cc391872f19fe408c01085570eb602343e487e70d1a23dc80d87df11b5473e13a8f3ea04311c4244849320423404239914c9db712ec3644bf3824e01d2404c701062d02c679780b11011236e1319076901312247d043bb91b61aea058cf2f0922122479d8f2f239e3cbc76d80b123a10a7e01a8183016a03ca058c17323be073c0ce827508e21cbc30b88bd117e230c47a88f7119e202440b883510a20f941c0837d0926125424482d505b207e41479183053e02c45f9429f863a0eec1248113053d477e0b9827509261224238846f1e821cbc30b88c3119e224c288854d1e8614ec8ae51dd803608f28edc01b0471476600c80a29db73b6c79751d799f6453480a51d58f82290a40ac8a310293b6e2448edaa3a7325c8b48c80a3a3122424a8d54a39f122479f40b18492124c24a847308de0df41c0831d077604f4058829ea39b11cc04651cb805215e43e9446d88da109c28289dea39326dc25889b0a38f143c8e2d17d10f1470e45f88f710f101be0de916880db01bc000806ca383044410f51bf839e065a87dc313081d4206840857921f522e607f88b8a37b1fac40c8200a37711cc23880292102415c04747fb91ca1fea44fc8eb113d46e640488f510bd221e4768886a2ef14cc05184bb22ed46de19a8316a36b01440168078a367220440dc855103546c60e29178a35f10541468a38a35b3ff47f684971fd53ff6246848b1ff946ae3268b05851a2c128d4c26300d5469e08880eca34b1d9429a51a3806204a403f51a18d7e1b0c3a3519f8d2646763ad8654a3371a4c1468a42a3330f448cbc71d069546560bf814ca327)) (q (ReplayFast.packedGroup 6 0x15e4940d26f011149fe08a8068a4fb43c4215527b8ffa1faa930c6e324c149e624c81ad013549de07586ef01d90d3638e834ca4eb07148b552739f6644dc8b552718926167421d526fa1e210a2936c7e70115235e057815f11ad49ae11c823d0b260c12934c43f051e166432952678ae210a2932c5b90d8e13a28e8c68723a1498e11485ab0add49861978706a4bf02dc260525d803a08f2923d2470485466e8cd830481eb10fc3fa906281df03d400a80eea4b7459c4679152a4b309c40455257a37e0aa47d9913724ab101c17552538aca092c2d286d924a322c4453857ea49f0a04926c039047a0074076524b879e465a90cc15f243149264678088a48f233c8b3524582ee132447d5243900e22b2920c8990a4948fe8309062a44300cc910523d8e721b2291dc4c9084d473614091cca4731f94047476f8f9a1f2c38d876ea46f15fc4558844a46b22d41845233a26e028c0538059054a0c5a918c0a300b20c5a905c49b24154736018868b05ce462417682a320ba4732917c4ef0a1d4176094905ca45b139c087522ba2fe0222914c86b10bd489e3738742a44b21ac3ee5223806e09fc048522188aa015c03b521f8eb614c290ec0af02c604f290dc317020a042400f480da0be025a3fbc80d0fee025a90cc0af0279485e32d82eaa42b1324015860b0c12144c449842a889716b4225521390be13d440e52118e4e19dc30b51c187ba4702907d1af085148368ba8074a417010483c45a9845216a2904c40d042d481e3b28316a40b0eec458520382fa45a2900c6c509d547fe02e828f015147f6113801ea3f7132c36451f9881a1a54175490b909e242a8fbc177004e023a8fac61723e711dc288513d82fa44f28f8c1af109510ae264842aa3df1d6c3e451bb807246ea8f6c03300ae115403c51e9a0b613d48f4813ca3d7416c27a814123d3003c40e51e789ea02bc0a051e58b3a10fa438c64311a221c28f1c84f067d467e1fa919ea3c3008404451df8bc60bb2811c1232045475e15480a4a3a7070418b51d18b5a194a476c4f911d9473e0208096a39b467c03a51cb84ee459a8c2c11d230916a62c385a90add46fe15480a6a2c30104839514580ba02a289ec0b501d944ee045800120e5441629a90f98e3e0f4c1a550f3852e418a835c1ad11ae413e0058096a02b007407546458be60a5c3224ffd80ba45126fcc05d0145243602087e520be41ca481c02120d523f6028807891f7020487948f7810a458247ac10323091f4e01487d291db009c87c48e5891244f2471c4890949238613a87ee91bf106c8e5483d8da220f246ec02f2275235e0429104884f106c213442b883610aa212c41b084910a620d8428888710742214141810a050209fc085027d10ee20e843a88831074220443f883a10fa464c5c5209d04f6042813c8137020c04d40958106025204ec0830139025e0418096887b107421e408981020222046c0810119023e040808e915305f480a48a39bf221762448ffc909f2174427482790ba209a403c85d100d21264768848908f23b4423485591da22a2407c855101d1ffe42a87fe8ff321543fc447991ee11e2008c8f70021222e451888a9157235c45543bb91fa0eea45dc8fd11f5229e47e88a6844b240c112489b91362432429c89b10a521be472886e903b23d440e47cf91ea1f3a44bc8f5119121d647a88968d77238c35d487391c21aea424c8dd0d75211646f86ba8bfb22ec2fe447990ea11e240ec87308f10c2642483088fa321141844225903a0892008c7d100211f3e3e78010a0c712540419062a2530f0c894512d897e44b287cc08102be02bc87c808e84b316d412c51bb862e049417d80eaa35f21843ef51ad85420c5a468c89b11a146ae3a68644a2bb048c8ae519f880e45d28cdc039047902660258083083a1f7c3f9886d00d201ac04b8099087a03e41e0824920d5463e04187df0fe601a404b8111033a08628bac05322e946261fa82a705d5461e2cc85eaa27b020489e517580aa0c5a8aed15d01d945be2f98644a0d7454c034832520d5457600c8074a16b42d41334615a13e185203fc02900fd44f6010807e8fc721543f1407f894a21e43f3808880fb01f4009807ea10b11bc7dac72f0a21090e02291528477090c00b823a9f67016c15580a49cd7072418b4df9a35a12442499016816302c46fc8fe895ef065c4944891912223dc40b81fc90970c2442e884a816302c42448af6901723dc4054df989123ce266dc5f10bde15a42df4af78cf23fd2236c4630bd50f7e018824281630f7c79784951ae60f7c0588f2f092211b40aa8af708fe336c7d9816702ee39ac80a8df89f6712440b88ec095ef11b40aa83df01622bdc23f81551f5e3ec60e7913c9f5f3ebc652815d19213ebe0b881671c711fbe13b8cb688db0f7c797846d0fdd337e131806c919f1f7c3f3c8f70fcd1fbe2488fa288db02c423f83df01623cbc15d88cf0aaa07148b5846d22ea0a3465b897d08e709dc78c446d892611cc7d98cdf185609dc046916f0fde2154434846c919f0f7c65b83df1f4e09dc05882bb119e12bc8c448cf816211ec13b8f2f07be233c15d8fb10e8a3ed441b868f039e065c4a089a723763eba7dac27721093ec68cd91bf22b9236e01088da9f5f1c9c7d84f9987da3eaa4d3c7271f3111b624987271f6a11ec7cb91bb0052) (q (ReplayFast.packedGroup 6 0x49663f39258a233446404454098d0212a2421c5d304b6210aa03c041091e473c3f893d6a80b017422654038662104aa00c10309d54ffe189830b02654ff60099294a7f712349fcc66d09494fde0ee82f4a5170544945814ca7eb00e407893f3803a08fa975c02f25d601d29f8c495272d4fbe48b892d018e24d29f6c48f09454fae0d691cea7d31b3c37b53e78dce1d02072c3d90ed9035e07280d7003d4f964cc89b706aa26a25b9c36f06ea0d8c5974af995f22b7451a835514712b7657c835906be2bea56ccb7315ba172456c53e39eaa4f8613c8f16a7bf16b432982af00ba2bfe274845095f328dc57c836b15fd4f761398efd1e152c069ee8b0915fa0d5458053dda7ba2bfc1b08afaa7bb0d6c1b68af8a41f009490793d6a7b7101410e53d9820203f400f53d7804a01a29eac02901154f4e2479072a247123c020912320e54f464af85d513d141ae82d905f093241aa9e7c7e710f212929e6c57908514a060149280a797012c9ac53c9820e007a1dbc041012909b61db82c3049209b242bc2c30492215a9e3c48f01350276025849501394f1624784a4a787447c25252d1894a00ac9bd48ff8da24b423ecc7d911fd2aae2e68aaa96e717542e58b72a1ff00a487f8426a783010403553bf80be113a9dec04126b14eee01c80ea9687417c8314ac1968629f409d8ac0a5eb00e497a80eca773237c80553b7a2ea01ea56bcad7276e2db42e98b74a76f17442ea8b6e95af2b6c56e85cf15ad4ed633f88e2a76717cc246881ca76319e425353af84ee198c30b53ad833a14ca9d5c16709ea04f29d4c17726fe4e9e83f850ea74b4c7443c8861247542162a59084a74713bc2458478a743012c21f539f87aa0ac29cec3d70a694e6e0149332a73341f428a5149a292023a9cbc04b08794e560de8532a72700cc22a88fca3cf417403a40cfa3ce033c1b08512a7231cbc289521d89ea48729c7c8930a254e364078894a717109c9c4c8930a1d4e1e0dc80a2a70b445c2535383804201048b0809722a601a41e080f7057a09244815381824e0be4075537f804e05dc044537d808a10f29bdd11f084d4de60b3937780520222136c32104d94dd612585c704d5437e3b687670616437a9b9c6cd0de54dc612a85b8a6df007c127831684db09b4860d0c107e14db619a8132a6d7187c2f1842f0b2d4da61e18752a6cf004c00d8240a6cb0ab40e180a6a6c7116c02b90648fa7106c3e9536180ba02923ebc6cf02321f5c37b535f8ef20ee41f7535d8746449a9adc67911c54d6624784a5264641ca9abc71b0ed546462779190a5371fa43f38863253610a29aac48d0cca12929a9c75b0cad4d46022934fa3ca19949a6d31511c54d2e2a48669094113f627e8612a6931a0c46993479166221c9a2c5a50d72137294dc0450fbe21b4034806b087e0c9494d52e1808a13bc9705343904a20fa966d2cd22d14d062b281171043099c410857ea67f071410f52578d22495a921d2430afd4cf614790629043229c410527f804649fa8fdc4cd23f54cee0c19168a6734cd499bd11726394cd6010933382e20222998d31b0945203640687dc80df05f4037524f8b1a493a008c22300214cbe871823aa65b0a04176532b838a0872994c40d05d94c9e2a581a1264b123c98f84a2a6471fe44405321903a21da98fc87720be473a98ec54b09454c6e3f18880a6331d6c29b52ffa5fe10fa988c4892622239298bc04524930084924530f8b2a4a72986d19702a549b62448021261a49b4987531590de21ea989d11701114c3e02287df10da4c3a988c04501121f943f4886b0fc24c3e21f85cb04854c36010930b91c64c2688b808aa60f13d423c5305838a46fa981c1c50a694c068df82a9226e101c17152ff8b8e41da419d05f10654bf62d88316a5f70cb409752f9a0be4b9297bc861084d43f687e8428a5eb02cc18b52f3803e036412052f18fc601aa977d1ad25db074c05152eb803203c2974c86108514b9e0058066a5cb012c24a8096a5c715744a551a7804a109c8d38068a5c313cc2788025087a01a407c92e0a34f130c8d352e1884e10a421e843f098e159444252dfa2d60f548c152dd83aa45aa96dc52509b2113296cc297013546660a89199029941e624d9078a5af132491d92d5912648ba969c7270a9a1452968c31f0de94b3e43288690ffa1f8c450c0cb001601a21e9c71f07a61da2439c8a110e54b361e88150a47700ac91d52cb839e45aa964c19d03f5134e25d84d2a483202c92052c78986218c21352c380a24b0c8d652c5833a45a20e6c1c9039a0c5c961c12722d94b0608584eca0db17cc83652bf89f24af624b881ca563014495892b6a35b028c8d680a4a57749bc04752b985560ab418b52b780a2456295ac0a92567074c0ea8316a563028c0528127023e46b61ea91aca55f00c447e52ad897e13aa917c541245d4aae05a8150a5531f7c3f391e0a54f02dc952c4e309814a8e08881faa54308bc00f484f909e1aea94fc227062d49260b5924924fd479624991e49cd70734735529d850208ea94dc24b216a44d294cd0f90a711fde27a81a10fee04f294bc12722e94a5600d823ea527045c425888ca52313942604077806201da947c061062d4a3624c81ab012d4a2e1e8834aa513012c24a81a102b2418604b906101114a1e1968132a50b010403452838052) (ReplayFast.packedGroup 6 0x43de247913a96e7059c87b43ef8f160fba56ecb7315b94c46244931c8faf0084988432986521f5a90ac477242919163318644a29b02048a6555588be01e20eec31f03b9524633f9490a943155ca5053dd86a64f7277ec2771df94e060179380a45b1a6c996405f80be48b2922c41b248910ae015842aaaa7117c83748838796220aa73c5c329cd517e017945ea8c300c4a3053a1892a4e82a60c3bf2981169e2e385a6a6db040c9b65179837a45e289ac5c72269185630a84288f631ec4886535d8dd24d72aa8c9fb137a1e2c4fe554faa8e1292aa6c40105d9552e33f93c4a337466c11d554980ae1164a915547a23e10a2aa2d2610bd10ade1e482b6aa871b0438355418852447c9aa452589de1492877c63d0a4d18fe277853d0c6e18fca2890ef0a4d54ee01c953aa8fb040c272947caa7f00bc091913ca1d343a4328553d806208f2a34c03928d149f6014927d26fd4f0e33893c2aa770bfc26a9185277554e62c8912eaa6f106c47d5535808a4f5aa99c489286d54c688f84a0a5af05b496b552f83020d040dd814aaa5b0154a95d05d00f954a60de81810299549e2a0952589de4ea2a4fc59d0c85462e017918aa0f7012c24a949f20f5548e0188078aa4343c48fb551fa916445ca4d551d8066117403c551b836e0c5aa8cc02f22b944062ce89ee82af055c880551789a224d2a8ac90b0a4d463e020918eaa270f04124951181ee240aa87c0d5003d5436245853d094553c624594f0aa1701049465509a4c217c2a83c4ef0a21541613b88dea5e3098c9789082aa0700fc8d35501830602d48d348a188de128a3ffc54b004a132408a816d227e1f8c3ff88a0a9ff060c8c054fd8dc21c0aa7dc48d0cc21292a7cc28f05cd236e01088db119e50d2a7bc41d09de124440e540b8a1e122c83e940aa5b7126496d531f891e4c7c98e54f590be21a4431905f0fc621ec839806b058a1292a79d23b023153c62a284a2a9df053c0a980b5033553b6247931ca5e34bc443452bd89de4af2840c41b2101536e33888e2a84301448eb48838412500a270c0f92842220c270535f885a1342485c3bf0e2e0cfc485875283bb536c0ee88fe9d8302d40a544d580c247f221ac43509a9216e387885b26bd38e671c81ad1d813ebe36987130c1a1cc261fcc3f1f5d53ae28e9422a9d31bbc0739124a9cf093431d904aa9cb0dc43088730a9c71b342e994e1864e1bd237dc3270baa1beaa5cc3bf2971078608581e0a9bf1e547c154dd879e0aba1f7c3230d960d6c38983ef10b7216c39854db8da20bc2a6cc7b3066641d2a6bc0df025d535606f8190a9a71b44a1054d187ae1db2a67c70f0ea953361d583cf06a1532e1e78654a993177c32854c78d4a0bb2a62c6990e0d49e69919278a8bb0f5c9ab50f789ea517487b808ca9874a047e954c18e2e1d52954c02100824aa403554bf9e0a52f61398f12a97715c494054b98e2e147c3aa54b788ae4192a58c6e32961211e0238049108d52d633f84a4a1830c848608266a9670cbc18254b1865e1c22934c49524d120b6423882d053952be0b881671c7552b61b18f12a957057c72648239046099aa54c7a50a69529e13b8f48a2270ccc3d4911299170cc41078c8aa94b06e48ec9194a9471b8484854a18ebe071c29a549f8fea479244ec7f9113952761cd8414a93705c4046549980625232a4bc02d28d50b4e169832105a95256139817b0119524e89c8e04a923123c020826328d9523e2d890aca91b0bdc11c53eb89324faa419c83305a5522e2a584a6a8df0114a3788e2a913015c03c548789b21142a42c04b23c9520e0888200a38b4714288548185524d82990d321094151fe02381a7012d20364068068a8fb49dc26780eca8f73ecc98051dd80264772a3cc01b0832113aa3bc493286d21c62498871286d51d602b844e8b6f15a42db5473822214ec10f5471891e0104252946fa63601aaa36c4a52636454a912c8e32636090a83bc04520ee48948f2418d831a0a0c04841b7817206dc0a6546b831a0242a34c2ff0471519e02e9064a8cb06148c05463831610141d85461844e08e2a2fc0b3023e03c2a2ec1670279516e83f808ca8b3164c2c486c8a8af15c411d5455a70a4dfaa29c2071bf1514629e944f8916129a24fc4a5093e12a2a26c033086d512e39785f322914d2e246923b223e4d2aa24c32d01ce04c22d3c24b0aca169a8b1c2a922c54bfe012887910ee21ec430886b0fc24bfc2145447891a198425354458cfe12a29cbc495272d510e24684a4a88317cc2fd9236a87f24143aa53c3a7864f32934c04b20be21ac9349072a87b13d40ae813ca87705cc2a084ef1f6950e60128426a75b00a421352058aca15e42fb920520954b6e277887520be150494681ab007e4b6a9cbc86b20be012c9cb809709b24eb2a1bc045087d50d613b808aa86709dc8b254318146087c02c805b229550be2c6862ea45714449158894a85b138ca15c0bd098150a639e862ea84f0fec17653a7a74e0232a12c67f2111508e07d9054a8430c7c37b541f8042504a947c05f251d50760138089222e238aa0dd06b0fc9506607f8532a82f1a9c2f854158082123c3f287e920be1f84839809700d64f5c07b83c104920c9485f54138082123c998d33100d1504600e801701e1503e86e8266a6874d0c17a540d86960542a05c87d0945)))) (q (q (ReplayFast.packedGroup 6 0x19847c05633804a4f0ab18c879226558be012887910c210a443d87e110ee21ac02294372a6a01ac85ad1350496045c85a560dac1a3c12b16d41104714e6691d84c902da4e6443253418b464d02b15c44d08a216b423556298b6a1142929c0450912009443c887710f6564c430886b0fc250e4214943724a601aab13c48b27855836b068eaaac4b41548659134a12b44b407980ed065a4252952d2a50d91469e0c180b5008a469ab06cf490cf2303c8998679004a21e48be910f10c250e421484c30ae25894b06854b2c323c4ab12c7ff1bb1588e3468562ac43130c9fa561f84b64942b04c0372c11176e04285daac3b09d4397961b8be6185ab0cc2750e5e47d60b991f4ac2f30448c08beaac2b1d843905613ac2608fab06c037050e5832b09c01d01e558462b88424ac1f193c228560d831e0bfcafbc0f3003a0902afac183255549462b292510b4957b617d93f4a6eb0eec4589134a5bb04bc03a40b181623ce2708c5f31e81277691d8e10906b049caf640d3844e08fa058c0d3197a02c47a445db89ea4eca0ffc19d237102c60588eaa83a70f2c1cd840e816302c478241cd86da0772058c4230cf2583405881d303fe04448b59183236a0a3c0e641ffa89e12942448ff0839b06742e08679005a019443c887f11022184763881b106a07fc04885db2bea15740e6827113b625742ee85e705a615f44ee89e126ea436c37a483582aa0674afa81fa83a700b40288074839b1574afb40b1884619e4b06802d00a24bb48da8075039a02c41a985c1050e02440c7812f17320cb419a823b0bc627cc4cc89b707da07720e6c0650cf246d4028802d25ba4bb403a84a510f221848b5819d0222220440d81ff0bb6460c147887f1d8e20d40e681d28bb717042b885db0bca178c212896313de27cc12583270d9e1bd486d826a83ff0fb42a781fe83a700b4028960f03a608fc11382b083a7049c01680d526dd073633c9183051e129443f8ec7106a21e44308051005a4b74976807522d63ecc0e68571085200ac0e98dd8839b3ecc0e6960f825e0cb411d82871e25583623091b4ac1712242458f72ac130a1cafe560780564f0ab02c02b099255e2b01d23b1c3958063369034a00b12342449004abff12247fa51018cca4402afec18f012157ee017811f016603b2afcc18502a107360e981cd2bf12b2616482bf159157ce07f8316abdb0bec9dd483584ea20d2af4c11f0166043a821c5f30c29034e0698cbc9f1b19c43308f8c81a73c140698f4883eb19b433f904282af157477495f70cfe40ba069d183236a116c8b592df0062014433c95f302ae57a40e986af061a089c12a84d5241a576c22880d3081e3aacaf6893d03ea26da0abd2cb22d606748da845b02ae370c8dc8e3682af19e4afd885f10c6416c43d84a51bb2055c72655fb9e8e4f340158dd8abe745ac01895f32bf602d426a81ccabf74b7c8b595f9aabe076aafbc9df2beb15148a355f39d5619e4af8886310f6513c7a255f1a4763762af7c4c308494bf622d88dd25fa113aaf4d5e91bf23ecc0e955ed8a56277a5f9c3cf0561074e018805103a62fcaaeac0312ba947fe16a819d23fd57ae00e823897e72fcc18b55e983aa579e156914490a309d442851d9839e47640a955e5a25a007aaf0c4f52bc1578e1479360abc30574287454787da151c0fe55df810a13d4a4595dda76621daaedc28728d15766a4591e910ed02e605c8152abaf16bc85655d585f608e2ae9c0b5030603b2ae8c0b5030a4eeaac7c0852b1d573e17f812eab9b163c364539f9bf24e7c9b055cb80a2017423355c9854a029c1e582e8900b05dc0b38804a54308dc95055c78476571687182eca4bb005492e55c385f608ea95fcead1d664afc71b50d782de05ac86b55c1833655b40cb55bd8052059cade95bfa0fe023a976c05925d956f627a81670a2156ee17f818b2b7310041d8523384760bec919831500b646b2adbc2a5014d56d602e8df9037e46b2ad9c1b9029d56c60bd81671ce156be140869b2b4d37160bd81771b894e262649389247512ee25d84ceab5b0a940e180a0a37348ec8dc921cab574d8415282a108b654aa628c53d0a923142ad4c401081a3eaaad3c2e705420a94ab09230a2db048c8b655a58912122c61c55a38d1655a2a90d521247556860149309a612129276bc48d09123b5a779c53d0a923bcaacfd23b1b9156760bb8dcaab37118403c559982e248baacbc48d0cca1282acac49326f9564e2449591808a4bfaaa3d54729e1563e27c881c8193045493f800b019156363f487e10fca21ac24882430b8e50daac5c69b285d562602291e4ab0f0144977558589f2069409f558391421442082c10501fe4eeaac0c1cf014555f605a81852af955fe05a957d80720bfc079557b80a2462aa27c545289d55e6213911fa23e12a2abbc87928a155d69c28088aae711ac2275571838a029aab7c2f7047555b605a8152aad7559c2285231a26e48c2ab4c2a905cd559e0858316aacb0ea40a283b0aac7225c43b51ab892e46aaab0c40705d9557e08f916caabb00a4aa388e2aab753dc43b55598852447ca86555781fe04baa72c2ff047551f688b948a8c7f11c431f544b820e51f242dc77910b5215e13c944a86430c8442b47f782ba1fda8f5c08523d547a604291e8a2ef37e48bb44e18da2138289dc6d329c9) (ReplayFast.packedGroup 6 0x590a4eec0950d4a1034b4f94c904e209e4aff8fa105ca0a3c4ee91612883126c7a049dd80521fcc430842928822772a64d69f008202542e082bb0052459c3f287e920be1f84034806b1e72123ca64569f812a5a7c6aa56a18b1e1ba411d569f9abe5a660148081083653ec2f9848d10f221dc40e87e710c24784b4bc503084d57fe13890fd051e0b9287ec0410052123c9ac91610c1e43f297bc4c325ed558ea7d848d0cc2558a832c5ad20ca17bc9df80610e020c5c153875d0cad544e014969901150ede0ce828f076d3fb602087e90fc21f9482f8fed0936025c8b0890381ee0f0414c8902a993025ca899160918b00a4aff449189224a6a04ac6a5081a00a404a969d01150256b4b840d0d4a156425994c90eb618c422b85c1057600a43f287e920be1f844628d8900820252462c029118a4a6ab4bc6a5081a5a5cb4ec27105d95a6e0aa821cad2f1a942ac840d0052022cb4b96998fca1fa4020905f0fc20256034811105d6087c147819d01295326a6487caad2f1a942ac84b308ae362401480810836367ca908d2b2d2e1f9442f808f084e05540b3817b098634ecabf8d72ad2f17cca7b96411b3213d40378d3aad2b094c9b7569382e22ec63938bb0ad23387c77593171fed5a3e2648be4aba30bfcae85195982246545f540b181623c12b46c66120855a2e0148429275a58862b89620ad1319842469308ad0f023c2b8926eaa070064a81523982be465491c565380a2593c01892752ca55a162cc85ecaa0f1504a8340b181623ce2b40d50d205149ce028964f24e502c605880291e9250d43f388790cf212a413b93092866141487f567d82ca0564762567985de08ea725cf3b232a392a9c8c4c909de4e42b37c3c7070e465a83bc26320ed59b6114801eacc3174c551565f84aa16f2843c9010ea513de17b8336896f421ca1a41ff891a07fa21dc6710cc200a4040841b0fa6022c87f911d0afa15d430087e5103a21ac25b84f70a320eec21e843b1162013c2d250b781021224022955d11c642dc304955aac4b1234ad0560580524f0aaffc489253555e61ff87caa88315c4a7245f98bf25102a43c32b062d51ae89c8dcea10319c4840539f8ae21f4a92cc0292aba238c2b8887924b208f29c6c54f0951490e01b946aa43b0174227936104aa4e7a058c0b11e71465624b958ea2df03ac077858f1eb702dc2674e898c9a193c2f444db8a1e4e3490e41ff8be6190a058c0b1197a59b478280371eb607fcb128f5b0cf207fca52806508363a248b784db27f545be81591511fed3a267ad867903fe5294032841b26b659f426dc87f10ee23442ed8e89091a108c0e291512ae2118c14789c522de1ac43a585570a6907fe7ad8679004a01940f184230c624d947d981ff0a2e122c29e9451278655e4b02887909862184214857509b637640c48f2f00ba58ac8c2965e83ff3ecc9b2863100ca108cb3e81ff031246547f8923100ba58ac187912d237546560c4914325da00648dd41ffa94a108c268919522a237e474481ff1c31465621184631c1613244df4f5b9eb63dfa802d09706a13d6e7ad8013006a4654051819d1c3a46e47464f5b83c63d6c24592430a7a5434802887700ba21d4a4352439eb6122c28b94a500ca078c21193651f6614f4a86887924863a348be88611fea143ca1c805d2c563874261912d031259827adc1e31eb640148a89028a00b40147fa903524864fea7add02922a257fc8a1803f25da45440e28fb30c623fd4b3792530d02128c29d8f5b2cf1589601286790916129443c8861085215d443b8875221e4f0c0f1841b294a14f491d96252d0217cc2ed88511b6a5a0eb048e44ad03136c79a567fa476224c287432981ee0ca28cac01503724652b12c05d290f37e49b0939f033a0954a438524a16f0094b1244dbaa1a21dc435848b26fa543443d87e110ee21ac43c8861004a51bca99953509b6097c12d90b70b4959f60228679004a1224b12c8e310f221dc43d886110d61f84a1c9625085159ee051801901d60cac10b450f89ea13240b1850eacf300943ee885f00d248ec088821f043206248a58e329eb70714435937d09b214dc3ad8f5aacef1dfc194567585f603bab37d25311c559b60588cbd1e9259b4b378c0eace71b14b38c4eb0a7159be93a94a52cde3decb1a841b28a221dc72d85db1f0159be33c92752cde3d12b36d66d181d59bea28887910c248ec8b68dd8acdb4d947d98051005a479aa35c28728d559ae7d99365065648c2b34c57904ea599e397861aaa57113c6fc85b1038654aaab1d56322dd59962a484a8acc7223440394f2acc3461407646ff862e1bfc2f4565fa25a03b2b2ed135216f42dca79565b808a5892921c02510f2218421494390db221ec3f0887710d60114ac9937d087e54d403580f90aca097c92194f2ac4b0094b12806aacb303e482a5625a6fa10fca9a80f92c49595ea98923aacab11841048df8aca74d846fc81c3226e4dbc12a9651a25a1142b27c0312c9b04a403a51c3a386186ab25c3c9082102c60588f38ac9317cc95e5647883621ac970881cac8b063c17f95db2c8700749dd56418be6124c40e563f8be6124c23c4885898e131444252cf804a045491d84c902da4b3ab1ec2ff031e00dc079801d2bb558ee3e08414ac730f343b6563780d2583608893f4816302c4b068cbcac6b)) (q (ReplayFast.packedGroup 6 0x10a4431887b2da63d64b6b8f3d0d2e0bb2b6bc67527895b4e014809506765b3c2148867226209c40c582ff2b721c8cb6986130cb613f2b6ac3cf05715b4e2f99030ada317cc32f8612ad9f1004138818b05fe0e9cadc871d007217fc2b88241003a4f9c07956cd84f2353c014833b1ab615e42148867226209c404a818b05fe56e439196cb1abe3584337861308e258146aa869709f95b2e2f9865d0c255b260bd8faaad8f1c9c30d56c582aa4a0a1dbd2850222085c1db82e2901b01044064c2982f630a2b61c05700e95b06277850ca42b485430956bf81025776aee94faad7b0bfcb5f56b9871a0542873c01d002e03ca2efc7df0fe64e0a19dc5df06761a9c13c84fd1e250cee873833aa347123c9e293230135439e04a8f4d006252242ef827904e2355c8d190e72a5a5af47a58f3926963762a96c2791e25439e018948921cd468e34890e789fa0b9c7d08f11051e19d49e54e1388ee14322efc0951e9a5ae435384fd1aae025415d85ff0bbe384c3a290e70cbe2f62873cfa90b821ca4624916713924a6c22b8ff69c271a9c22f955300625524a9191a300aa336c93090e70e0d177e35384fd0bfe1d142ef8bd98e4e27d22efd52d0d4e13f42ff87450c62170415d802917b2177c6139167227a4a6c0888e130b5a3e6a2efc2bb0d4e13f431885ff0e8a54b45ec918900521ca4b60804122ce44f43e990ff13921fb43f481110ae2130c42987e11c2658dc2d785df05de0bec97a89f902aa1e541c056c1aa5a303a5ecc5c12d822f648b3929b0fa618347cd845713912f66a908bd8ad83170439496c122ce4a6c4e4845712055b06a908bdcaa5b1a9c8c4845f2a5a548ab5fd64328d15af662a81230bc601f294dc02925355ae66ab809500523d3479c969d8cea2cf2b46c5550965586e17d928eaa77197cb0d433b8676355c79c953b181d551662a8c06aa77123c13885c121fa0a3ca89d6bd05cd532662a8d4ea087197c82154418e5209f47d0529b892a4a6a19dc33b1e7144f68b388cf250938468b387ed2262384430b4f3b86fe459a709c7d321fe15c4261954527e9315613e94e489fb1004a64433b812a00a419d8b3d0cea3d3219dc33b0cb61a44b128d9e8677025427e809505da09f419d44fd88020cee0148da11ae619d4ad0872922c9027602b9522812b0cec04a840d09fa1aa46ab969d0139240ea908dd4813b5ad422c85590d52103401482ed05d609f414795211e8e15e4214885f10d2417c8bf808f02aa05ec110821d0246067404e8df489fb240c34a865b012a13f462a8f390052020420d848f278a21e43f38861011210a421386090a0611e262ac029167a31542bc8e110c293156014900b167b123c98444fd9206355404a8d5b0af21a5432d80290102106c9e6886710be218c898887b09f9240e19d8095081a00a417682eb04e209f44818b3d1f423cf42bc842910d245fc0bd808e967b0a3c014808b091e1f949e1968920be3d5c8399189054600fc82e91589207355420682ed04fa09c404a802912065a34214886710d2218c898917f10f6023c6ad86712102186c23884a11a9e357c29d836706e64624b558b3c920702542bc8d5a90e7015c230433b9aae315404a833b0d523cf460680290af210a443487e322fe217c82f86950d521034020916700d24a0c1388279022205547d092452882025c0ce821b0f6a56ec6eb437f893601043f287e920be1f8404b9073120601a219dc09518aa355c19d8579081a0dfcb4e8872987b5ae41104873805210a4434917f0846459c04791f702aa059c0bd96b5180e2f545f580b52a5e54ec233437f812a31546ab833b0af200a4214885f20be103446f827106fe155c606804105ca0a3c83984991e750dfe6068579005210a443487e310be417c0208069250604440aa821b076e0b9219dc33b04e24ca219dc40d0ee20cec2ac951318890ceea9081e3005230f47099167008200e43f687e50fd243fc3e988530fc2130c26384c50ae215d4034963702220bbc17f913d1f423a140bd872f06fe56f4835833b10e61542b5cc0ff04395ad635496b0abff237c6cd551184fa56ea62ad6b5012a5ae4a888029091e4f0c2068081083657fc62a85f30cc24f1443c87e710c211e4b4b8088abff00a424793c32bfe5af632d93c510ee21ec82f87e12705544604a96b52d7200a424793c305765442b5dc36d12d9544604587e90fc21f9482f848f2d12544462a56b98052123c9e1840d0d2a5ae4aff8c12ad730aec014808b0fd21f843f2905f091e4f0c60995118082458404b806b04920f0402080972a2201a2b5ac09500525ad4433886910c644c48bf887b0112356c2bc8671278612a423885090c2513f66af85f32b2e13f49d956b788d62712b5ac029279a366ab59c5f30cc2185a832c6a520c95ac62ac84b2a6f74dec25256af80525ab6b448f4aad57465c87c87c8ad4f118c61b85eb0b324e8204ac6a5081a5a746ab80950d4a5a9c2ac84b32d53117c60756a7ad4e3ce2a44c45b29115a9e01480810836123c045911d26121f4c87f96a5ad3e1f92b51d05d2419532613e82ec90af05ec42b49dd8a02207204ac0950d4a10344ee8d572d4609c413c95ff05ca3e8415182a7248a53246eb56a3a2ce1f9c43c90ff0fa61f9420d8f390102123c9e293ed2d3f180427d881ca9934614a34818b05fe) (q (ReplayFast.packedGroup 6 0x21ec04a80290ce2238c8b28f3490e3027c138827910e23116ad482e290e317cc13c8271013e025415d8029051e0a841528c4510e2388c72585790cba10a443388d11d26124ca4f4e939e6e302c7884e4b84e23c5c7ac8c0b981648c2711c2bb012a027c1478c4510e217cc13c82710052020420d8e4b0af210a442f92bd22a23d4c7118f149c9709c478b8f591c4756d4605c6a9284d21c601484231c46119443885790cba10a443388d11c96302c606859d03fd392e01485790852218c43d885f10d653ecac48f2c90e317cc13c81e31e2e304c7ac8f3d1e6610143309563244a21c44d885a307724302711c5f30052106c8a88df90372388c2bc842910be55047254e239e7a3d3c90a8e50988b027c13c95a904e20bb43528f4c9183014432fd5ad23060b76150905d256d027e04a8c4505ba1dc404f82a91f664d9434b93612ae2194c32a85bb0d861daa04fc029213e027c32f85790cde10a443391312d8d197e16e8f56813f427c04a82dd0052197c04f95711182025484f809f014a00a4821857123b9027e01490430af215c432f8095188a0b7420d96cd013e230613e88571181027e14791dd014606e404f87292466388a04fc5f3037206fc04f92331d2655bc8d648c18052410c2bc8fad092e2302749cfad1cda48e46fd4e238cbe17cca9d9149117a225c8d58e2302be3a4a84fcf4b288209e416e909f229e3c5a84fc27904e2025416e82a1054a3c5c918956f0ae2427aa20c579213f1c9c84f4c4585ba025421196d1012a56941548fb326ca311432d9255a4aa48c2622c2dd188a564cad280951e7a30342bc8fb32106219c898861b28824c02ad2cc451e820b7462295930052410c2bc8f3cab270254138947b188a09e47d0840104e20b743b885ff0d560bb28b2d15126c20aa47ab96271ea1311616e8095084631148b28461255d459604a8f319bf206fcb294c45812a0b747989165188a19d40148c4905524d84ab895a52611459633a802908460194ad096bf08d64594045897305c21f9c4d888790f2212a2798c09505ba311433a87710bfe108c1388f3128421aacb2a4f31884611ac798947b182d3cc63b884232d7e1aac15491bf26c255c47988543138208341714f319e9e3cc4840d59311c531163b882dd0bfe18c435585f30cea025401484232d7e5b3c8408c452da34abc95b84610242594ab67c77105ba17fc31886ab012a108c13896cf2cab4abc1769655256d5b3e3b882dd0bfe18c4355867508465adab5fc0652d6d5a5e13e956eab5715c462a540f864e503aad3c8d125d721fca7d4f9da4ae3d0216ec09505ba495c7a580950d4e13f497585ff0ee21d1439380292086197c42b88c10ae22ddc24984972d9a115c7ce52eb84e2569a16ec09505ba49d4a1095ab22da228c97595211c3e230639380290102106c2f9865f2a76452445e88c1103a218cb4b52eb812a00c4138827925d50b7604a92571e96108c04a87270ee2106c84f857105ba3d14b5f8f38a13f00a4214909f2da15afe27796bead9b450c0e285552ae24bb4009801b00b64774152823f062e0b6c196821eaa1342b482e514f8802453a16ed14322a255c4009801b23ba118c16e9509047d56f624595a0aaff1a4417352eb80a256b4789840123ce0a84171521589f25afa878d1f721e210aa845c5ad08964efc32890e92115484e13e82e497b314a432843b78cba197c80f433b8dda4492112c6c50e81025604a88df24250256112833b012a00a413c83b71f564f842bc866f0852219c8988bd91ba10ede90996c5012a08946ab921325d600a42bc842910d21f8c42f886b20be219c898840104e20edc90a954905da196c34b957f1e6e52147ae557f8af25b3c5ec8de0a42b15e460c921517a94bae01485790852218c43d96db1e7148563378bd8a4270cec7a35189a42648ea614c37f01112f6639381772429091e94784e708a1089619d809517b255fc46f8f590e4e1f4c2b880292d3a30a41128155011e1fa4431842709864624622812320464bac02a8053048d46260148155011e1fa4431842709861f84adc85ff0e8a05f4020963705de2364014808f0fda214c78b8e51070256f43cb89f8844b00a4b4e8c290072089462281232046006402a80532776091e17d8f3d062e1a5c8c442258aea0aec0148081083601048b3913d21fe1f943f4811109861f84076806b01560c943e7824704ce089440f52c7a3ba408a614d5b91eb21c9c0148c2902aa023c3f691312a763d5a614d031007200a4a9d8c2911824b1c8ae4c29805217cca9d865f118e45248bf9167185156e69cf8c54aaff2f6404a80292afe56e42bc842910ce44c46b0866f0c361ca46a755b98676366aabfcbd906760254014827d03160bfcadc87231ab615e421488672262186c3378d6097b30cec04a85ff005209e4b66957f1f564f842bc866f0852218c43d96db1f425b4c34b874517b15b668cf9158ada73eac01485790852219c8988f1b2d9f1c9cb65557fad9a09c404a85ff005210040c582ff2b720e9c38e96cf0af210a442f886910c6417c3f1887b2db25b6cb69869705d20a9c3a083510dce55fab69c3b72da63032b6dc67127895b662bc827105fe062cadc8723005210a443391312d9621a43f1885f20be10041db8c172da700e409191db22b15b3e20096cd04e20cec04a80292d9e) (ReplayFast.packedGroup 6 0x45fc05486c30bfe108c94188df02aa09c413c8fa1181644e47ce8dd69e2b02a4361900a81531b0c05480950052304c2bc93cd10d2218c8bf887b2db62ff4aa39139250605540ac8bc32c2e2f52054c6c30152306646f8f469013152c39795828953237c04a8eae8877022c3f388790fca417c247913d239e07b49f640a98d8617fc014842304e209e421d880918323d7479d8f350af219c484192832a8e218c0aa815910f612a40f9920f007e02a478a8db5039e376a78acf9d1e2a46047224f9d80720bfc62a9469003a08a485180f29e6b09c44048f3b1e6a377279dc02902d644e494087e90ae21f843fd80c9acf2032279ac27104f230647ae80291e6a4a04aa3815502b23d3c8c08e509e6b17fcad593e2983300a424793c31e8d202604a80291d5e15e4338908327864a0c433886308e244c443d86130a1212a221dc09500520a3c21d8f351eba0aa460c8f3b1bba20247ab4c19805230642bc92832a82551c0aa81591ea2460472a4c1998323d5a7aec0291a9e356c2bc867121064f0c941886710c611c40aa816b226221ec691861311460bfc3918d6108060ec279dc0290af24a0caa0816b1c3d3cd67578d410af20aa4aa08eb29daf123c9e146c38d863ce2749c0810be6124cb23449180521242725d59510d61f92622c6a518751b0e3618c0e918b15c4aae4809891a19849e791388d871b0c2e082bb00523114b44808b118a20247258e9305523cd476b80a9007e49247054ed78d8631143e985710576170401496890116231440487e710f2392c4518e9305521a44711842308c63b5c2f84f35988a1f4c2b886c300525a2415d85c1011623144048e4b1d261a441548c550fa615c401c8e230052022c3f3887911461fac83e87e910c61f8421184630be23b5c054950302aa3e6c84293389daf00a404587e710f253c47fc8ff10e024aca749c02901160aec2e09689118a3fda725c8090052311404582bb0b825a2446280951da9388e02d95d6901331143e985710d86108c02e8e23291e4514b5786910b5a58ac32b85e902160f64404908c9c4700a4b4482a91e9536461548eb2988b1b0c2e082bb005209c413c8d911c463a4cb4c8c451e6a3c4434882e508063cdc4518e4b10f13a4e15d82a92d32311479a4e4b8fce218489c84292b563752711c27904e2025471196991d463a9c759869105ca100c75a8675216d388e04a808105523a9c76b8eb31c2317cca7d887910ee21ec43087e12c8d364613886c3084601746258e11291e45146c886910b5a0b94b158657211a042c2044e118552364660c8f4a989702547554c4589120114b1788c5216e128c8f0860f03e6483a61dc40305c9306624693388d87311461d8c450d86170415d802908363644625916721fe3064708929b1fd138463f2886b20be44f415d80810c6217cc24d8fed286e20748b0863b0a02384260ccc45012a1b0c6c88c4b00521f4c2b885c10576306479d900e98331a442d682e705d6195c2f4827d18320f3419984129897170404a827104f23e841738691008200a47548f412492126c6eb85df18aa21849334c458d8600a42118c451c46392c3e9808b167a15c43f2865b10d60bacb5387d30ae200a459e865b2d125a746258c191891392e2e082bb005209c417382e30cb64f1443c8861085215c42be861105ba08ec871898f1392259c2f3824911e227e2711cbc3188b00a4040841b1aae123c62287d322ce43fc59e96a5223931161388d57091e1b0c2e0951283cb123c43c887710f61f9c82f87e123c2473c0f29284983316b432b87a90bd1302e04a8ea8921b1ca41f48380914719d49c646c39e72303c1478d57087700a424790fd121a022a16ec2792a89027e3a588bf0efe1e144f04095812a027c8c18095013e0144ad682dc837f060410b409f812a108c0df82a91f664d949b095710876027c34b86530caa16ec36188a30ed5027e04a81bf055247e404f4871a6ca3ecc918409f887602540df82a926c2027c4388c191e6e3d649368f4290e33ecc13893008877025492b81bf813e02542118c0b087606fc9b088712072228e23396b490e3029c0e180a500b61a9c92a41bf812a10ec60588711146311435496b5081a0a94150842309fa119c2ac8029010e45446fc876f037206fc19a94b12b62088404781990fd2218cb454c459816027c7ae48a3812a0a94150843b1816027c04386a709fa3eb481c443b9816388c605809f0876427c7ae443b9c960254438809f18163d7462288a31f3a3d4479a843b2b7906fe0df83169c9702546fc81b922a2302c438802908363e747a88e55091656f43e9808b0c02563c3f24c0b90e200a430a8e931c96302c04a809f014e029402d90c105d61aa47ac50c1880e44da725ce93013e392c7a686a7081a0baa725ce9310e2392c84fc40d0d4a0baa749c02910e218547498f468c2b17cc2bc865d0c290ede33083b69d27025415282a1010e302c35384fd1d263eb620685592d563eb43b7870124613eb615282a1038a4cfc8ec8533043a23d40cc4e93813e3d32605c87118163ce2622c6a5081a108c6224e4b813e302c7a14c45854a0a842ab933f2462118c19a8cda98171984b124871813e09c413c887118163112711cc171c463d02605c27904e2027c04a82a1054a305c7ae8f1b081a531c7118c0b1e81388e7ab908310c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1fac83e857104e2357434d862f0e461cf46aa8d610a92560a6c8d05f22c1312e3ee82429833059c5f548a382ce34fa0f8c1f1114512460d592e483e3124404a82791d4607c401485791d2507c624881f127c1228e0f88c18901300bc03c929700f907c624881f1012a00c440488a30d4e117caaa807d00aa014c481827118964e7ca0b4c4b866a04ba481c2e705da0f2420494029147228c79c81f128421244014952d2d59228e79c88a31206355c3e9802901161f943f388790b8218c487f905f10d64fb460581f126c63cba605d3a127e24b94831824d2096432ca754903ad5e228e4048491012a09e46e88d4f18163a8a404c1f10062228c3488c4b1011228e45181f10062522440486a708be12ccaaa807d00aa336c3d889029013202479c4c4b88be555403e805500a6049c4bdc31709520bac486c3cd0ca9202645181f10922312c014808b0fce21e43f5907d121a05bc404490d8052022c3f388790fca1f4cb4490ff08360204486848926165a7c251490d9f524d8c7cd48a383e200c4248827104f2228c7d086a72aa6555417382ed2baa0f248ba48a384f207c42488d9110f253ec45194211e35228e4518d9110f21fcc13c81f109222434940897b26c6353c78893ed03d24b924bdcd9110f209e4248897a9b23228c0f8803104e209e424880290fce21840448429084e05540ac85710986570c11e925d2bf6089c722831702a20f440a6497ba9f63ea2486c2790ae2183c9e294c891e310a4213857109864932451c2790922025475144a985463642248c4910fa617fc04a81f104fa12a445184911f3a3aca451c1f10952508424880291896228c957827d08be30344788571085221a48bf808f02d63c5470a90431c2d23c60f884a904fa4adc02880952ade315475348a3989607c42549421092200a404587d32d121f9c2b8887911464abc13e8c5508b6303448690070cb64c2a254c49103e2019415d803104fa3fb446f87d30ae215f411e823b044e08a425493b92a9225442dd897b2962092c478897e895312442548fad201d3e7613e802908463e7462a81552d0d403e7f684912bfd12a67f6849109513fb613e81f1006212446258d570fa615c48ee95551e7212447d6c02901163d763f3887929d93c5624895b8985306148b449038fa630a44e2449183e202542ff842304e2240c95792b70922460c8b5845f054a03fc9588f14892307c448184230bfe09c424892b1012a4abc79dc4611e6b4adc6fc936101fe0a9478ac12f29320bdc1fd956f0ad6165c35e86e51daf55946ebc351075112460f88271120602547558491181a00a476b84292502218c0b5887b1bae228c6f14ed783e209c4481809509223ace95b80510ae255bc753c12f01fe028a606c403298d124695b92af18aa0bfcaaf81270bc65184248490384e207c404a85ff0052108c48185c10af210a442f886920be21ac8bf8c0d2a923aac6ab9283227205547ce8dd50096418c8f2828f1bc21a5c1734c0d9d4e303401489030af210a4434917f2272375c76b8d229d4f240c04a80291d523b5c6a04c0d9206170413885ff08465b147ce490384e207c404a8903181a3d1c01886a708be5554a13807d00a604ba606c90304e207c404a85ff0052108c606954928d231542b5955321463ccc6ad957d25123942606d4692aa63aba481cc0d1896355c79c890302d63762606cc0d005231542b88e93885221a48bf939a9b230a9c18b4c0d805207c462a85710852218c43d827128d2006c00e82ff006202547578d411d52240c9e296d702aa198475a80eb27023acc622811f054e4dba605c16b120700a404492810fce183c43c93c490cf53b4361d11727350dfe831863b274107c60548c0e8193054405e86c881530324841886922fe4cd405480c9210607c41bf802910d245fc04780952a4205ec6e195b91d450dfe04a827104f20dfc6c880a500b601647518eb30d2e509c248d5c9062d0dfe13c82712106217c4358867226215e404a808108365b2cac4837f26c23a9a1bfc5f30c620a847518ea71bf20dfca138e6b25664afa1bfc6a90e4e3ad20f8d08310d245fc2e085ff08464a0c46f815504e209e4625913903e21b0c6ec41f19a9e3e7469140c99e8e03243e9857101520254353837f092207c4481969105523ecc8eb80a705d6004c00d80590796521c11f49038052022c3f488630fc21f947498902921b15c44be95c70c1a26020f8c6a70052022c3f48863010e115c9b094050be225cc9b6827d05b6247cacf819b136207c4499449181520dfc06487d30ae21a9c014808b0fd21f843f6885321fe130c04a82bb007231546058c0d18963c547fb8fa9008a12440b7963720560bbc17d92ed121a46b481c805b08120c5c15282ea9e2b00a404587e90fc2218c3f28e931e5d30a630689c8981b0aa47d991d7014e0bac00c805911720f2ca4380f098171a9c22b805d1bf250142f8810b26da57b48d6437f98960dfc6ab8041249237621bfc0c9015200a404582bb06fe1f4c2b88c550d4e302c2f58c4b057616b46ab80291e963c4c0b78c289817115c014808b05760dfe6ab80291e5e0dfc94d40c9989609c4014817101124a043f485710fc21fec0648dd9250215c413c8c551e251b0e789802918aa0bfca348571003a10a49dd886902221f8c94240a98152303478a908310d2) (ReplayFast.packedGroup 6 0x45240cd814ca10b42fc14092af08c24d8415082a5210a48ca689c48d0916344a924c191197948e666e815b195948560c8920f890a32f20c8c1f103223d228fcc3b12aca064a0c8c47d032123b622f92ae832335040c8916d11d906fe0dc81be91db3ce46ec819108464abc85f8461284237e4ada840711da09c4176869f037206748fc91b91ca947e69a58f4c91db064421192af217e118493a8df9037206746ec8f4511da3932868c17b21a106460c88d40a1af05640b58dbc8323460c15282a1255e108c0c882712562435c842d085256e1184924920ea1af06441388423230648cc9574191a3f24ac490a80510146073c14080872492435c0c85215a3064ac495b91f9255e0a0484282a50542021c2118461241e066c0b88928a3f3460c15091f904e24ac491c921524934bb495b812f2ade187ca135215a5da09c495b8903242a561a91cd1f904e2108c8c192b1210a4adc15282a1255e48e4230920f9bf203fc0ed920f062d48e61389233a562421495b82a5054211846fc80ff12060c5c90ac32d0c3e08ea907d56f05ee509c198861d2ac947e695891f89b9313246e451f9aa42370a361c6c32621475e07f81daa357054c0a68181069545260a9814d070a0e3c1764191832224a25f4d38501152dd6198812e874f062c17f83a696e30bfc8a44adb82e22fa256ccad916ea2dc42e68adaa29300e48a451918832466a737c17b02ce39ba71fd67d1cde05bc71f518788d624ca8c0c3e906f92a265118a890b9a2a328b2cc3d0261457611d925d2d71455e49385c71275413e0d0904f2879452621484270ae2130cafb5123870a054a287d23b10ca41f43fe84c9237202bc287819d28e6032a88fc1751f4943f618a830d025d432e5bd878716f143069228dd8a17f0a0484250b78912128a84fd36f04a60c5a0f2d24503c9421634d858d2b8e562a833c2e5201f0c3480741e583ca3762825c48909461224014808110f221dc43d88610fc2494c21484272c8e1b6426285f8a087015c22c918aa037059c8354d9589e614420f2cf471a8211f46ca8d411aae079480d90431e7200a404587e710f23ad4a768ed4a08700bca44501b8d3600bc0918075007e5224014808b0fca417c8cf82eb051e418c839848f1fd13a4e0bd8c269b2b3a4c6ca500f86160ae26cacd951e71104e192804122c2025c12484129b2b355c0f280c11b2a303a803c0b502fa05423a4c74902993fb60b8817b1a853eb6014817b2b7e3eb2403c80702313eb639591909ebb238c24495332cb618ccb234f2d83960c5a78ac28528513b862468da49dbf048cb6c4ec58ae2461a75ac02901161fa443184290fce21e43f2886b20be43fc59e8d7727d936568b3802908765052209c0f7078242fa0f2cf471a8209c40f2847d0b1a4b1c6ab8d951d5507966a0847d007209c46a0858d047a089cae1958b03ca355c34d835300523ad40f1816f011248b417387e50fce0f24209828f20be21e415c87a520c6455ca768f2c9d6b07940bd8d57181e00a404480c1282a3ce2754c15529753a4e23e8d4083cb350423e81e483d302d40be80ea83cb07a46ca81e49c6f465c3174d4183e23d22478c1cb1a810e1e22d844c83cb07a40f2838711e23c5a6bbc37f181523c64788f3c90e7048c017807d10e601d2478cee704e2062c478438784e20e1c7d0848f1d661a6c75f802f0052048c1738075051e00fc83987f30fce2184044842702aa130c8ae438784e207c41c38d770d3655347544e15823e48326bbc02f1dc2062c091840105c601d410b801900aa014c1ea9381062d0e1e13880291aee1a6caa68387250202242b887e70c5e21e439e93ed0a923ad21c3c2711aee1a6caa6848f005205540b38e15070e21e49f685491d260a3c6228eb4870f0554138869b2a9a218421485710c5e3a4c14782e51c6e0e1c9554e93813606748b48e3a9c2b1fcc82f886110ee109c28393ec9aef35dc0f88271005202243f38879278a196caa68eb09aef09c40f881551dd223c609184012a9a085c171865b033a0a3c8d141e983d223c46ad4d4183a20c5a478c8f11ae530062c68c5483d307940f48d5a8bbf447c21441e9805e09c40f881e91a8635dc091869b00ea467c17641e983e209c46ae869b2a9a35020f2c1e90bbe385479e81e5005230020f2c1e5182538566ad81e98bbe38547d080291a9e300460381e5891e00a40f281e9094538564788d9590ce3ce2600cf5d01112036247933883d307a40f9880c91e307c40b88e152501177e6008f1718023e8413881f1005223c46a18ec517fe123c34d85df05ce3a4c3f3828f084e022489184c302aa044492748f19ae6309c01c82711f423acc2c6823d044e1a6c24780291e2a23c40aa80891b2a1f92478c2711f4200a476f88f09e2b46141fa82ec9dbf123c43085de9d6707c478c4e9390be365682f8eb2980309c401482ff1b2a3c546a48edf1d2630027ced45708513c5617f827103e256ec2008f15047618741764f1584e200a4629901b1b4e3a4e11d848f0ae24ba42ef4d9585fe09c40f88029047615c42c6842910be21a4431905f0fc621ec6ca8e9318063b8424793829d270bfc01c8239044e062c27e914f08020e9c34896d49b2b07c46a58d951d2613f2759d4f922c13a9e020848f278a419c8394e938cb61a44a218dac9c2b00a404487e710f2)) (q (ReplayFast.packedGroup 6 0x10bc32e5015816a0d14afc451582e614527e0c05d2b0130de95e87e48ebf1f343e487010ebe0c5a5eec0a903222f7461b80a917ba3ce46798e41891a1984a3e933497bb3ce40c88e4117ba2eca79fc0070bb52f760c88bdd0bfe064489c87e710f248a279ec00701113cd6330944f188539066ec8f390a9605b4a238881103604547204ef98a8a341277ac54120113bbe274810b1bf13b3e2ae87c89d4b150480c4e4183f637360ce8df88c2f185c3978f129b871f842d148c5ad6644c443f88e28a33196c46240a981523aaa25cc02101020114249841d2222022c98487e50fd21f9c43587e110f254ccaca8069094618cc07c8325103a046425c8519100242cc26e40a9832202a46074cf98bb621da16ec59105b932ee39583e90f3931662b895ee989b16dc20c823c8153313424180a8989b124c79c93391979308e05a8196815302a47904c0d84f23e4a47dc03904fa0bfc079801d28d1168e01082ff00720114034811109434054a34446d8b223152054c045004a23ec24982bb094202a498e887b0fc201aca9a811710ee21aca9985a10b46166443c8861085250e436c959526a2108c20e81912446060c41085f30cc2176c2368e5091f702a4242842322e63cfa054c8fb01521284022827d181a300465d8f3d1e6a308a054c0a911f71b0c65e40a99f4200940228493083a0aec05485ff197605bc47d937725021f943f486d910d61f84ac4943722a64d0403440a9832232ec0548f3e8cbf00d432f4c2385fe0094214842716e215c426181552c6e233c9bb4c0d981a403232ec0392b8608f48ee925d044e197495a4c0d83e233e25fec19118252f4e02288e3263649fa30ac4851c39128690c8191090a120c250861517fa371c6e68bd31f82372a5fecbfd1d9e300c9338ef497fb2ff47528fc11d5d18562508dc3094206445fe921904fe128491181550906121479c80230c2a3b3c777934b25da494c77c46159e72486425084831d4a198413f9223083a48ec9a5885f10c621ac2ed887b2b2a514426c8615032a30347204615a4ae3ab2250cf39032212845ea861526a2377230ac4a1243212146ef8f390942486424181910be61984a7d887910ee21ec43587e12a6656542cc85a31ba611b643080450b82107421c82bb004a50e49eb842928de045c089857104ce11b440f90b320aa145c2a293a30ac2243a250d2190906121479c81910c2a4a5c92084930a96128443c88612476302230ad2191e72121413f92970906064430a8c3326964b5c62c926d1899185690c8f39252e120c249841d0322198430a854b094221e443b88612476176c5f746158906488c0c881870c2a308c2a596568c2b120c0c88c090a96185294bc493008a49fc3f0887b263949b69769252a4cf3cd491d5257830e073c94c91d888db1a942365255a1c60b92929c6a5298e0b9c1508408a49f073c299524d8b1a11b2924c87b11c54906330866518a548a6a7d8c46a433477c7558cbd262e37628efc191181d46d60e7814ca307073cab65181816a57e28b9cf3921af3c8423f908583e232f2800c72f1f551ca639491809f83420c79ad2292b1123b623f8ca8919b0c9c13345158e5e1452460c47f1979185639793988323493c4608615032221be2418cbc832321bc24e86150322233495888ed19c712147e748ed8322421467548cda56200c430a85ff10de127495b92af00a25084476922304fe46d48c180a325be0a8407f831708c22e641968f3505da08e411d8195045210649b5958108a21b04826486f90de185423d848319f121be30a8191256221bc466954908fe3382437c61510de10e4957819108c211fc672486f806206440289555236a338a30ad2af0c2a400422a8ed5255e400402884552a3a185443790d725623f0286bd3551fe53f0643c87e71f8140060c88ecb0c2a21bc24e819121ae45cc958900123be4d52800d2b10322421480051df90f21f9c8429492a2e706449589172a1af0644a7d88790fce44e49588dd28c2b3aac958886f249218548ef80512a3a4adc92095812b0e0cb49878ddf1eaa435c90c52419bb649047a751df90de477ca7852499d5621bc95891df29f518564378615256210e424e92af032245cc230524182d64866332941ca2e742fc7e74615832245cc752886f0cc20644a2188790fce44e46e986151e4545ce43781911d9606449588661289e21e43f391391c010f8e1f1917290df21bc23d8f38a36746cc0fd44f989f2490490c521588f63c82800d00127263f722a7c54f094d477e43c87e7227237627e0d1391ba93cee08184ec91db064467248cd83223f02437cf2103234ac40c8465f850657f232ec2a526dd185697692c283234adc0c8922308fe3cec101916a8323508492680510cbe477c23f91df23060a3c47692150322552468485f30c2a321463f85790cba124c2ce864311962334430886f085200048f24615832248548ef88ed255e45ac95b95571a120cc40158d070c2a09c425682eca3bf492479dd1b5242a108c0289223255e09fc79d92b722d603fc96f8051005a09fc911942103b6050c00f966d08324adc957921508460144230955708a20cb4826823b0d82165a79dd5811e7606528dad1b5005a014403a922322d603fcaab8b99065a09fc8ef823aa49f50847a54eef9dde14f426484ef271549360c88d0aa467) (q (ReplayFast.packedGroup 6 0x495c57dd537250201fc3f38afb1aed41669729323216d35de43c90b695b74ecc56d4b3187961042597d3152789235e46b905927d52c560bb865c95fb01149984afb8fca21ac82f94731aed12f6264952686e712f40a8436b86d60dcc1bd837516650dce1b58b0906f22bea1b5c36f06e60dac57e48b39166234a589c249057a099a55fc72b0e4e3e9a55ecabd06ba0ddc1ba8a6a957b2af452c837b16612af61b2836314b923fe1bb8365165d0bce36882f311fd2aee55d8b13157a148c5904abb962a2aec28d8abe962b147428f8b14a14b0d5c1b8836916612e7e95a936b214a2e7c5ad5427a9e24c8c94653dda51a4c8ca274f19a7ba3c629b5c74b26d54d2e3bf934a83eb19e40fa4f8d8cf23e320e9c20503a53bce2a58ef2a77b09f4a1343ef8ce24ef21dac3b507dd191624d86448adf16242b745e186661782966c0b525990cfe1df833e9e2b1a7c78a54f980a657a2956c6e109754816140958a820f041c9564099892a02622bec57d24092c160428b04a5e700e497954eb816a4b3457c54c9837237e297fc48925fe43ca605d05f10d6302aa5dc0b5030606740a6549f80961d6c07ac6550ca20a3c2cc80f4801b1264041905f103a003494641ff8cc207fa97ec05725f9524e29a8fa2a91f1074b2043db8eca0fd41ed4f199dfa3c62a3ec06f1cc951ce3f287e910d6218c9d085c30851515e2428f3ea09f21e482788768b671d743e4456f845216cc2b7531b894a4c6c942506588a64192a21c18924455106154957e8877008421d533189124cc2a10d0e9055d4ebe2f993aea5b3126c96c53bfa77e2b4aa0bc219043a0cc409854158d465ac2800c7272001143e015850ea81b25f44c0860d12f14f8627586c70b754ee69228e1ca74b00a421453938c9a0f5c3b45391802a4e3600c8078a70b4a54158538187920f5410f5375aaa24dae9ba90a5173e4daa9bac77b0f061dd45ae4b9f8f2a1dfc5cf536b8ef61dcc5ac4b9f8f162e7a9a6c77716a14d2e3b9877d16a54d067b284c91bd120ce4199072a67f104c9425317a2fe4cca985c17927214c0632c86530eb61aca97fc66d20be21dca45504f9016417c82752f98fe621b443c837f27894ba60c38fb097e756040e791d900b62fcc05352df8be6198c4285237839e14d28f7c55723dd48462a58679291621e48be910f2c311c4613b949b0fda1fac898907d242211dcb4945678ace181c3889236a58f059c8f044a78cda1234253456d84a215b42dd51f383424b9230cc08d0fda1fac898907d23e61862961c19103c9134e37084d28bc31ef42f08704a57f040c2228133255a16ec038807304a2007a0e6c78b03994ade2f086dea3fb15949ba4af989a202d441a803122ea2be408f91fd062d2be626880b5212e5744a064add95662abc3be8a9894bf2be456e8a5f14b20d5c52d4a5f86d20d7452f52b5a56a4adc5a8878317194ade3c0879916bd4ad63ca87930ef62d52958c03905fe0902080c0ff0202028a648cc7b02c63242808c53f0a7a4042951c77313754a6e04f89e4a01340b42a49008a52f011424492ff29694a5605283d5014549b6936959d195949b60b681711909499e018929500f50cfe38b833ea4af059c044525389124ce2920c4bf020e02fa90cc96312ae0b1c4a951dfa69a54ca8cac3cd078e1c828b9c05d089d44662479160a2230a042c6823aa1ef1c1c2f45095a7f64c8c9054f3f832202c279ec9a3132e0d844f14f358b9217544b04ef98a7a549231cc9c30c72272a777c87910ee1f9c82f90f69c834d640008b3c9b9b152c01593a5099211bc9c543df851216341ef4c9989124e9261cc023184b19fc131946e9823264c4ce836113752fc68be848f0106152c0ae84f5291611e4301851097bb123c0d091cf20be21dc3f9917d0082020c2a5815d09ea1fdca458511001e180c23c4adb90ee511a539d2f90fc9197601391188bb329cc1b08a5e85bb04cc0754285850a1634ac583a30475001e0548bdd1e72001c16e8cf30cc212342f981911c8205c48a6948b184a21e443b94650fce2fc479f808885bb001c79c80a919e619842f981910102390461c944f10f21f9c0b88f3d2745001e65e85d905ba3ce45ee86310322477c720917310f221dc3f38fc115b60224046800704f2176c0c8865d17d9176616e8bdd1e7230442ec8eef1b9a3262777c6311df2511c440881b0076017405a801f28f210b401d9218982317cc0c885d91c823cd443c88770fce304456d8089000e4652608c63103223cd443c87e710ee00ec040805d016a007c20c84511dde022400393b309de3042777c1550076064484a84cb1ddd1766318819100720174235940528f2579216ecf3917ba444422982dd0bb23f049294dcd8cc212342f98dcd2481494e02e854b089e1664330848d0be6511c43f88d103fe0a3c8a2819d193249060ae95d88bb32f7479c91110a960174229844f0b32501401d8661288e21fc46881ff051e4514085855d09d2132c21b85d916c50b760c88e4122e621e43f382dd2935477e2ff8486a2233ce4888819117662f7479c911129f6477c6725229801200349d951df8a96220440d887910c250e426191df193200e490cc0b509aa37e405a8039033a39ac17d80f301e2055495151df883633e28b9c661091a522a888ce4123bd197613e805d28d251e420c845109ce) (ReplayFast.packedGroup 6 0x34641db8ac093ab17c42f782331729252e4f289d50a46252a5cacb9505cd38f671e9239193938f679a8e6d02de38f279ac16502b23b0a73dce7b1f2a0594674480990123cd2856c58d0be13cd645c912728060cb41829223172e24ca688cf3506ca29a45258d1114393cd650c8a33148a344612490da934f1cac4d38fa6981b2ac455a877b15712b7656e8b410f1a1dd454f4b41956a1e4c54e4b0f84f23c9a53aca751502141453b4aad955a3b0c0ae8e6c955b05cc0b48e3c955706440994809865a0fdc1828809250d269673d81691f29005e2e094b1002d1a865408a6106ca28ea2e4c6a1134a28a42e48a2a934b175455546a1945a2abc2e58aac8cdf0f2c65740178b823cd400b866f134a1204350832d0dda0c1406a846b00e24a82565c12308d5269679a80170dda449c4d2922305c21d147a68abf197a3c4c56582791e912b2e0bd8a4693db0944a4349a58cde005c11786ed1e6a1704196840d0d3e26942b4955f193e165a4d2c40d07ee19bc1968d11026601c485694868cdf005c376912711723cd4170866f13da2692562c3f527fd27b62e080170ad216ec19686ed060a035495045bb84ae521c2dd83f500ae4ffa4d2c9a513da52b453dca210b9a29ea4f6cb410b9a2b2a4d2cac50b9a2c3a37bc07112f5005e45c8d111e6a0b84337801729d2477495f80e301be08f411393d113da1bdc10a87c128063034a9193fe8def276c4d2877d0b821c5cac48a2714aa2a1c19385cd0d9e1bdc55088e70832441c3189368ab130b842048fab06c625e29e8c3cd290d04ae44182090812089c09552bf865a04c41968f3505c254f4113948707ea04ba79acd1105ce005c11993d10cdd018e0388447014e018a688c66f05be2e5468885d51c7f17344f74d119e6a258a5cac3c904aa521a5b7c5cb13e119be45c89ab16de19bc5ca897e995f05440eb4b9787960fd47608c3e972b2dbca56893e968f187c21784ad090d25ee10a81328cdf005c2e0832d045608cc14082e1154a2b5c5748b950cde0944426844712f519be00b88b9168e0cb48718b9706ce3e9c3378fab081a04ba5b7c017224e1bb44f5490388ce11ec23440178ae21704196958916de005c01e8c9f120615b411e82e1025e09444bdc97b0b79240eac48571002e120c6578ae905c2240a657c0df0335327e22a8132920756242b88017090622e492e81512b15056e16f83cd07ee1964355401796de15c400b822b05b60b84574815b109a09440388447290e018c1e580a682b7562497d4017ab12056c00b80390255056e2b88b6f2b12056c606823d044e240a606c7c1157712c42b1415b8ae208f41138b6f2b1222e4204888328060f34481815b01be2e620adc57123ba4974b36823d065a488c0a5958b0b82106495f868b1a222aec65c85791f4e327c0ad8cae957714dc6a08e3f2b1a303455d558d9f4605bc7664d118a6e28446888d411e45344667385791a21562e61f9156ab1315c445c83f50412083c0a7958b2b1105d60ba817902d231ca0bac17521a1562e196822b04620b84574948704ae09445b5801eab1308241fa8571065a4774051958915d20b9c12a84a9057156262b891dd07ea0b7ca43958704a242b2ac3c32d0262417494fc2272a792b9e3b98ae697272874517836514312dbe4e385d312b12db651085d314fd2dae18286c1017d23264648b6f16d617245b648c99192270a578c5d316392bae55685c714590946128929e95d32ba45788b9515d62e4aaa9ca951a82360294fc25710992a56010913c91730f1c1969553152a4a7c8ba88b8ab07142c28489cca1b7233436590daaac71b4c306864124a14a7e19683c706961af4182929f1099557e17086a50d2a16dc8cd50dba1b61bca3abc3270ead5556129884caaa7554c893461984f21cbc30c4a95aaaa0f1c50bd169069128465088a171526148c54f4a178a3e147454a4a119426284428d8a168543016c05140a180b60a840505555865a0f1c18295538d7a0d2aaa4c9d7126e141449a49d79282274428389e2929b25347b686611ec5253633c86631f8d1be64e78963129a275c4f980fb064e1be2aa2c63b24a1543e397817909922a3a095c32d060a04ac376953c9d6733647598f92909b038ca87433f909a0cfa99fc7e90fc21f9482f8021267d54ee471931527e135de0b38d76972313bc29e8b90aa4f13bc29e84c92476217c432886329ee41f443d850d2a4b180ca2853178c9a0ac2877d317112922660d584ef091e152c3f988791132026c877948aaa270004a134b2f809647943328b2eaa075634940549f892a527aa78c633286d4cc62448025008a42dc998887910ee21ec430886b0fc2109c9be806b098a03e4192966309b94fae0f28cdca4df0094937916681eb012c24a80f4a37b4cd40b891bc97e3123c0d087f7012e003c3f9905f10ee2fc29d9c48f10be218c82f886b10f64b949f8851d09454ea682f87e10826454a6a1cd431e1d38e6230807c9a8707c465b456b8ad6007a37ac6cd0b9e1bd23abc63d0ef60f0c37a89010ead2e4626493a88a1f058c28744ed9bf2028c02c84ec95df12147a44aed8d8e1afc2674aeb8b962bb2574cae917222bac2e28aee9723174c2e68b9095d317542e485cf15d1241e71c8d4291ab2354483536b80ca04ca978c02525e1413e247904f29d935de24480290102)))) (q (q (ReplayFast.packedGroup 6 0xcb48a58132935f2a7450a851f157125ee5328eb31539253e53d8a7e929724e449f85d3124d01c601b8071003e08ac0484949a90e0f2c45c832d029e083ca6b49478a8214f475b4903842a58ea466c937124a147c4a146f78de62404a60466f96da29e21dbca9b152e174c512413ba90e0f2c45c832d02aa04ec10a83b71d8204ba1dbc13b042a30fc1db81550adb00dc04843b7865a08cc00b813b042a10543e087bf045619bc37b884d025d04ee0aa9487079622e409d856d1d8230fca74851b02aa005c09d84150f6e1ecc45c9487079615b47608155065a038c048823304560edc337cad70be22ab22b6d2fb027753a409d90e30a370554ac189d686cf3d7c0bd8169191d04ee45c93d1290e0f2c1fc94e90a6a0554760813b1f461474242847f0e8a04ac4d1836713c504ee151904d0d821b143a1813b139a142c4f1413b8a36147c4d789fd02760d9c734451b8a0e251a151c94b0546253c28d89488a3b326c7d142db9f563e8c2a18fa08547147428f89d884a70f24a43415b81460aba039c3c904a6521a00bc2a3158a01cc00b815b065a01c4099840d24c20fd463682db0466337417342db9206521a0adc0712446056a00bcc6d00e60a8c5628017109a488c11582db095a056c243869b1a310b6e16d82e682b712b4243869b08d501ce466842f02b601ca217c32d01aa2daa0adc2a3085e11ec196807102660fd42069261290e4a3c12b84690bd20b848ee4073854610c400f832d00e6056c64f4073854610c400f807302b70fd41139486825740448044073854610c400f897b00e622e4562832d235a19bc299848108f604ac00b813308ba52c42b6822727a21024a438a110e8a056c56e903c8cdf0824337497b80e63cec11393d10812220c29a40739e6a1f041fb832d0546085409780d512f601cc648832d05461bdc10a812f0456213279ac2a3042a12ac2b14eb386ca28fa745c77d157138f63b98a9e9a333c949618cbe981b0184b144ab3981a1e1c3b98ab29a2f1e245584b418f0e2d0216dc0d501c60b6c1e48c9099bb035407182df1921240e06a80e309aa09442f4890298db0cb409888cd065a0c1436080bf0dda0a8c0398071025e0fd4ac3822b003d2b16466820f1557037c0ca4a8fa4ba054a466c8b9065a233406a80df1d820824555866e919b0cb4466812e930b064463692c31b01233645c8209041e053a095c8b9065a05544668985151e0c1409586ed15892a3e4c28155117203540a8498582aa488c4c288cd002e38f41fa817501c603545478c91865a521cb4a82e697db2e545cccc9d02d23372547c017130a38f40ba840d119a0a8c45c84ad1c7a2b2c2408745151e2e560bd8f16951f1afc66e4985919a055415188b9130a178c352888324462a3c562d25d02952a3e4c282a30bc6233461f817507ea038ca4389a1844e08f24c2c32d130a1bb4182822f119a0b9c1e49555290d2616466832d130a17a4371919b24c2089c2044985972a23360aa9223046622e400b82e1119a0fd4104840d130a05d493089a1158a05a41968c9d151e0c5a562c01719ba521c547c2510bd1268646688b907ea08244c28175024609c4088817b02ce2fb4a438021014244f469b417582ea05dc868417582ea32424c2c155029d23360aa88b9065a23340a880d5025d23360aa9223187d0ede426807102650a8e00b82bb117253a415182e105be0edc8938a8f130a4a1c20692611199261616f82e10576548c8ee85e1119b2b145cc89851a2e23344ba83631341345e4bf8363135526164c2836312d52e664a8836312a92e5e124940e958b249c49a892b127e233612488cd064e1b3c86e4a8f876e449c1518017151e488c7d2869b0b223aca547c32d076e0a8c170919b044e41bc562948694c74fac7ca43b785461bb453180e305c2037c04894e9086e005c45c83b7151e33745cb88830d3e3aca5cbcec11cda059c4994a8f876e0a8c3768a6301c60b84a7484370d36038c06f80911d650ede15186e90dc61bb453180e305c2037c04880d511721a845cb948702a20edc12885ec876f0a8c37486ed14c6005c45c80df05c20edc3504a6385c20cb48ee9523026127b66fd817719b927560bb8df2934b24a449783651281202651e8a6306ca2a3a35fc6bf135a0d8c4c046bf86f60d9c4b745bb8a46508a1dbce8b02d23e92151c8090dc6005c18189d51732488c15182151a2d0a8e4048303065a0a8c9c88130854753a445c801710121ba437186ed0606275479a820907ea521c050840d09662e64911912f0d7a04440a585bb2a461afc68c82db054618bc1db8add13da3c921dbc9a503ca0eda68cc22705ce29d6118801e8d7f1da415182e7050229d22ddc8b910121bb418186e90dc62e64a74801713aa3cd4104814b07ea521c20684b30d7e044402a82530b7647741408a751a313cd65cc92231a2f49b449949ed9c5e3eaca87904490130cb4404830507ea035407189ed0502521c113823d2542094c17349ed865a202418283f501aa038c4f682db290e089c12992a1047927b6404840d0e8a0cb4182926113aa22e489382091d820854259812307ea005ca74811114ea27b468c4a75a4464f4405082e704e208cc8978d17193a33740b48a749a33275432b9223076e4f8ca4382e7014208cc8978d1783ca554c6184ac183ca3c921dbcc9d1a2e) (q (ReplayFast.packedGroup 6 0x134237dce3f13e51be653f8a210baa29f237bc9471d751bce77f827719711b5649586d512511a863508a9b16822a62350c6a1156a1e3455746a18f26345a337c77312d10b7e1e482df082d18f61e687a9082d154640285508c3b324c0b18c7c8bdf0cfca248017072a0cfc073832d253e094c09745b987960f3429c45518aa2435463a455182da0574639451f805a024228dc7c10d6514260b881771b8d018e013806288d3123c98d43b381623daa1b2c017065a0854ae7433f802e0c4410a839707320942188c017065a573a151c1ad09b5095e01891dd00f1094e1f9905c84a3146caa4413b899236ea071c16702c63222038d36f0149018e0bb937f24f6034200bc32d002e018c188840f041e082410a8411117253a4038813b21c61e9411380e301aa3b041288f5f0a6a095c1298061003d095e0b48e5c84a30c442078209041e089c20887b70f661e9410a8251003e4a3c12b865704a614d40918ec11e761474241847f090a118c2f78ad9202607d437c42538a2e3cec151425186225a5209dc13b00e2142c196801700c60c44207821513c601c4283813ba9d22744196801700c60c44207821529d227342848071865a005c0318311081e083ca748935065a005c0318311081e083c10a89d9027601c400b806311720cb4188840f04121044107821529d225043d289370dee147a09dc071065a005c03183110822103c107824511721b8c88987bd0f660c1411394b104a22134039813b1416250449e892b128624e4ab1893a827717ac119861c80e31704a588071065a005c0318311081e083c4a540718b820cb400b8063062210443b8840f041e082410a81e3117253a4376822f046608dc18280d5024652c426a80710f5a1edc1b2884d04ae253c234849d29262e4c54486f312f61bec44f855080e31704a5882510b91018e19f85c129620cfc4a480710eaa10bc09d80632542252a031d487027625240388755067e0f2c12983b30c1a018c33743b3917204ec4a480710eaa0cfc1d9801704a608cc30e8b470b71187651086a1149e28ec15e8f5e8c1b18345758aa48c1b183451385c5145118362e685d315410ece1299487027625240388755067e005c31e83b30b721c5c1e593d10eae24fa2dcc5c127a217242b486550b710ece00b90e3067e2524038875502761edc20a83b30c3a1d121d9c5c1024619bc256846b09021aca19fc32d067e1ba430683b30e2f25240388755027653a437bc9350d9e24fa306c7b30e0d0ece00b833f0c7a18344a480710eaa04eca4383cb27a222e449b88cd076624ba31ec2150f721052306c13b129201c43aa893e8bc3275c71e8a9a8a3f24bc466893f07671bdc4a1433f867e2524038875529d204ecaa443658a2e3cec508433f867e252403887550276521c12993d1002e22e410a8903082a1dc43df892b29d20ecc11983650a3e2aa45438aa3154a44a450688228a3f24f41d9823306ca250c894890511d64dcc49f436594d62ae452b8aa715622ad438b863d0ea624144759372867f252403887550276521c1e5825327a2005c45c851f0ae20cfc48083650bc2085448184150c5e1dc43068a471562183c785460d8c1a184478c8cd08c1b2924521863d2252183446a86828bc353a440486d90ae225ec282832d14d62ae44d78a470dee2ad43718cb51e123c64a62862e86cb22e4129813b129201c43aa801727a2147c19f890129d220242f082c106ca240c50746f78efa1bda1b2cab106ca299a2f0c13b129201c43aa8928867f15c4a7485e1143a291c51e8a49146e29143b98fab067e23e42828faf142928763f7862f145e28723f7cf5f0fde3e9a517c6991e2d28767d588e79282250c3b9893e8dab0af449345e19ebe15c419686e312521fbc7d3862f0f7a1c1a28fc94900e21d5409d825327a2005c45c851f1ebe1b543718a1d0bc2239c5198a19058a290a50eca5514820af451346d59ebe53a449c86d511cf1fbc7d3858d1e2d1b565238a3d149228dc5228a190daa1dcc19f88e729c1147e4a480710eaa04eca4393d1117253a4404851f042a0fe44bd92610de614147458f4c8a3f22e4a74813b129201c43aa8809002e105428f87bf141f25ec282894094171794a58451f802e1054a7488b90276252403887551012521c1e583b304a64f44506851e8de729a455a83651489147e3b889010de6147c55a8a2f0e1a291a28fc7711a22283c5058a491432147c1628a15a3aa28fa507c365057a2872480ca4b14ae0d9451946f392021bcc525836514ad283636786d515691bce48086f314d20d9455a46f38de61c344738a1d1462441ca604901948e292452294cf104724043794755841e5352193c327049209aa386c2bd172d1bee19393e880e304eca4383cb0766094c9e888b929d201c4374935d090a1d143a387710f721ecc3db870d141a1bec3aa8a0f14a22a445468a8b144652e41248327058a17544118904941b2a7c5298a8515362a6451286cf0c7a421c2ea94e08eab01c424287450f6e1ecc3dc948702760f2c12993d114291bee5068a6d14d2299c28f8755120a23ac37d8a1c942b4d7401b8091046624fc36787579256250c466893d124e24e42e7875680e304ec00b8071082a083ca748935082a083c10a894113b3141449b49d78f121ddc55b4071827625248a589d7085e2aac038893293af) (ReplayFast.packedGroup 6 0x3a2e24490b7087f4c5421f4e69804a11a271fcd75031e34b2656d26d250232b467e8c8f19091c362648e1c8d9f1b3c3864e3d861e43ea063c0c7063d300e6238bf79dd2045470e47d997ee300c8278bce8e633e8488e8cd886371b5c18d87d90e61388e1398cf29b9b0c3466d4dc786ae3d7a6e2c1bd02e936ee85990549b7307d47c68f8a9b03085483846d180524aea18fc6d1063d35ee0578e8c9aab3c0c14b8d54863f0c7c9fb94d29a3301942334d17879e056a50ac0ff142901fe040807e9a230f5c98b46e3879a1b8a419c6951065309e0c88c2691ff0dc447f45878b0e498a66ec335215d229e19888a68c7b0ccc31e442f81fa10ba668c0352ba532961558e2291d31b744744c9f88de4b8204cc0210131210e12f884299370494b3d4c918cc2577a2bec5f30af9091e187824680ff122403f4c8f82da3732003c1e3000d31e620e963e886b1bac21a4c75878e0cac1c1841090630e3c87c4815902a20c2639c6dd0e361d02587c3c912191bce29690c48c3b32e45878f0e860f1bcc7e7426f955a1872134c26f060e09a251acd51146a3bfa426c30d21390c6e18d884c98db059c7324bfd835641825f4c60329ed2e5e26c9298972748d42d24b8f89ea523a5c6c66d26110dfe82f886b06fd2db696b901896d749a443b48b784b6097c01289d1084e10a4025848f0cf24d6c8ef935910ee21ec89a829320be21ac3f0965b116e47c48e74b5586ca207c1334b47892a00a421390ff26f6217c1608b4295f71254014808115f64dda5a0c11100e9058626492d0815f058401580ae96571b942cb4b29805e060c0484a75845629d2593c54b1de929ae1879102870f015c1c345d98bb20d541b68a6a964b00cc9c64b2389a21302590c181037a053a589c7590e412c2e562928a961303bc7ad80ea894300e417f828903161282583c58d1a0d2bae012955895a343cc99193fa958b02f4a2c4ab98cf63e0a556c1771b712266556817311312ade46388e288574e3c21548e98f66227a45dc8bb11d22c843bd8b1c956b3eac1398f8291df35a40f28d8091d31e043c98b2891772c8c592877d163522ae4be8951058a25aa290c8b91ebd12de33182770a420a5c00084b68da7114c22546b79dc605fc68146118c221b4c2e994e311de23a445588bb0afe1adc89d4ab187ba196c16792188773198c1dc96b2955b371444c817918e92aa60b68c78954f575400e883491332a9c0b88898954f37146524aa39efa2ff46cd4aa186620f244458317020614e2459c3cb0792029a42cc71d219d1a1612695448b87170c34246f5841e464a0eec5d503b90fc619183f110b21bd2342c63b29ce22cc3424a91a79e0232545d28f08a10e56195839508212a2608e8016913b194412a8654913305b40b98c7a8c6b13bc24780830a9622649d186370c6a026c44e8526949719e4393854914951ad634386508b0b1fc49e045818b021ad42c24a35852e3ca23f7c7ef1e3209d465a4a1d86c228d2432ca1d10c929ee93c945094db05bc7894a69838a45da533c73d05fe0a24a314a65851218ba52bc0292869295617f90e70ff9294617f82890761293e2478be8949750cc5204a49970a2e1c3c58b4e948b1b241a183aa948350d488b93b0947b10148f74a33a35e337a518c2a905d128be5c68b8f0f162d52514c73d0d3218ba510c30f0616077a50eca1d16121dcc5834a1d8efe1de4593486596562c2c3c58b288ffb0a2495842f3863e0bca067c4770c2502be05784f5099248ec42f886520b61ff483e80ce942b0f2c0ef48a1891e025c99194ec8a1b2194431907d10f622842864a1190c621ec42f905f1d4d283e29e84ef2641231e012804500d6172ca9946ed8a7a13bca05425784ae41bc03e82390dda449a45ec27720da22f4463905f22fe41e40009434941b1f9cb184a0b8a7a51524ecc74b0ca9275e02b845b00f52746020848f004a53d24d7d50d10d63d724d6d2e52646536a4bdc26328e125a642f8863272e21ec29d90b692c3138c228494f927a0b3449845678da6159a4a5d29503b5252602092f0928f01842da844e9213443cb334905a7b204ba480d1dd04762aac8ac48f987b21952479c02902ce13d49c548eb8e6e1b2246ac55d0ac62336344919c9173249c49e82cf126122c63d09356914f0824aab489f86661c1244bc2ff0072584a445c3d52be5213636b836d05e1211e1d190ce8b77148c1e285bb299e222c48446e38f4a0e6420844df8dc652ca25ac1452229043608693c8823703e425a80c709be432408d426b8db64d0c135483981da03c417f8196906710348f74827837246fa411c59903fd2026277853d24551d4e0208752900b0174ab947bf804235ea3dbcad115ea1de43c5879117191c5601090768d97459c82b906c864f1b2c1938773104e23cca704521852e126c41943b9891a22f444b88c71072417c14b864520f2026c16a82d3077248a429088470e2a50fa2c1c8b1114e160a3abd5e321111d564b289610b8a257a3a9d05f27a51c5e01093088bdf266c1aa89ac88770094020848f0c1e12949ac846928e221dc124832520be2c4c04b881f06cb0f0407b90c2867f0104247808b08764cfc92d43118a921534764425393c2278c3b989e4802f005c1298365072e0e64a24825084a717bc1888123046e005c19f82530e2e015403c47178866))) (q (ReplayFast.packedGroup 6 0x2ec60258ced1776509c08b40a9890602a420e8eab090a2bf45d88fd71d6e360a5d8cc991aba012c82788a1284e3a540ce933b1c4902a60548bb0989f3f7c6d48c99209e38b40c18e9a97633aac2428afd0fb23f3c64c8bb104fe36748278e531652377a5d8cc990a96357497f9059209e3984a5d8dee8fb3152c5e78c3320b232640ce87d895fb478c6d640a98a2e3aac022854b2622045c43d87e124fe12148d68d82800702a40018cbc921f0a2451440039d562ec424185ff0a96107424e800315fa17cca238c5710f23c8c48793a295fb127457e92d10bfe122424e80b11eda4a4c0d282871cfe061c2b64afd9fb2515c62740038bfe152c20e849d008a4c4443c887b22fa1f8493f92bf0be6315c791943b2746000c57e81111ba6591478752bfa62221ec3f0887710d621e443085ff0a963ca493cc49d24f202c25d8c4831d562ec424e848518ae3c9a5d8c49d257e12145d88fe2a57f152c988887910ee21ec430886b0fc24afc15d90b5090a3f8a95fc49d090a4afa970c025091251bc1258dbaa57f02c47f1529990f221dc94c887aa577014406b529990c221ac3f090b4a50f073c8ec9465253102a665e8eab250e120c95d92bf093a02a4968c191182d4afe24485ff093a02c420e8fd1192239dc9658c08a577011424192870bfe1224755849d0a964c4443c887710f645f4430886b0fc249fc95d921122e213d495f80a9216a381ca7f8e7ea57f02c46f294ff1cad4aee24192bb008a4c4443d87e124fe21dc435887910c2152c24e82bb015242d4703865f1f2d4aee988804510f61f8493f84830bfe12740588e010bfe1274058931110f245f42a5848329fe4aecb1e84c32bc2391a95dc489083a39946488f96819f1cbc0679170a5273db49088f96a50f4a1c671528b890a3f72943c5171d5612742428bb10a96045a452cc9917a9045e85b887b0fc221dc435887910c2009445294390852131c08b527b822a320a93cc2bb2169338e2418ce2a4ef120c7905263890a02c292ac0b11b3948f608a8dd2a47302c46d348a5804a2294a37517795a200948bb4c57815202c25d8cf3f18ae02c21f4cf991f060fa47af487d88ee2ec23d7c7af0a71206640c887d263947d67ac8f571e2e3d3c0c3875b029a041c29c4b418e5e152ca45887922fa443c8fa490f8aba243a2edcf23259635422a3c02d00a245ac0ce8b4103f5069620e84890a964ec443c84ef1102206c43b8875101648440ae85db034a56142a39514a3e30a0c8f2c1870a3d46b682788a1033a46b28f1c54b1fc6326482c904f1c62067499d8e9ea3ab3f3c8e1c49d1d4d46fe244849d094a21dc9349623272d46b6702933b1cf945c639791708fb32f8c99d87d898af02a462b50b5808a009457e953300d642d42145177809653ec330887726b2417c5aa92e4a27b009457e94392526508a89dc11109863342897ceab262221dc435854b0846127423189c10aba158c3ad86890ca244a62cc9533176538462118e109f330f947cc4821822a2bf208bc04515fa54cc03581170aca092c928866d10412916042930691bb17e423c48878cfe56823dec08110125494a7b44cd8cea13323d7c75b0ac64e5a358c45d0066164411e944d047e09f4a7444cd8a9255d2073c5f30cc2012c0418489083a53ec62c9359141e21e443b829b18f2417c43584f125ca10f407d88870369035e22e803300f61644a2680e111ba035c26684cb023e039c1138229047616fc14685eb0bda1ac43de87af148a0c5a883c75b0ab93a8613b8ea0a20719e498450fba8d2118483750dd851250ba86dc0bb28b1435682f933ca1a300fc8ee91e50ae221b443093a4a1930a042c6920524ba4662834c19105021a6c2c6922d05ce4a7c83450c396d6238a57bcc3f15ed33e633690c298b333e4a7d461b8cf2186a47dcc5518b223ea861c29726b117f68f185fca13b41ac43b45138912144c252461b8af2470ca5a451390f221dc8be910f0a261444605861aa1331a24a4f508989de14f4288436586ca2002843c53d16292bce43b905f27a6093443d87e100d601a4579832521312d568ef824d28de11a41928b54a08b0a0488892050d36411415492549d8b09fcab44e11804a019424e887910ee218443584292a66118c76248879026221c26e457f804a15fa6ddd54f26f61b6492848ad89123842403d65d2a9d15fe24488e32b221224471946f2a9e4dec8ef887710f61b64264856510d61f842bf937d2a6a22b407c8325100d229624488e32a9e4dec8ef887710f61b642b2824b10d61f842bf92512b2a54d445280f91b753ed60bd8fb4a0ef19d4b3250718e6648f2836c11f002d4116343911105520a0432a82e50e3630043d290cea02330bc804c1911afd3ebe38487cc9acf1c243e148f7835a12640b390608fef1bac76d438989ea23da0efcf670162359a084c0b5006a57d40a692cd03be288407f810924ee0e2407540d18ef21dfc4fc40cd81a200140664379809612543fb800525110dd61bc837513010d7e1b0835f12813d761eb909e887f122421f88e29eb727a42e989f29e772b5c8638ad896330a3c9e5482380ba4d84147882308a1171e58c8b170b8e2b1a79ac36d06353c0e33990489deb05bc13c808c9d7728d40ff4bfd82e22ff275bc04b0c6b4f740d5863485e70de41794eb38a7a4162753cf3f1b39) (q (ReplayFast.packedGroup 6 0xc054854b10ee21aca998583199a21dc43595330b32152c24e867913be158c2ae875b0ca1160e2c884230c62127434685631382276c2f3856513c2257436685832269145643d87e110ee21ac43c88610a9618c424485151742319c022927f216a54d462e9211033e044463295d118bd145643d87e110ee21ac43c8ba90bfe21842a5863124f232e20c7c003015231ac00180a9031e4114684418f800602a43d98003015212740c780b119d5063e00180a9031e44bc5d7418f800602a47558631086e33920b6cc2921f102a62448eab006e152c054818f04fe05b4911851502aa4c74100c8771102417c40d9063051e0b8c1ee82010222456400d805300aa477411c90c727a219620b6ceab02da02a40258bf10f82304c7289311263e21ec0ce87e124fe4cec6ee47c1831e1a4475580a90a8f2dac988418f9d5605b4054818f1e12012c5f8854b0bfe18c4244849d0cf2484472893b127ba21fc43b889b20be418c972828f033a47d43b8872707da1acc4ec879c831f151c241804b17e2063c3e0905f10ee4c423e0d2e5033a3bfc7218c992676373a0c7c04b17e2152c244867924224ec443b905f10d6418c972828f033a012c9ee84830b524fc49d084d90b32063c3e08c991c8e3c8c7878287030e14e40a7814d0e3e02f4ae6925c8f8346fc6ed418fa9f24cec7228e4f050e0bfc0c79461154e481c32c454789064c44025854b0c62122443c887710f6218482f886b0fc21244831947f25ca06a445b921105221f042a3937c8f83302460396091149151e93f913d1ba6582478740a989123aac2a380a90322356c28ad22302aa09fc2a580370d22145417683dd0ada45640888819040115b600d805300e608e2054c4830576152c318848901524c7443c887710f6218443587e1182642d479240a9815218c415d854b1aa22f0c94c93108a8f120c755816d0f82122498e81a51dfe152c2ff8489242215b40ae8d511102206c2a3456d893a39dc2b68640834b1274a2b8d4d19321274a2b84892422067c47d8d22833f122498e887710d621e4430880b22fa152c20e815d09ea2914af081a50a2217d42fb860708520004002843d287a067c44248fb9a9e23ec69947c19d5605b43e0867909124c742a58631116d1f06755816d09124c745d887c10bfe12745dd8c990162348a5d8c54b0c62122490888b790f61f8443b886b10f2218460290b51dfd1f062ff849d2c12190678780b11a9d18d645b85a1804a51c20b6c4831d5605b4242804b1142413c0ce8e532676377c64c8f268a2b09fcabf416d82da12146ce4437a62221ec3f0887710d621e4430854b008a42d401294392a6610a403584c72c3d05b6241849d02da10dca2b928a886f3aac2a5863109124c7443c887710f6218443587e1090a3f7493c8c5283f7121408b416d890a02a408bc49d01623f3a054c27f2881000e75580030152045c0fd8c6b0a96342c97f944710f221dc8be905f20c60a3c2d08cb5197e00f42c8845d086e130c28a8cb708da09f463b8c4502da4b4c66245a1a5fe32d465f854b288e21dc82f92e5033a418c43f889b0cc2012c5f88ba9191a477c5e9864118ee11b4ab68cb721f21cbc65d89e513ee27f43da8cc483f7318c685854b288e21dc82f92e5033a012c5f88c8d03f630a465c8c9918ed07ee2a5944710ee417c244947f010621e463c84f310d645f420e804b0c6a32e474593f10b4232dc4428514822f3aac08b84830bfe107424e8d5b0096152c5f881fb25fe18d4a23887720be418c972828f033a2ec45e0827f05ce0b8c35587c10f5a14d47a74bc19ed232646f64bb1a67639420fdc54b1fbe313c74d8c9920b24b1471641179d56120c08b81fb17623c825ddcc0917a6374a5d8c54b288e21dc82f92e5033a418c147866110fe226c02592ff17e232648bb8e8b0c822ec45dd8dcf04fe0b8c17383dd0d4a378c393879c977700dc99d8e4304fe2f049114bb197d64cec45241fb822e3f4464c8de1262221dc82f9063051e152c82c819d00962fc40fd803717622eec13f922316522f06b0482e704ae178c4804bbba676398a5d8c04b17e207ec24492111e3623ec72a41fb809607ec61a8e7f26224c7c43d819d0fc249fc99d8e0683f7152c0258c9926223a2c82c942710f221dc0ce81a70352218482f886b20c64fc4126913d17f24cec5f24117891210746af8c91022e07ec5d88d7f193234aa5d8c27f165234ca0fdcd511932348c0fd8d4c91f7060ca75957c83f7122420e8c912422353c143818f2c8a576c5538d33023e089c9668316822f12242a5944710f61f8443b886b10f221848be841d1922045c6a884890a96511c440881b10f61f8443b886b10f221848be841d19223264691854b17622f040c1933b033a23ec5e381730a2a44ec0fd4bb18a960114a1c93d709860444b1e8cd11a6e327c8b841178a96122408b921122e2358c64f8bc4822f045c5e48d6f008a49fcb048d28822f326408b8d211757349c2b6c187050e15b208bc0372c122f1c8d38d368153000c05481170f6712046844117800602a46608cbf000602a42448eab160e31ac08b8cc317560a0434d9205222254f494f82290b7e17a493087b3263a0b9486a887697574bfc65a41178096152c583841d17624bfc31a811705021a6c85f922d05ce00e41e489a10571045e5d58117198d) (ReplayFast.packedGroup 6 0x10fc2cc93cb051e26b40ce8189269e12747948c0904c601b408892690cb21acc3d687ab043515f699d8bee8353014c7a341a58352122424e84851e7e22242be81a50cbe510c13f92231d562ca42a5931d120221e42b8917d221e357433880cf1a9d069644481a90846014c2cf8eab034a222424e81a9090a3a9a444c49d0352121479f842300a600d42448439009615f49a788890cbe510c755854b263a413c43c887722fa443c82f9063051e09fc9118b2902aa0b9c480865b040215c457e80cf1ce12226025857d269e12140d48053091212742cf8eab0a964c74450904f284e3a2c43b819d0b32417c831828f2676393c9808e548b3f108c24e8439087915f624e81a90846014c0438439000610f60918e388353231415d8087087215f40018eab090a12242a5931d10f221dcac8917d221e21844358b550ce215e49e180cf084a00049a78e8b087a167c0d48bc30cbe309a0d4d31d10ee417c4509359284e51fc0d49055053a20bc4444b55810e10e40018eab09124c74ac88c14918b021c21c857d00063aac242849d00a6108c23284890162152c98e89c110f221dcac8917d221e218443587d90ce215e49e189c5019e109400096090d661ed421e8bc70ee21eac4e488a10b76272a3ecc489010e10e40018eab263a564424e80b108461f622bed4430afa121424e80b1118a2d5484092970ce235aa5aac49d01622f0a4ecd67525e923162be84850912012c9a78c0f2102564494b865b0ce219eca868f8f1f0e527c7c1457da886078c242842300a61274058857d1b4e2f346b48679118a18d22bec18903c6121424e8053084610e42328489083a020c609802513b21abc6dc8a7d11c651c48ef954f26f6140c12584c50a0e4c842be81fa93b3014c7be863103c6014c31a86858cf240ba0fdc02510f221dc430905f10d615fca1c842920c64e84263868480a712140298f4881eb170421c8bcf1032196c70840e78a7a3662029c087087217040019443010e10e42e0800303f6048c0c480e7006a12244ec805310ee1294251865b0cf219d429d80f51f0608841e6805588164832029c12320be21ac9729063274201d40ce828f0b3200640298055042e19649e880ea95e717fc24e80b116a9276657989d896ab359433c84a495e717fc24e89db8162355a4ecc0870872170400181fb090645b46a848078eca071c29c41fb810e10e42e08003288607ec04384390b82000c24180e7100e30747b280e70c6217044ed802500963c1c29e950d1d663a2ca0981b101ee2bcc4ec49db81ce021c21c85c10006078c28b93310a923e0c346949e900f303c0f186310cf218d479041fb890607ec40348fb978a02c460d48078bfe127477f8617816235920fdc4830bfe12740fd8bc3016230220fdc0870872170400181e301ce18c433c86350912129443c8483221e45f433c85ff031212746a88617194a21c49b28f23230a490c17d853d0c8203bc26181fa8c6b1224252887710d64df48ef887b0fc221e443080252a6a51bc07c825f100d185e0c480351aa221c40e28c9a8b73556ca8641fb8e5e384c42840e781ce07ec242903483f7021c21c85c10006510c2dc84850906039c0fd86170c6a2b447854635890a470a30bcf6b15a2360a2dcc48301ce18d424e8485186630840588ad1179d039e2dc808708721704001818901ce17fc31a849d0c2e305c0918edf0442085c29d819d20b23cfc6af461789063ca22dcc0e70bfe18d404384390b82000c24e84830b7202c48b68c348b73039c6af8f0d006a021c21c85c10006062407386350912127433c84a510ee417c43592e527e2067426c8c17024653e410b82192046006402a80eb2296521c2dc855a81cf021c21c85c10006062401a80e70cbe0244138861722624baa30bc5f30cc2185a073c635090617fc04384390b82000c24e841d18b2039c47d94a5016245b45f740e783c6039a47dcd4d29f621e4887841d18b2120c330961d11f62f0a31ac08708721704001944309062bbc24285c1093a231431a80b11e5118d62e0848515de120c46286351e1927660128045091212949ac954f26f62d5443b8c0b20b118d633c8d5f0c6a3ca2462c0870872000c0c48035093a107433089d9294a02c40488271118a316439792431cc9276620e80870872000c62c94fb10ee417c4ec8d6525ca45dc0ce92031cad2766a7d887720be21e488785f30cc221448798d7329f621dc82f90f310f22184b1e84c32872354245bc66d27f621dc82f90f30afe360a40cd2e123bd1f0620a83e913611a5669891f31b7d160e0588f2081531a549a94003800602a465e4437851253920d3c2cb2681063e7558003015212240c7804b034e2edc988931f264e509c43b887b033a3274687886b0fc24df493f84d90a2a32120d3c00301522ecc755931110ee063c00180a9034e152c43595330b0649a20d3c04b0a96122421b8bf1034e2ebc5d28c9926224164a138ba310ee06745da956d10d610f46148b96834f012c2a5848926224c7ca13887910ee21ec0ce81a70352218482f886b0fc2418c9be953324fe093426c913d1926339c63e85158a7205b60b6956c886f10dc5dc86870a8d10de3189311086e21dc675868724d1063e00180a9197e3aac9888003015231ac00180a910ee21ac0c7912922c5063e75580030152063c28a8ba91d56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c742e0867110f245f488780fb191e15e49e180cf0002349c9a782011bf903ee0c88d5109124c7443b886b0b82152c01b827f2446055421c948504023ca207ac0f501f604dc7558c8f0a3504de08b817f00d6490c07a84851f4e127407d94570906014c09b8d2f099205e4a8b41378096208467c8813206903ee67180f580d601942418053010e122424e843901ea3aac001854b022e03ec64793c300023a2c2cc87ad29b621dc9a7905f0ce217042ff8053093a12449e5828f1bc24c046ed40fb81f63bfc2449211026e0a1c8f241378bfe127432040fba9b621dc435905f0ce21704049849127964e841478599146a17fc24e93011e4503d603592430906014c2448117294a05fc28f827101ea03ec691923b10c621ec57940fb82fe147c138924300a6122407d94db0ce215e4b0388791212374207dc083026e078c244842b035103d66a885ff091212740258dd310320a3c51a8eff0cf203d421f8f0f0b821664397817926022daa07ac5131e1d01ae241806b031e03ec75580f5090a2d5207ac05303f6180c07a41fb890a38120c7c06b0906021c244843901f63aac0c7867103f658cc31a41fb81f63aac0298bba81f7488c0bf811680d701ac07d8483090a1f6479340f5890a30ca035c06b03c603ec2418053093a045ca5284851b060ecc5e788c5247222dc2bf80f51b5a1a04a868daf22f2368a035c0fb0906014c244848503f63c9c2cf923b099200ac5c993b326f6308433d806a8b3f2f8c94b8dee83f7045c24281e301f6120c02981fb1e1604dc0258cf9114a3f3a0fdc1e31c0a2f8c6f78ad103f6214207dc483010e10e407d818f1d56014c244859f0c06581c3dd8c1a81f7120c07d80530912167cb038eff0f7730e4604459f8912374cb198bd481f7120c08b94a501f61eec6a684890cf2129443c88612476354207dd4a5026e078c24480830096167c40c80fb146a10aea93923b099200ac42f937b0cc2200207dc4890096206409b81e30c6203ec21590772a1a3e0c400917910be48ec7b3442b90f2218491d8efe81f7012c0418489083a19e41498291094a21e443b887b10c2417c43587e12476025c9d093f1181203ec0118801278210ac5074819893a41cc9ac87f320be19d433c886110ee3e0c91d950d103225322cfc04b03c6014c6e78cf900a6374c2cf8bd4817b02f40a94b93987230525b5cfcb156f13bc29e91c528a125a681b9179205123166b58bcf187234ba417c82f0539214624488511c61229691d888990be4ecc400486d8fe621b42be442b84be10aa40cd1791ecd144e2448679094a21e4887804b19f2144a400d05f10d615f20fdc63103c620644e881fb0d022002428c1fb24761294251950d0a9201aa410cdef1ed648ec9d989691f0d204e2448813094a21e443096029027196c340926910be21dc400d23b1c6654348bc8e248f8306446ab43b3876635aa3ddc0531a451eb65ea8d2328ae374a34ac6710cca3e3a301c0230a9620822fac54b1d55045e08b92768a2705e4397885108ee144a215c5f51725067e84e950c822f021c21c811700063aac0298489093a4c7464c9591033e10ac301863580a6229230ac7bb090a2f8a215c27f09124c7443b886b20be152c01b85c100a610e4049904f290a1a545e8922302aa08020cfc489010e10e408b80031d564c74ac88c9900a6127421586350f5a067c30a47ad822e12740298eab193210ac3d687bba8ae121469747ad810e10e408b800300a63aac244931d2b22229231acbd728ae3492215cc9900a6058e8278db4822f045c2ff81e3091210740d4802b247613249e1885f10c64dec82f886b10f6196c33a86610cf2058ca86842b0afa09fc748840d1a76531c7628e9a8c2b014c6da4603a8ae348a300c0f90232200445790b32689167e33c86348afb4b9483193a127e20f0412680fb036a4d1c409442b893a02c469a89691cb9058e264808509ea46240b186030c0210aa08bc037022e12140c68fa71af6146a035c85f10d654cc012804510d21f8c035824b27ae12249be80f910c621ec55b89d106fe4d2208bc053093a1214058857d022e34fc9d989691d2915f602992431f4e02bc70e451b80a618520d4c0531bb10696b3f80af0a1e15247af84051f05045e91d8dbc80a70694029848309121214a218eab263a21e48be92230cbe060c7e78f0f0a9645c427a8e4680a7146c0d280530352120c77f8489090a045c6a8916d2c123aac7e792111e1d045e24293b510f61f8443c917d0912127421c84650afa152c2cf811724223c3c60482632c7a01b426181112bc21aceae88e468b3f360c90896091add15f624e8eab03123544a529609126619040b48e468a37012c0d28053006a10e424281a9269e15f428d944304fe488c3d684831d562ca40aa94db0a96413c1008e7e8a371acc33894db135a4f2c43b819d0906127428d859f1d55146e04981890246086410b8a350a3649a23d6c485034a1ace2418fce8cb3067432c81831ca519668b48e528afb06942be848328863aac02588a1033a167e827933b1c8d15f60d484850096069402984890b3e3aac2a5931d1142413c43b887b10d61f849d08483033a1274b0484391d561194793857d0f82270433889c50a361eec4d889c703d61734036459f835212140d2805309063bfc79394db10f61f8443b804b0ce2) (ReplayFast.packedGroup 6 0x3762026c18f02f6059c244935510ee21ac938887f0faa2344763887910c219949a78001261201340278b2f0b3a020420e937b274a208428184c50ae611e42fd888507761f6c408882904f60a540d987d10c7e098416b83230bad08f609c86311026151c2408439047a063c001898515f63c9211ec281032200c42c6869b2222481411e929f2d42438c11482e50b7e0ae42f4830b09be3c543834547890204e40c785471082009c04487e710f23bfc9fd81389083151c6e94813831e4d3c9aa80012625151e0c7807f2a6e19b49a0413982723d2424085469017436417645478a8e204c0aa818f1082202c60090c92b61202e2a388131082063c24e843902e210f621e8eaa8a33063c961849d0872315428c880a90830a04018818f093a10e40b88eab114a41a4acd801b108122960bb8e06908300c40c792592586196c33d954d26525b22409c18f239a05c4755480b85022a9c62a82ff0b26518423087091e75151e2a38281031e202c57d8fd0901706440c78d8500fe1b0c961865b0cf63aac9948db08a8f4734755880b0d16151a405d1cd1d5606440c786c31aa11ff60bb817102ce05ec6f78eab0cba398209cc64102711f3e80a91fb2af91eee0bb88408f3f19fc81846b3a70a02922fec1670bf918560bd8d728c07062c3fe82ff0246590a1efc17102ee059c7558e0500de39f209cc1391e410afe0bd817702ce3e8ca3e8df2849b4dfc6e9422384e63c3a0a0c0271ba504e60c7849d027202c40a08d6b0f3e219c755414182820f7c24e92550273063c01481410b8200c40408489083a163415f804b15f63ad40aa827124ba08f411183df0c06417c43587cf20c64b949d0828f049a067409c85991b76196c0a686531cc5180e0c78afb0a17217c43b861527590f7e2e0850a857f05040c782bf07be35b43dd8eab248a45b46f843df831e12241ef887d1d56180c1398f1a8c07180c88e43df8b1a063c244828907be28a421b91dd10fa3aac35992451a611ace24e915924ea048400b812b0ab6447428ac95d059226d215fc87d1d5649cc6ab40c388c255ea008c18f00520204244841d11c64dec92c8879018600420a0c2bf0a2a3aac4528f251dfe063c9da887910ee1f9c82f92e5033a05049bf8e472406374a15fc5151d5622940c782bf0f3e2d1c35984c31aee3474a9f8e988f3f063c57d8d77248a05ec730865d1bdd1ace0c78afb02aa00a424493b5110e09cc43c82711f4e21845b893b9031d0afe0c78afb0d660afc3cf8d77248a05ec731865d1be11e7e0c78489276a221c139887910c2491440546b3831e2bec2858d77248a05ec72f8ded0cbb3d7c2a7c1232ba1142e0c78eb515f600a42a78b46857f0afc32e8f830cf6142a32ec18f15f605ec7af8289248a426453387f5102637aa2e2d3b32749142e0c78afb02f63d7c922815500521224aae937b0ae2130c52a8dce857f063c57d804b09122d1c33f93b5110e4f2caae843f10fe0afc2e2889b21861a24283850b0f3e3d3228ac8a510fa3c940c7804b284e1224827854b29da22840b8887910ee22040ce865d0fce417c435881b20c64fc426c8dd30d66395c28a8f668d67063ca4d81710a960afca4186b2914b229475588b71e523d5c0c78029091223146b692450cfe4ed44438d3100fe21e4138827302aa21845b88d78918b00c424e843900a2566a405cde110163c6a45bc8b724e6356a45bc8b724e6354245bd273116e19fc6a648b7a4e6063c014848911c64dec43c84c30fce4de492288b69017048c40548b79a4654fc69948a59e4221f6361818e8d67063ca4d82731e1e050435946138d1219422bbc72d0aee184a428c2890fe920862bd84c70849205640a8ba8903314f4b604815a4e6318a405c2ff03164eec077801d098658443fe46b1aa3a117400d86b100f91ebe2ab85328f3b1174957479b8cb62c623a8c01527e5079e393879b0f3a17140f3887d0c250a5614a87510c8d1c6643593f109b2417c972819d0f5d050633f848902ce05041398a908bfb3e8c693806f1a6d06d614e88150369166e62481911b3d0ef661581911af10506471887910161f9c244841d02ce13d452292570002001421f93ab0282166c38c83bd0bf9204e9d9857127491fd634494288fb314f488d47bb8d863db23d6c4c511b90dfe3ee87e106fe492231bc55b13bd18ce0408489083a4be43f3808909fe11e431b863320c61fd4a1b464189023d2231ad05f0825146e20e851a8a9f153c160906320be21dc30ac507216d180e6cf92750b3f14f4815454f8912238c43b905f10d6418c9d082911b75147e9d195768a37207443594f08a27152c0b89574892319d42a74443838a4c62215c489004201aa100c4811e1507ee29e84ef0912009c0bb937f28aa48ac5f487e483535a14221418f800632f209bc2c5247d03d69298eab0042012c24480f501f6045c251853b231e1f9c92b916710020b2c625411790f221ec3f387e122ce0b2c8a940fbaa1a14f443b911b20be0b0483940f58042122491288e3261221dc15e8b4280d709dc881405382fe488a001c03700a6021c244849d0872120c035806501ea09fc91184850322055408b80fb02fe3aac001854b263a170443b886b1f9e323c30a948504022bf207dc06b01ea00dc13f922302aa06442418053010e122421c811723e205fc75580030a96)) (q (ReplayFast.packedGroup 6 0x12749228141016234ba0a0c18f0d860044922848901522f542bf804504e2057c2838549275a21a40a087e30b1a28a48a982cb1f05057e0c78489216e56448254141808a063c42f886910d61f8c4639153059637b2054d0ff0a0e4472026c011009a30bc0c787d711ca3f3c7b28fcd05121a042c68a291fa50136008849d0872118c0c786c31d5601340c58932809b00440c7924500fe01341448be2809b063c9bb87e710f242dc9408571002249142a4804d00fe2f8c5148be680ff063c9bb87e50fce21e43f488630fc24a04a9b8081135d01360c7924526ee1f943f388790fd2218c3f0807f250254dc0088081135e2f8433f8bd6802302a400886b1031e013400881f11e4102a60c7815f03522e54054815f02aa0504008804d29b621dc43581b3135a4e840ce859903ce3aac09190232a3201f410b9209086653f48ee82e115d1079e0c781a914da057a0d9c1a902be00440c88615031d06a60af80a90022055413e94690282315417f90e7086641ba054c15f031e02a40d4911f1c3606a60d4804b02be0044026818f0ce2536c9e5843f10f20a3c2cc87e702e23aac0d991f71bb106ce018827105c6101c1fa920d22ea5422054cf470352057c008804d031e19c49e5828f229e3aac0b580a8835300440af818f032205dc691415f8022063c244815f0352079c75590230366023454887e50cb6417c831828f233e0baa0f3c18f091206cc99b808c836706cc0f3804d0bfe4f8c0c741e7809a063c24486712a5a2a420d9c1a902be0504008827d18aa51a42c5801b20463aac0d9818f06f21f3c72841b3802209f4a34801b20463aac62a858b0096013424e867129b626b459793dd10ee06840d987190f9e39520d9c7cf1c9d06a63e0801082bf057c0f38f4682bf057c0d98eab0352079c02685ff031e4f8c04687e710f24c420f3c04d031e1224338941d152209e46e841a99d56057c0d4801104fa01340c784891bba44e43f287e720be21e48318491051e3d64a45865b187506a6026818f0ce25074054c04d29b621fc44d8879221e45f40258671087e16649e5828f2a7613644d6819d10ee4f7459780111bc2376c29c939701521d2c29d81e71bc5057e00882bb00ca2a8c0088191009a063c338941d1a4505060af849d087210f40a0818f009a00440f880030352057c0c7804d002207c42ff827d18aa51a47928229135a428c0d0957d1c8d057e0c7804d0022000c0a0815f03f606cc0bd8d4283f7057c0c7804d002207c428441b3802209f4aa6879b229d06a66a18ef50fce21e4a6d8f2482bf063c026801103e23c940c7804d002207c4338941d1ba505060c7804d002207c4804401180223c12066c17b1f25013e17f818b277500460c7804d04ee19e400884892a3e3aac091815f02ce05ec78995d11c9900460278011009a063c244815f035211742c8944d0446012c06681b3004e02243f2886b0282063c0138489009641840ce808103f613347bd87af1f05033600881a908ba1644a2684c302be063c755946b0366547403e87e927fa04443fd82ef0199088e00881a902be1e746b241b382be37a20d4c15f009a06a40c788790fce02240138dce8353536c7be415f831e013424481388283136426981a880233c840a0804b03660134018818f091200a4b028eb500d6088c0f1823d02be0044330860f11124e9211ec489009a063c014806b1b9d088e755816b1b9d05060d9804d0bfe063c0018489093a088c0a08de51ac6009c0b58eab24e60c1c4a693088283088c026818f091205040354223809a17fc0c78489093a00a4058806b1ac906ce0c781b315f63c820d9c04d031e122409c8f650912063c02681390bfe127430b41398cf209dc548404d809a3d2206bc04d027218c4018818f0006127421c81b3044611742c8944d047a4aec06b91dd27fa09c417f82fb29d203a49db92cd1cde02343f2905f1efe43cc6ce423d809a063c14a823d02ee377a14ac04d1efd08f60268139031e08f487987f30fce02240138dde847b06cc111804d0f3a3572111c223009a063c11e829502ce05ec0b88e991f4e153c7554295893a013409c86310d5e00c40c7848908720a5211ec04d0272204c7aa4223893a013409c86310d5e00c40c784890872088c11e82958cca4d3c000930904e23134880423d82ee38aa111c631031e204c6dc941d1c5506ce0268f27009a04e40c781b30ffa013409c8ad123a906ce0c7849d00fe2bec33683b2809b013409c863120d212040268281032206cc09c818f04460a5411e8323269e2cbc01f90231fd90c8e0bd8f94847b08f409c4295893a10e487d4223850206440c792c3165e204c8688155204614647f6404d890206cc09c804d031e088c14a858d086e17040c78323077705ec7af4323831e00a40408489083a19b49fc937b2aba21e426382618a061eb2111c58d086e063c24482611dfe19b41118a9084c3063c57d807f0cda21f4755916d1ac90136130804d0366063c14ac17102ce05ec7558e470a9e3c3a026c1b3031e0a54026817102ce05ec755865d1cbd01360268138852b063c0148155036604e4244866d26f65574261857114aa063c2448029171a09cc78b804d90fa0132130c13910263c94409818f15f601fc9bb866d0fce35a443c93112a1a014475591431f0908f64098fcc836708f4027c18f02ee) (q (ReplayFast.packedGroup 6 0x7d46ce81b304fa1004a8883a701521c744548350819b063c08b81770199045e09b81410912063c99c8eab008a478447280f90fca045c9fd886b09464df429d84d91b3e45042cf4137828212240c79339010210743188137085603e40b381a90132459c03584a52db6128ca86860509fe077e23c886c835312240c78141026e10ac07c817b02ce05dc99c8eab0352079c09b8141031e10ac07c815502ce05ec24493391d5605dc0d481df04fa10040e18d570cb628c20f3cd4f115239120efc003031e05042158f5f038619c478485a90f9e390a0e1c18f0282008424484a5261221ec1388dc28353373c69188271b6904de0a08489031e4ce47558021000604dc04c806b24ae128ca868549090207ea09bc1410912063c99c8eab000604dc0d482bb090203e40af817b0cb63e9c13e8401146236720d4c137018218c40a08489031e4ce47558045000606a42e085a90386059c0bd81df01ea3e9c0f381170d0254340fdc9691d19079e3e78e6083bf000c240815e83870504244818f2672008402291e111ca03e43f287e9022e21ac3f0950d26fa50dc8a980690496097c30041a9826e0504244818f26723aac0108003090206a40b38d9d0366309481741b3890222a473041a9800612040a0818f0fae40ba0afc18f0282008424488e5094a4c240aa817b10f609c46e18fa6826f0504244818f26723aac0669087162a152407a8d9d206e46c481440f58902000a066c0030902377a054c2a503860ba410e87b50d5500f605a803d04fa0bfc3e7966d0b164d9a050c2cb0582090c3f890628133063c02284890fca1fa43f3905f10d61f8443c9063286e454c25282c50b960262035c18f22ce0084022848910ee21ec82f87e120c64b948a98069057a092407b83c127060c941849351105d01360b28a90802301ac60a40038022000c0c784892672013403f815502ce033405080a904fa04dc07a85a30fba1f841bf905f10d621ec7f1950d2db615f209bc0cd015209f4050818f0006004403f816702aa013424493390c6203d42d187dd0fc2417c435887b0946543429d857d272e5b6c7eb40f5831e000c008807f02ee01346e940a98006004403f8155009a063c02580a91ec903360c78003002201fc0bb804d09124ce4755804b057e14f4a86941f10ee4ea443d40a9a92233e407a40a1831e000c008807f02aa013424493391d5607ec0d9407f831e478447280f9026e4aa2026c489031e4ce40408afb1aee02a4026905f20c601fcb0288ad08761714400407f8912063c99c815f0afe0b0403f401180060044617818f15f605ec922801117aa06a4603404d8a16063a001c0a11afe063c02682bb019a03e40bb815503be122499c8eab004201140508003044621ec0f387e1097201a413881110c3a1004b5e81bf1559088e0b381550946543429d82bf08024cac10e81b91cf1079e02680cd0912063c99c8eab057603e40bd81df0142000c43c887b0fce1f848b3827103ce0aa48a7861c81f3063c0108045010212243eb91e111ca1f943f487e710d61f8443c937d286e454c034950d04960c9407c8267103e22bc85984dd0d7213c428d85a483bf02846bf804d05020334244818f26723aac05095af2b46077c0aa817b04464d4445281fb1f2d088e0c7804d0142033424493391d5656bc0ef817702aa0c8c0fd8e0283cf055406680a1031e22942d18f9683bf063c3eb8fcc819b0284808804c814301340c781f1057602840af807f831e122403f86c30afe020427f85070a9214f49d6885f10d221ac28d87e326fa50dc1219535118e03e412593488143063c922804d03e20044066817b03be02845f181a91f4d077e0c7817b248a00445df81a9178d02860c78489009a033405482710022059c5fa815508721b0c755849d2b5e06e4ad18fb108ca02842de89c303be54340c780810912107443c887710c24eb49d286d90a06131440e81e70b3a17e20f3c18f02f600441de81a92d1d077e0c7817b248a00447d181a917bd03360c781f10022311c0c78081083a12249bb87e52a6e1f9c43c90b709f6207494084c50db2004414080cd1796568c2cd40cd902617e2026c1e7031e013406681e7031e122424e82230042478447287e50fce21e411e85ff0272253426687bd03be358c7c1933923623aaa11ec18f044612248f087e710f2128c29d87e510d650dc2cc937d09b2239432d87d703ce4ce4a8685491d560a5411e8fe51b063f5c8d88fe2852b1224435937d09b219b46b191411ecd08f6008849d087235fc9268fd51fc2110c7ef422383ce004461741e7809a063c244802903ce088c03583ba8447088c0f3804d031e1224361817b015215fc0af8f5f0596141c12191af2759088e0f3804d031e004474941e780fe05060088c0e809b00440c7804d028208f40bb817102ce3aac14a822303cd0a565ed842b1bc908f60c7804d0282088c008818f091204e460d422388563d920a0c04d0bfe00440c78489093a00a4058806b11f6491403f81a91a490136026814103660554008818f000612240b881671d56079c01081fb07be3f5c18387d883f7063c244828914ce168c3f0887b1da2128a0f3cbc911522fba0d9c18f02ee374a0a0c04d028206a60c7802902aa004424486c302ce02a4755827116e221a443187e310f6168ca868bf500de310a0a0c04d031e) (ReplayFast.packedGroup 6 0x52043e08267032e30fc34582810902570c317872324ba135432e8317033a0764ab380ff1072130c84b9227119a487c147853b0e9644fc28687f9278e319a286d13f0a1a1fe44078427278e0014630943d18bd1d2ea9b913f0ff24f1c6a8465d80721354204c317251e512c22694f908d5099e34582810cba099c0379179037a0b842c9862708121eb456284df21b21d849ba86510e4214e47d58147088a1f3c38cc17b02f23222204c1bd029a054c87c853504260bb2170c68b0f6a4a72133c65d0d160b840cd87190b26189c58587610e42099c3d6814909be436429a87c50ac5099e170819b0e321a2c3a1865d04ce1a2c170819b0e322c2c3b0889d029a072c18b862711320a04176840906661d2a3eec0312d851d2e34586b1127a250449f87871f551c66345874a85c31974133868b007202d426a82e10c7e1a2c32e8267016a00e426a82e109020a0434a85930472006c38c86fb8e0e038403a435d8df62c0447f8b3306ba2cfa38cc0b505da0b9c38c940301e211ac3dec4bb08991c663ad84091542072c02f4695816a00e430b8b0b212e03ca170c0b50502570c17042678d160a9c0e8826685c33cb4170465d8d2a473432e87bd0e311d4e8f088ef0ea61f923e8c7d125023f6c704848b210d1f6e3cd87af27d91f663e2855a8faf346c0f28fe08fa334546778aeb17791f3e5408a3b06e229ba3e0c28105d11ef634587430f6b0a04ae2862e8e331a2c34a929d0b26189c3d68719239a0a0424087b526520bb4109846b02561ef23cec53d0f391ef659b8b0d06ee2d9a3dacfa326520bb47d5889f0426150c2358b6316ce1e1c5b247af90f221dc3f3905f27a60004020808917591eb614087a3802a57aa38cc6950d160a0438c8b0b036e054487c8347113a558418b479d8a9238a468a927d1fb51e6e6b78d2724fa319232ec68b090205f432e46c382da195234ac68b0d2a066c36187430e970a0492e87188e870a042c9880a8e33466431746c38d2a066c44c8f130d630a0449482e9125a0ddc1ae8941232e24ba34acf1329021a2c1408481016a1a5402b85f90d62185c95081550c5e1c8c361848b094621e48be90888d8734146cc8ee510ce3f2a358c28105d2015c2858039016a135438384810d160a0411d86b102aa189c2b880b50d851c1ea08945f23191b0e2fc84c3212e18540a9819d0df61ae637686b90d8607f237dc3dd214a2c02361c81b227d1ae665592811d991ac605a803929d603ca34ac039016a1354789868b05021204174869505f64a3c95082e10c6b11ac31a469588d625cc4ca837706ba27248cb899e8cbb02d401c82810c2e03cc075846b2152476c226463fac364a82174c68b054e19541e682e88c6b1a2c31982a711f118ceab3861da51e113230bc0b505f64b348cc928f254218ba1bfc37f2a19185687c94cb069514de0e387650a6d184e03081368c0b1dcc7ac460188d611322fcc53d228d173e0bc93888b9704dc18a84e9181917161ec93568b7f459c92d93090fca0b143a945bd8cfe25ea2dcc7931eb10a76344855a81f7123c020802117fa14f492284a301f6507c43b863528e1046608c8803053916a64ef878713c114be29784508b4b13d458245a38ac225722cfc16920d5166e88b94448b1701045fe457f835a14f4992457d8916221a2a7ca0d2735151e4a580a28a370644782451980164182285c02f2255141ea89954689ff0fa44b844f1a48a375226ecf831f5a3dda22ed01f1f5a404a0b2ce9d08ba05947d544b98382017a248ce5f1f0a059ca0d93788913303418b445d9d3a41ac81e44438e56202221fc17b2ae910f60148b3d086719fc55c442b83663cba20ec30f09d10f7e29e84ef238e51421dec48b091e362a1ddc2a707ea0ba21d9c53f09de4e2212ac55704a90e9e2b882710da10956344919d0eb6184c12a9381055d0dfe43c917d10310c9636280be864710142ad43098d121cf451e42eb851255ba170d30d0c5d0afea9f817d240606ec57c4295805e38520f3c04b00060a5473a8c2d03ce3f0a14ac5c101260792111c5c10445099e32a823da1f253ba111cc6903ca35f2100c169192d07ee0e391a483eb14fc68141e7804223da0efd0f90ca9070e095855b138106ce0018f38835321941648b5d269a2d7a0c7c7610eb2157a0afc71b0f461d0a0a0d12b032d04dea108652822f1c347e740f98df617545b740f5807203c461189d8819b28ac51385cf145902a64b1895f0b9e2592050cce501331324641407f99fe1fd4681406b8d2a3e2a001c18f0282008400180810912107499c8eab026e02a404c807f22ce01ac9bf925702f61294251950d0c6602842a484ff019a5b6c30281de819b0334240903f00de3a7a066ce311be237f471a85951e2902a609b81410912063c99c8eab000602a421580f902aa059c0bd80cd01ea045c23681e6822f063c0a0842b1ebe58d40e140f5819a12240c78141015210ac07c817b02ce4ce475581e7026e02a40a0818f085603e40aa80cd02ce122499c8eab038619c43308da911523a6a066c18f028202a421580f902ce05dc0aa81370102348c6da8de11f6217cc2dc8dda8153000c0c7811702f6033405480f508da3c4a07ac0f50402000a07ac0cd026e03d4b00815e815303340c7811702f6059c0aa81370282122499c8eab000612742408fa702be)))) (q (q (ReplayFast.packedGroup 6 0x70c2b782490606036c3cd807301da02d405b80d50d921d8c32a83c9042e06820b2cab721121a044478d1b02ca36aa0d0c039034103b6124807300ae120406d879b05f600e40e1814d29620684091807b01da130c13482f30a3a0bd4100879b0436156c3ae87c50e460dfa179c0cd048a33f4a9b8fc4848b0914a9b86ed1fa909163768d0e83d7333c7b484911ad1068661f94b100ae01d4066906d11723df2039c0db0f36092417d8303038615bc0d0848100e602dc06a86c9042e09148ca40738492036c3cd8303029a070caf381a121d207ac2238073042e424456b8959138a26c41678f7c80e70c4c039890c83d707ac53a82fb060618bc122811115122b2c848821d15ae14ec73d8b99005205ec60c8fa1282635d2122c219042e1ee40af82f283d724f449c892714ea174449482cb1e1106860e180db0f3643a412483030ade068405a80b701aa30fc3648917127a24e449389250ec6174432a83c9126222e40f58ebc834337e40a68c3f124e24940d08a75088e24ca0d0cc3f127224f42e88af705963abc72f81a11ad1036e12482fb0902091406d928f204508061008fa0848b092417d824501660c7618b846b128d09160e1824905f6036c9478039003e0bec12283bb044e08ac32e82af0c5e195482986e30441091612280b3062e4ae42da8652848b00e426a91370cb9036e240824905f6070c2ff8631063a02cc05a80db062e30fc49a82450b6a24e449d86d922ae494218ec2fb081e4a3c01c801f04561974317861715ee0d3461f892f126222e46e3431b925a0d7c49742dd80ae00e4212424983861204204830b0f36092416e8123042e0bd61fc964b12190bceb25865485bb00e406093fd047e439c23584b915ae11343e78933139226544e289c70f0e0bca124c40906160c4c24082dd00ae0922135c92d125e250449885d90e260c6a134c79b0eca1d2a124c79b00ca00e4060823f00ea439ca5190970c2a3b0461f80cd124e24b449c831d0db60bd4135883f049220944958269079222e23cdc3d907aa195216ec039047e007416e44098902102401c83bb27e64eea1f8c3f10ea72b4c30046b182f61ac237cc7cd1ebe3eac3408543149110262408408884b02cca25811f020a043a204c039047e007411390e7212e18540a88039187e1be421284088df3041418b8425906a461a1edcd031c2e49f47e443bf82f605e4640420182f608021ddcacb077d070e0e18f3885c34a042128cfb25aa329a0fac1f519f5099e198807483870a0413381c307b6066417080d905f60ba494792a085c30b8434582810776099c1ed81990072070c17091cd050212042b782590ea6101c107928f0df11d4e140868b05d91be60788635a12e1fdc30045c98976043a25cd2ad0c010f6e3e0826707b605d424081c305c24734a40868b0972137c2e48ac1160d172623586f88973099c1a483db02ea070c2c982e1290212e420685c8897312e413383db02ea070c17094810502120452f8a63090215c48e6868b05020b94147879b0f5e1f6c247853b094a19ec7d58833243e1ccc27194588973099c1ed81750902070c2c9857105c24734a4082810d1612e486c9125060a0b94890828f043614ec23587db14c228ec1ab8a6e87b700e40e182e107b608bc14082e904b20bec947801e8973070c2b882e104ce520414084810d160f6c0ba84b9054e0fd432a90f914be3e8c3cd819f0dda39942648db68973099c17081c307b605d42c991cd29021a2c1408481069218d425c85c9913e0a04240868b0c4e172455e8a47143a28da2e4cfab14c619ec2e482e7155e193c55944b98ae2297c25c8fa28c6b099c1a482e107b60a042068a5f1f460b8420681c30ae2473413394810d160a0424084b982ea0b94147853d0fb50f6e8e6868b050212041dd803904b203ac23583bf928e46120e1c2e104ce1a2c140862f2156070c1df81990072570c1ed825909aa12e418b43db854e071c1ed44b9a30a12e21dfc1c30d160a0431782e109024a743748635077e202a1f8c75b0aae1f2a1dfc0392b86096426a865d038246ea0e1c2670d160a0431782e1239a520424081c3253a05d40cc90ab0576137c37490d9224a438489080cd05ca086c147815f077e1f5c1d981e50ea630c21d9cc851a1e0ecc67443bf83c60aec3b8846b14c229f45378a79150629fc1df83f08a1b1b24272860083871a2c14082e10776143414095c300721a2c31782e1239a12042b78259251e13549798317230a1ed408784e508d61f3ca0883030d921ccc0e147cf8dce12ea3dac68b05021eb610282ec8e874ad48538b850efe2d3a286c2810d1618bc11d86350a191ac60b48ca08c6b1a2c15386550eba4332286c4810502570c01c82e1239a096432e84d50c690336066850d0baa5982286caaf0ba22a92170c26729020a04240868b0ade1f041a4850d05c2164c35887430062015c26887ad24d608e4884833b21b201dc17292a12482583c3a547ad803a189cb0a92a48e87099c0cb8c3f0902461a358c2e10a1a099ca4081d90ae2065c61f84810d161d0c49286b1120e3e8c0d5879a85c31434170474b8ca2111429c450d84ce52043e08349032e1a2c14084810a1a09643a582810f8209648848caf251e4a8408242598072006400e80b304720bec18b84a904b11d2e32e82fb05da0cc49dd450d8072) (ReplayFast.packedGroup 6 0x16e40f04713a482007a37cc4d126823df45438a8d0ba6288a376c7930f322d7236ac4d5068f054c87c86150caa0d1c15746b780621d440efc14d02a2135487681de8ca71e6caf346178ea20532163c617058e0b1450f461794360b3c52645e18a7613722ecd0f929960d2226ecfa11f46122c25188790fce02343988cd489231c4c79a432994920ca45c5879516a5111e7d58719019a07821dbc4dd1ec50ca63c7878d0f0e2d4218acfa11ebe0b6c3408b86853b1adc7e495211c2d07867178fe12a42346a0ddcb39166e141459a416d8bb2296452e835b14b501ce0e180730d1205b4194830311b207848938a8929d2048c240846b128e461431081e30ade17fc14e821d07b20f440dd80d1088e1ac42f0429d8416156c8b492a70eca1b2406896151f063eac35883cf125624c4161892683c301cc31080730d120ca446c82fb060605b401c81c30ade0c540be84812d860a7424891dd0c0207841028411079a4694212861683c321c410f83b703c20f64329429d862a05b410982070652120406c80730d12236417d81c3053a017c2358947062e1d9406883df0c4a25ca361c7550ba617344f3466f92aa0ed44ab465d935627e41ad89b88ca7185c068d55101a24a8c4dc461787be3d644bf89510ba625e218ac1c300e61a240b6832905f6185c18a829c8c2f08645988220862b0bec181806f062a1a242b783b70973085c25c8c752c2a1b2214ec29d00e518164b3866f12c917be4938939127e25044a185d30c091786497893f12820ed449845b9958e2bc458b45b5963e2c743c58b028b672b345678ae3076a2b92297caf515ce2b8a1dbd115038e0704b0a83170d92138c6064327944a2a7454d8a9f076e0c9c52944b989c61144324853889231894039445d9d0e23cc68144479f423eac2a48408884b04ac12943f180be156a1eac6490a5d0c6e2f08940852b3eac358831a84ab0684789416d807205b402b832904aa0a5403986890652070c20a83d522d230fc49883e91d550f5646c83d107aa0fc214ac16d06520bec01c829501be4832204ca2f26962e2c3bc8b5087bf2ad465e429582da01cc344832911b2070c1ef848108120bec02b837f052a075a204c2fb007202d426a831715f257ea0b6c07302da0c5631291dc82db01cc344832911b20c0c0e184150ade0c5420483df032e0364074816d02a629d41a388590d924a9c21243df882a45a41ef440983860c5403986890652236420a83d907a20f541f8819701b2074453a85610c4210221f8c415255630fc4988939124e24fc49583e90ba60b0c75e431580e61a2419488d905f6070c20a8039062a0fc40cb80d901be05b426a815314ea0c5c8cb805f084b158c204c12b06be0eec7c143f1882a285c76083df987e24c449c8927127e0fa42e98eae862b1a2446c82fb038600e418a80d909021354ab38600862b0bec1bf8689082a0c541ef834903ae30fc0598931125e29d41ab8af687bf0bec20a8039016a135453a919902a20abc18b90f9039615841af8f830daa0eec779817b03e90eee2b085a3136a0b244bb431585f60dfc7d08fab0a920eec0eb8c3f062a24dc55d863287773e847d5854905f6105401c80b509aa054418b90f90396158494d437fa6c23ecc325956a86bf027caa8432980e60356312823a80e7035402b902300e505960d08fa480e705940398197016a03b20b2c0d500ae01cc01c816504ab037c03a416581aa05940d6c0572045059603980d5032e02d401c84d500ae1bec28540db9f423d7c7d1867f07bd035603981550182070c06a830b0f36579c06d80d901d2037c24080ed032e0bd4a5880a9035a09547ac93750e460c7c0b2874b138a1e0c4e5416583d63d3c1f38164863f26dc4dc877b137905960b28fa084ab078c3b8846b128a271c48f8329137d06b63cd830b05ea087c3ae87650ab503b63cd8153068e185206dc1c301aa1e6c185831300e600e49fe823f003a120406d82f5035a03b407882110e121c2c36e85b2835b06b4070821f08d60fc422690970f9e18541af41ad818203c41088acb138226544e289c70f260c7a06dc03901aa08fc00e8073032e1e6c06d8655079e054a06dd0f92b8103560e1807301b6035418182fb01b2037c94781ad032e09240afc15f113a056e0ad865482bf1b8c0af821e849329d431741ad82a629d471b40d5890203541dd81ad01da4fd20d6c1c30072034c03980d502fa0d2424083bb01b609246fc82af026e19540d682550ec2489c1af8533088a02a44e089c50b72271a1afc21308d606847d08f5f1f561a044e241ad898605540d640a981523d6c2ea85d113d506b66fc846b15ae09144a28e85202606b46c9434d8cfe2712124c0d509020eec9fa40db80e6092417d80d9090200e426a80da8493120406a83bb09024fd4076824885e722741578654849301cc06a8205090200e411f8337044e036a0e6ccfd08ba3f120d0cc110bde0d6c1b6899082671be47d140d5807201cc0e18197016a135406a8df9055e1b0a06ac1c3090203548c980ff047611ac099862d066a2b5c4ca89c7136207344e440d580e6065c24080b50072135407a80d501db4ff425c40d580e6065c05a803909aa03540e182af090208ec076949d119a32ca076c33701b711ac31940d580e6065c05a803909aa03d4240814500ba47640e4875280e7)) (q (ReplayFast.packedGroup 6 0x286452182cf14710bd6315807284d709ac7d08f5f17da19fc4db89a9133212444fa429d9f423d7c7d582db0d020c545c280c98ee62e2205ec0a3252a0dfa039c0c9006201cc0e180bd053a0bd4312836d0336015c18f90e109be120403a820f040608442dc436d80ae0c7c870929f09be00c403a925d06da05d42f7844686db1d24aab814c85eb08ec312829d8192015c0188481017a01cc0e1829d09be0c7c87083050d7a0bd430a80750152066c108820f20660ca406a865d0f261e244fa431f80620cb403a42f589be015c01880750152449439890330dd21be41fc86a1042a22e214ec23b04e203240188057090202f403981c300ea08fc113909307f2417405481290e623df481982f51172056c41887650256110c26e415b863e056c3ca878313f508261df8fa082b727cc3bf89f6829725c4b5d898081fb24c44a08371125103567d08f5f1f561a04069c9f513e61e2c4db40c9838601cc05e80c901a60354849862101fa322c104890311860c4c1e683c7002e056c3a8814a81fb01cc05e80d52126070c06480d303c603f40cc821104060db492e848102a643e429a80d107be25dc14e895082db268c4da835b13c503f606a81c300e602f406480d306da08ec92e84df088e05d40a68151041606f487c835f0e3205b206ac0c900e603f406a8623265d035607e81c300e602f406480d301aa0664102862508150a760cc8f8303c2098c628829c881708ec92e8c7502a5035607e81c300e602f406485e1081603542f7c4df065610441e6815a8bc3070c05e80c90796104419580d482b705d42f740fd838601cc05e80c902b6066431080fd06da08ec92e91dd0902054c26f90f901a23e0c235844f0c960f7c4b88951058625aa28ac19902aa078414e85d30fa10ece337896681fb02f40648073033218840aa81c301a6081c0a281bd0902189411d84df02da197428a80d10c92160436180fd04e60eca2c0c9710f16260228ac3df12f225442e981e082db3d7c7d582db0a2a16d20adc0c90c42070c03980bd0192034c110821702b6137c1b6925d088e05d40a886f302d9111e49889271272250449f89290f1618421b6c625019105b606881658e323eaa0adc0d50191034e20a8899033624c4493893907d2034c310894106da24b426f893f0f16174c77b40d39ebe2ffc1318ec2819302f403981c30192034c0ad8c8b0412085419882f51185056e069815b0f5e034c0e18073017a03240ad82031bf20664317848108d60594196823121621b520adc0d3038601cc05e909301521cc445c8931127a537c49f40d3838601cc05e80c901a605b40cc820502b659bc3aa415b909a18bc0ad839506560bd20adc75127fa054c30a871f078e056a0b6c0d3038601cc05e87a70c5e1204138816d230e05d4205c14d029e31d43a8416d81921e6c10684110666111c2f086a081a7070c03980bd0192034c0cc816d08161d4c867862d0e3a2a3a221d3e50d020732205c79b037a06e49ab8347913a43b432a416d80e6034c0cc81c3017a0324317848104e211ac0b284df15ae07849ba90f9133e3e944e4835b136105964a3875127fa11340b28df9068d05960dc90ed211a195207ecf5f1f06307c7bc8ccf1bda3e14011844281a7070c03980bd0192085c11084810ab637148c340c9882a22640cd88b9124e24e449e89310ba20fa475e40bd81fa00c424081650d1201cc0e183f9024202f48a5801701a502f60e180730d12059424083f90192066410882030f521ce439980bc819303f434481c300e6059424083f90ade05b439c80c9212205d445c80cd1ef905b602b868923de05b426f82490f8a44b43ae8c0d20b905b693986b702ea176445c816d1ebd0fe644c819b07f222e471e8b7487f313440d3d341126903f631885ff038601cc3b8868902ca069c341820907f2102c6fc928f01fa1e9417940fd8c6217fc3b88689034e08246458581049203f400b45818902185c2c046838c6217fc0e180730ee21a240b281a70d06066410882030f521ebe9ae87528f531a243e687c909be1d743ac875123551a0e03981650d061ce489287528d0718c42ff81c300e61dc43448165034e47bc24087a90d0611ac00c912d08991ea63e68c3d0f3233746064683841605342c0c175230d069e44c819b127232c449e89271172174460f8ebd1ef237b434187ff11a621542c041658fba059403981c30d12120431684d108d626fc4e28959034e25ca3d3d0e30ea517860548730896b307c75e81151bd905963ee848108d601cc3d381990bc2070c3d78689128e02e426f93fd02ca08141fc87a902b50596039868903861ebc2f08199128e02e426f821f096a059205cc7cd0f86081487c80b922951e9e2f080730f5e1204110821907f2102c2358633928e18ca0b2c16503423e841a68f5e8bc31a2424081c300e61ebc23589470aae18bc13887b502aa081c1099453026e17843dc84df0f4e4ff40d08d170ca91ee62358ad70f8a193c4e28f7d156226c23dac46b230e05d439881b715ae452c3d382170caa1e6c0dc82ae8f5f120444c819b230d1cc639889ec8f331f243e6875d236d1d563168a8e8ea718b411d40bd8ade1b2430a80bc8e631eec0bc8c84876f0edc66540db9f42036c12240c98e721ccc30a80c88b7301cc0cc86890386189492e815321f214d4095840907be) (q (ReplayFast.packedGroup 6 0x3f648b80fd127e249c49e85d50969037e94789470c660c5c09680de828318f42b883530ac243141d78155028203a43ce8311250207d20a2c105090a02e400a8289016e18bc2c98571090205142ae83ff051218bc2c98d66828b158444f816d01d201cc0af926c820b12140a480b9002a0a243d180b70c5e164c24083b10752064c1a08145068a37e4a2c82f3218a04142ae8fae820b37e418681370aba134426084451382272428289be8173005414487a3090a02dc0a4862f0b2615c4240835301720fcc1fe84050e0a06e486283af02aa084c07481050f3a05f20dcc89d062e06e41068d8107e106e623581b882db05b408241b989a204ac0dd8ad516d22d945b18b670eea077205cc48108d6005414483b103020ea4317859306a617fc05c905103c61f1438483191392272c4d889950dae216a05cc947002a0a241d48485016e052424090c5017219520d6d37501d102e614483a9079e0ec405c9453055d02e614483b102aa18bc2b880b8834f26d44ef878313c905f60fa92811e3d043623582a709524a3c086844c82db05944fb877713e905963c9878113f5057e4ef89e10baa25720a4c48108d6005414487a305d202dc24284fd05da15741fd84030c6604ac0a3814d0aa229da0a3d123032502e609586df065203a205bc0150172005405b8627086d02de240846b002a0a2417f8947016e2c3ca34801b089a051ca08833102060c5a0a3c015051212043179469003611342c984ba82870b2c1608952828327844ef89970b46175441e41058b52278a05bc01505fe0a241d480b703161204082862f021e251c06c94690036113408e936d0206151c2ae87cd218a537432a411d8b2600e42408485097620e2087c9470b2600e4240848505121f0412c94690036113417683fb0c660c5c08185c9107102de00a80b70173187c21b40b7816e120405c40b7802a0bfc24082890e7e189c958801d016d02e600a82ff051218bc2c980b8820b0bfc01c95d1016a0614614957d259a13542358105215218cc8dd940514410056242801481db393c6ed80af1e4501ce7798ee31c2e2db47e4401580e6187c0398593002a043c02b81c301da4364587811d0fba4174315946081db01cc00a810f038603b40a04133a1225b0a076c0570062164c939964f060a1f740768199040618ac09940ed8fba164c02b964f060a18aca3087a320ba03b40ba85d91172297c7af4141821e01cc2ca81c31132066c26888b9034d04ce3d186d480ef015c03b410f802a043c03981c30c3e015c58781ad023b00c48c98074821f005402b803100e6043c117912b00ea10bc00f410f80e6187c00a8057021e01cc08e94610266408c0cb413380ae00c428580b501da1bea08ec031045a408c0a0410f80e6187c0dc40f38f9a441c3e2401580e6187c00a40db8d7e269205cc7a3016f00e4079846b0472006c3de401580e6164c0e1801505ea02dc58780b90336066486c82050f4637e406d815281bf139408740b9802a0bd405b80d9161e01cc31f801505ea070c05b803901b22c3c37a80730b2a15bc05c40d981b21e8a05cc23901e2006c31a40b785ea00540398595038617fc05b819b0332078c3138f1301be137c05c8147158a585439087590cba0ecc08e83df02661e1c3ca89ba826726dc4d4835b13e904760cd81e30b02145205cc0b700e6037c11b81c3002a06640cd92a100ba02e40de86d48173070c03980df016e4a8402e8593060a0c2c18684df1e2600540cc86270336036c05c40e98fa20f6a05cc153040e02e4095816c81bf3c4c03981c3016e00540cc862705ea0d740a281471bf203b406dd0f905e502de00a8073016e189c07480d901be0bec03992a1251e43a43cd80ed0892065c403925f043e5164a5887630fb102de039862705ea005405b835d01b605f42ec40db85ea02dc1ae81c30072005406d8196816f0bd40e18015062a02dc2ec803901b702d40a28df90da902de0aa80730b2a070c09991ef01b6130c05b803909aa03c4108811d0f3104ce7d0803902aa01cc2c98595038657040cb879b028613540a480db0aba130c099909101e905268c190ed11990056039862705ea057c0398593002a43640e187a30292052e0a5837513360dec4b6414b925a24a41bb894082933e847af80fd113205d4398814d0cfe06f41068fa30a7a277a07ec929127a0b2c493401580e6189c0af807302960cec11b84df03860bd4135816501fa226410b8175002a05240ef426b82be01cc0a584df03860bd41ab8165862a09ac3e287591615052e0e1815f05ea01cc2ca862702963e847af81650e6219fcb5b4165929e24a20afc2f500e6070c0b2831f06b2176417d8b0f081e2a24438928f0b260d8c371834702bd0d8e58782fb251e104495080b7816e2c4ca2c435980e60c7c17a81c302ca0da4875826b06af0d5c1ac836f06c626721acc96f06b225c21abc92f12520d5c498436980e60bd40e181650bb209ac35f892f12620d6c4a0426b9f423d7c45c8bed0cfe09aa18fc2f5007201cc2ca856f0472006c31a90e6837301cc31382f5038606e418a814b86d6052c498836912590c567d08f5f1f561a04135c9b712fa0b244b141b983860bd403981650bfe1dc42ec8a5f04d505962ca8694802b164c0dc95b30c4e053487c8015003a08e426f90d926ea1f147c1816507be) (ReplayFast.packedGroup 6 0xa2409881dd0246072a0eec4a103970f6c33f903281fb01cc02b80fd2c9e157207ec0730c4e00c430f859301fa04cc3e641a985c23d8a098cb4f16360b2457040fd80e603f400a82890c4e0bdc1d4830b0c3e121486286df05e60cdc939812723f237e208ecdc91d95043e2b88cad1f9903f600a861f277901ce00a811d10a203f40e585630ade0054144811d021e01cc07e81a903a21884240885103ea08ec21b91dd09ce14ac180813109721b240ebc38b2c290746317873f11d506a614484e3086e06a20e5c01505d604762ca80fd00e6187c313811d161e07440e581dc83a3005407e83fd07fe158a08ec61f0c4e165407e8073023a072c0ee879b0eca14e20e5c5950a52138c153865528b20f3cb0a411d8c4e187c0878073002a0a2418582f703a21d6c08e95651bf20bca08ec01505120bdc0878627039601cc0e8875b0c3e03cc3d1859508d6164c84883b1061612140c9811d280a0bca0e8c1cb0ac603f2069c0d303a21e3c3ca89f883a326e43c389ba83970054313828905ee0ec407e80730612084436f833681fb043c0398015048a214413780fd05d6105c1e591a481fb09bc1228015090a01cc240828901fa18840e582af234a10dc0e883d103260eb20e5c30f06160bdc9b395730c9619249b085352aca075a07ec485021e09bc00a8289048a214405c80730ade18bc39f87370d92138c60685330f3609ac18b8437039603fc07e426b80e6005412282890c5e1cfc2b787370d92138c240826a84df00541228073090209bc0fd82eb055f4a3c153853307aa14c2153c4e7063909be00a824500e61204144856f0c5e1cfc39b86c909c63034299853703820c5c135c2f726ce1802129c9770582262a122c015090a01cc24082890b26187c313824504a62c3c1358c0d0a6614c411b87610f465164260846b09a21ef400d946881fb15440c980fc84d700540878b0f0b2601cc14484e70976138c2359459128e585418b8385068a0cc419989d90aa203f2129c10f0c4e187c00a807309020a241298c0d0a6614c43cd87611dae08de17b822f046e486a129c4e308d65164b0a871f0f921b7c5cf8f83136227141668972848b00540878073040a1d943b0945909c6303429981c1062e0ff400a8073021e08143b2876128b2138c606853303820c5c17b93950c4e0a246eb42078f1a1bb2102c61f113a14d432a930321d907d640381dd88d61872087c485021e00540ee81f50806158a0eec40103e9043e00a80730f821a2c24082890ade043c31796970e7e1cdc94786c909c61802087c01500e61f0434582890ade164c0fa83fb021e07743b086c909c62a2c32782e683bb22747968534821f01cc345801503ba1204102846b021d08162a88193230d07d634581df85120bb20eec68b051215bc0ee862f2d2e1cfc39b86c909c63034299853723a5077634582890ade164c31381dd164254a41a28ac483bb077444e85350a621e6c9de956683bb10043b2876106a21b241d684e30f5a14ca0e1c025005600a45d141bb93ca268c129890a83733e0c33f8ef71fc2323c71740b79de63a94771409f917e027c94d879713f501ce00a828900e6189c05b8399047502de00a828900e6189c39e80b90c42120424280b726ae43143cd865307ae06e492e810d0152054c0f541b9802a0a24039873d016e0ba49ab41b78cf6091205bc073002a1cf42ad80b6835349748ee84c126be113205cc8d9047502de00a80730c42121405b80b90e7a189c14481a91b6608ec1d1915d025606b63a18f8301c6289454c82cb147d06a600a80730c4e0baa0a1c14308ba3f220a1c67f048903a65bf8b89170a282459d852309c102e603986210caa227400a86270e6e1cfc240856f2d2e0a9c947850d062d01ce2408015051202e430f80e9017200540a1807307060e5c34488d90c3e02dc242828924ba05442ad83530c6210940718943121624ba039c0b9002a187c240828900e603a632491dd2ae501ce05c86890ab601ca03fd52f2a3501ce05c801505121a2c0a1868911b202dc24080df1f0601fc03983ba80ff005414480b90d12050c46c82f70c3e02dc24084850bfe01fc07440e381c63284a558dc082932c5c5a682c915bd041654b8a2514e228fc54d86111539037e43284090f6e037c0d482c926961e245b040e9a2ca088203fc65b02aa0604438835f01d201fc08288790fce051462891e10a7a34520a2c95d136a25dc4f1861113c1050e05c861f002a0a2411d407f80fe3a1c70b8c412032235c6cb4105893e12942458e29248a345206fc53f0a923dda05cc0b7002a0a2431780b905ee08bc11b80df07060e5c587928f003e04140a090a10d8a10d42ad8250821b050c4554105913a1c8486d831681bf0054144862f017208dc11782f70ae202dc2408485020a037c08681418eb21d74a2c928f003e02ec25f8488821b00541448485090202dc317857101720bdc08280df218a23641d681550ab615c4074812b0651037e44e865501be3b3c2b088d9173e3e0c1ed8ef30775037e06f94b10f89037e46c937501be055407183ad07b60f3c18b81b704de2fec5758e96820b0054144862f017208dc11782f70902043490940df8f8a06b205cc485016e052400a82890c5e12043d180b9020a2c3c0a2814107fe1d64a2c846b01bd050e0a18963057a26320bec54b0ded))))) (q (q (q (ReplayFast.packedGroup 6 0x6b62ff87ee835315e421d41a78d9a210a0c2c03104ad05e620d918882d31dc44d341498ab6069a0a3c2c5130d0516930823a828733dc0f28fbe828311944b94015836600547974137a7fa593a099c2810c5d04160e296708207335c7c892451be903f68ba959a81bf2364230909324cd02f606f80bd01fa041409983e70e5626ec4f18415042608344a0810302f605a49018c9482673dbc6648f612c164472082c1051ebd04c63a893ba820704140818209077a221c0bc8c7e820b3e447d08cd7077a221a081cdff02f23e4207ec54905b633c47f58fad1f6d03ce7888e231e0101fe67b8ab500fd037e7f78cf71f7e400c7ff857d1f0502f667a8ffb1f7a3eb47cf40bb9f3e3e8466b8fa31f2215f47af407f9fde33dc8018fff1f5610cc03f40b7939226544e589b10e1e1de479a407f82f6122c54840779392271c4e287871fde400c33f8f8280c300a4aac4015802a01842d686b50e361a1c2c6856f00ee1d6c2f492610dba4ff44b086c880ef1a1c2d690e90d6a16348e888b11d11018600a86870b1a16b435a90dd21f2481487484850ade0184123875b0ec217a493091130ea24ff422884e3211a1bfc0a984d5007206840ba81990a41018600a86870b1a16b435a90dd21f24814874856f00ee1d6403f813700c230342f4912d2226092412a407f8b5a017465284510bd21c0437e831709ca1b2203bc5ad21d21dac36286bd0b9616b48748ca527be0c3c87b4073ac9e00c4811926a80bf017405e4015802a01cc03b805f00fe21442b1803100ae0bac21b8075028604ba03fc05f002a01dc428807300ca158405b807f05d62144144823b086e02ec87182df0c5d02ee1758851051208ec21b925d11b2438c1c18397090a18bc0a8868b22161544193407f80fe0c2c189805f00ee01cc02b8031002a10dc96e407f80fe005403b885100be02dc2b0807300620a2494f805705d608ec21b925d062e121403a80ff0206114405d83a3029a154449b40bb8c5e037c3458f83028a052203fc015051201dc42880b880bf01cc0188015051201dc94f885100ae12042b791cd0c0601fc26880b9023e03cc082905d062e03f40e0805f003a02ec12081d121c60e5c25c41058eca071c08286c909c614e2082c7370686585207ec03105124a7c2b7905d062e070402f801d0176090436482170e6e075a079c3010e7e1bc206fc62f0c92102203fc0730062015c00a828900ee4a7c03f83f323cd01fe03b8015051249741758073253e037c0c0807e81bf01cc2408077002a10dc26888510256156c144823b11b20c0492e9273239a525c2b780f301be1cdc31083a30d9243a40d684c1088a0f5c56b81eb02620b1c0a080e281bf03cc039848100ee005421b88510256156c144823b11b24734a4b81e30bfe18c431780df218a19241eb80fc81bf04ac2ad88d9292e0d4c06f80e3020a0e2c0dd40f380e60054144807701e503f607e85b50b8e078207ec5b309a203f4564934116fa2dec1da8b4481fb2d345a88b4b165a174c36740f380ae00c494f91e6816f02dc779853f0a9a3b72063c2cd1f0501de2c98073002a187c31380c701fa051c46a85630eb62274099870901e6100c55080770e964acc8764133818e01cc07e80150c3e189c01881470ac6164c1ff813301e5051e02b803100f201d4134820b20ba1d2c2948c0c823f0bdc1fe8129066d03f630f801500e6031c07e811f0512015c018807900ea09a40a1812f062e089ca34414389ce506208fc01500e6031c07e803100ae189c242859309020a242b7830d0616526417b8267023d0506340900a823f0ea41d8811f0e0e0614802411f87620ea426891f9032614d4a1690ba81fb0c248e681fb040a1b7c3b0945909c63034299905d046e070418b83fd066d031e00a80fd018e0c8c2ae40c78b26031c03987090c3e03f458783dd0062189c24285710902050c08f84170f8605043ac801d044e08bca2c831709ca130426184d105ba53e40aa819d028e17e41708b271d91051e35c82e11d923f0c448922e823f050c063861f01fa2c3c03980570b26120400a82890322051c17f825928d2518418b8707023e1724ae881d8828f005403980c701fa100c09581910286164c38480310c4e187c2428481051213440fa8a15120a04bc00e822f0206051c1d7814d218a154456e8a93153e2a1450985bb1539050e00a80730c3e03f458780570512046e0749158821f094c7c140e98242005ca30905c818f187c07e8b0f0c4e12142c9857100e6015c018848100ca005414481b3061e0c64a4c82f707f60ccc1ff83fd06621584095807b018e5744b5e941103b6055426184bb212e42840878f83028603a4561410f917614bc08780c9970a03245c3410f836e0b2c0d440c782561584313861f090a15c4268810f023606e45c28b791412031c59d411b89a207749a0867d170a2b845048b3b0b9a046c5c1844516fd07768658b7c81fb01cc01886270c3e164c240801501fa1c240ee855b0aba1f1453381410eb21d74268801d044e5164948831683bb07742c980fd002a01cc384861f0c4e1f340958329090a120414481df1f0604c40fa824505fe047ca3083a9062e4314a6542458ae206e20fac7dd00e506e60dc83da83bf005430f81de83bb164c07e801500e61c2430f86270f9a04ac19484850ae212048e68f830397) (ReplayFast.packedGroup 6 0x4360018dd481fb14f42458a41004e3764091922081f719e405c40f99e723d1465e8c0f0916008429e8a4081d34b0427640e382f6516c7da40df8be630da06dc4ef02e215049d340d7891e581206ac59b2395027622d809c81a709dcad040cd80522cf2064c4530b5a4efc36940c7852e07fa05dc02d08b623f205cc55d0bf2277a023c2770cc617cc14b849b117a12dc83c864521e64b6416986430496169c02383c5246902de150923081530094aa7407f9b5241ac74d401d891a0072030cf4500c23ce203bc0031e39018603986690a861d343b880150ab601845c483dd21ca437c1944073802a3d2a030cb892c722d3a00ec549087d005e2428017003a01dc03983df090200c47a180610006522479b4073802a0acc1448f830256156c05b4017802e01dc03f801500e501fe03f907524c204da03fc0310b1a18a46d988d9015101ee95a874300f61e5c3c28b9c80f71d0c95a8b5b0efa2d5a03bc0170c5a01dc00e80150566005c2c6801521ca156c095814513be05940874077802e18b4240801d002a005c872807b00fe01da05bc25313bd01ee15980b680ef02e40ad401d8902005c03b82810b1a444400a90690b8202ec172801d201e01ec92590e11f56401c3588f43018e31c468a8bbd0afe3282063c1e5023d01ee00a8017050201dc2c680bb003a4974b5090690b821cdc600828522ba01ec0a181450bd242b42d5844516461b2203dc00300f6340a05dd6a10802101c1fa919b044e0ae4173401d80ee0a042c68015002e43940a2801c80f7079c1114077890201dc03d80170c4e4cb44748407050200543eb823b15d21ba48c8407780f60a042008017002a01dc3eb86270e6e10dc11d925d071a211c0a880e3019901fe2ad88e902c901ee00b807b002a23a4039d0e500e501ee00b801521ca0a0400e8077a0ce36ca00ec12b0ab61d0a00bc481002e50bc00a9205051609c486e807b00ee007406382b300fe02ec7a0866b1aaa263205dc68101a901dea178015240a0acc145827121ba01dc06480b79f063d0c05b80bb131a0a5c6b040c98192034c340866b1f4234047e38fad202d034eb1c89f513ee1ddc31b40c99ebe0edc06480d30cd2035639589f481a7334c7d68f8881930acc51a872b131d031e7d080bd80063c4203fcf5f076e000c7b08cc91f5a3dca03dc017002a4814159807f00f63e0a05dc66d016f347c8208db11fce03ec62d407ba43201ec558814680ff034c86f812b029101ee4db82c3131901de22d8057070e00c403d90ad0252550c82640619e863cac6d09033087a343200ecf3700063d0a00bc485090203f400b801d00c201dc03f40a9a3b6593a03fc0a9002a58e4001807f1f42059408d88e7041a080490183be815303cc05e4077802a0ccc46c889f090210442c983c70c5e09c405e807700060edc0e680a90cce19f481240a9935227d41b0899880c3005400e9639002e03f4140862f0b26227c00a82810c5e16dc2ca857100e63eac0308fef204a407c6cb8d031f921674014817b13de51cc0444061800633dc7df80611ffd01ce2ad8164803b121400b80fd00e602a4240801c80ff3e0c03f8003204a407c83d8d96803b0a0413880bd002a034c00e80031f063104812901f0e2a340a054c28104e218ac24088d9002a17fc05483d301be119405b40a9834201de7d08003017501ce00b80b905da01dc00ec0d30bfe3cdc06b8f42802f121407e8015018e58e484d80a900ae0074140964f0256156c208829d06260f1c0188075002e3cf200ec0a900ae031c84d855b0c5e00c400a963901fa01cc03a801d045e083c44180e9029a0f1c06482948153005407e80c72136036c06a80a881b758e47ac81650236239c1068bed24061cc206ac0d50502031c07e884d002a0acc84d96390b2a08cc11a908f01b611ac56c8989138a270c31d904681b70594302811b11ce085407c873103d22fb2064c31b040214745f685430cf6032206ac01501fa031c84d963901aa213415b810d1f063d7c08d80db18ea052a06ac62f0b12165400a80c7080e0fd4947846b089e4dc417340c78282031c00a80d500ca0a0415981e30256156c194898b136a25740af826c81ab1b7c46c803100ae08fc20c87030e161144360841c818f050414080150566031c06a80d301523e0c80f90471b5619b40b6c2971319035600a85ff090203543b6876706161af438240d591b205b2063c1410502005407e85ff0b2a08cc06380d503420f4c0b6c46b016d0506317859302821c0c069414185da00547c182b30219047e6c38fdb033e3a0208dc21302d903f607e83fd0512046c0eb807707e645d431780310b2a566a07ec289090a046c0eb80770c5e164c2ca85710bfe03f41858705023e034c0e58f36823f062c09196bc81fb0a2408d81d700ee00c431785950282047c07e41cb81ae0f6a0a0c2890c5e031e2c9870280ef18bc00a85b70b26165423281411392271406389b1113e58e403b8ad90c72000c80e40c78f1e031a08dc485051218bc2ca81cb07fa0fcc947812b0ab6046c0ed41cb83ae0a2431785930b2a15c4381812b0ab60ca47c181cb03b711ac4e041d7851255320e8cfe91f7206ee6478e0a82cb06ec0b289f30efa27da0ddc9e513c21dec4ef406b9f1a01aa0dcc32f1b9906de2468b8c82f302140bc40b98dbe02e20d9c021067d)) (q (ReplayFast.packedGroup 6 0x73439e8405076252c43e6404da4ea00a40268d9f091a19b40db954f04e209cc2b894291ae501360148557091e0134336829727f606dcaa791a310f209c42b8819d0fce18bc9bb85350f4a5a6a026c79f091e00a459e954f04e209cc2b8862f0e7a3ea2019c42b002e3ce40028015005e048c4eb8123018249d40198d9f091a19b49fd88790fce354428b80292a9e4f549bb857104e209cca1485fc806701bc2ab80330cda0a5c9fd8cf923463bbc43c8001033a09c43f3808902aa086c2028bed039655042b894a90c5d00ce247806f006604ac73f8a671f2e09cc02640338f3e00a424793c5167a553c43c82710ae21f9c31780890e7a56c2002cf051e72005c2438005023640dc22a805722b6077ca50814b28f200cc592801e800b3ce42438005002e035c07e8d0d24ea31ac0ef84552942015c8ad85990066342c0a580c71196079c887818125be336206bc0171e72001424380d724ea355a06bcf4d01f6456c2cc810f01ae047a0a5c5b120ba4882087c1df1bc209dc33c82971c81035e3f688d103be034e0638f4a817b54147a34005800a3ce405e8123000648847b840bd802e00147c18f39017a048c2ab818b080a086c0e3802f029207043e6873b05fe2c2205ec0051efe001400b8f3900de0d9c93a8149199a3d7c3978efd011a1fb489896b31eca057c06b8d64800b3ce400b80bd01a600140919221021d001609181e90246155c0c584050436067403792752442000c679800304ee3624001848f1c92059c5b980050a31034e79c8017017a055c81b927502ae000c091802f01a6052c66241578aae055a069ccf71b1e3efc24780d282973f4ca8289d7206502f679c80bd1f5640dc0fa8d0c817b3ce40a580bd024607a6910811a817b3ce40a58017017a336413a872f01fa49d463581df0772342a05ecf390296048c0fa92210179052e78980171e7207ec684927504e63f3c00181e902963fd20fdc017024600bc79c927504ea1cbc0fa800319ca31ac679848f13ae00da0fac2750cf205ec8a68471152107ae68481e9a05e3674247888683cf1134a3c8712829f155c0bf81bd220a053a0eec17f037a07740a640558aae00b409181890442528402a41e188b60e1c0f09474838300bc091821b03824bf4a5880ef0dc22c220f0c4e709c616ac2d8914b20e21d7a0c0c4050aae06020efc55708aa48844a381fb20b9055e2028156830306f40c0821c83bb041c29941db8af21b420abc12302ad005e0cf8485002d075e27a84ef1d05005e0cf8481002d040e0018f328137342c641853d247619b4a984017997a3ce400b809b1eca3dec5c8916d1bd1026e79c801703ae040c0018fb91e72067c00b81d70006076c001810301363fe2081c0510205076e0288ff10207116ca95409b891600a4001801522da026c33681b7138a553c138827308b615c4514810283af005c79c819f002a075c8b68f651ef600a49a0842710c621ec7be8f810a7a565a0ebcf31000611841a68ff280ff123c77040179e0a3d1479c819f002a005c03f81db1fa219b40eb41db805e048c00189d71f7101fe00a812b00fe075e2458a0b1c0101fe00a807e825719b433f8fde80ff35fc7e68fd1052e19fc53d812a802f3ce40cf8015002e075c091802f0006275c79740179e72067c00a801700fe075e04d866d091614f4a2a8dd881372e4470f407f857e00a42458a6700fe026ca5f8886839b05ec4ea41cb82f631b204dc66d091a2fb429e957480ff00a4ad880890fca1f9c43c807f2076552c6d2407f891652d403f404994e60232006c4990a8213bca1d8049111e17cc0064049835613bca1d8173111e225482f8875001a206c946947f0136149c2fb81fd00924da41e183e2833f009c782416590c2062c5b8415f9efa4d8c7c04157831608820a8ceb9183a04546f4414980063dc20a3c48b029105163978ab6808f3b1c468905f008d047e13b91f6821f000c79b40d38cf2034a01bc61b1a0d009e01380371f9e02c401b8f45023e05140a3810f2a19051e0a2811f006e046c04e8156828b3d1408f80b1006e05146ce853d2a1a21e44308c470afe4c94a1c8e8d033a480c38641459e8a047c0588037004e051c08d809d1b3a490c7d3853d091613bc81794b50b9e21dc2cf81451c39052e02b936308b6462c268870d2c02273a0a3cf45023e02c401b8027023636740a3809d205d051e24594b510f221dc430923b1a12387480d8145857e3a3208fc037201902e605d93631b0900de01b80271e4100de79c867901723ce47a2867928a221e443080370a7a02c46ab8c0f264a15fc91d819d1c9a480c6ec40379e723d1433c84ef0a7a047c058841b004e051407d803726c615744898adb1e9500de02b86790a7a00dc20d848b028e1574489851f02960a1c58d86090c162e045c38b2b0ad25944b36414b89163afc7d28d730293544c9e141478cf209d43978b410c363b9a0a2c48b248603ec04e8f1304ea1cbc30d8f4682874c2c449923a828319cc2bc89e913ea4684595413780063382095c2bf1c8d047e01384868237000c7fa410f90ee417c7748c472a163672013c0271e910436010858a81f7000c79740f9822a3752013c4831e7203ec7a28f39004e03e207ec00319e5009e65e80fd0a7a09dc24593b110f21f9c0468a41004e04340918003292a059c72495d11e21) (q (ReplayFast.packedGroup 6 0x5cc087800c800f303c79084831e4201ac01e80fb00de127407d803d003e19040038eaa803f4544ada830f0c6253249b0805d2b5a00ec00f8df9033a01fc06b8f44803f0174a02845108a64dc420c86c7017e10c400f407fa2a256d4a64805d2b5a00ec6fc819d091a13643d9848120523a3470e853d09f100ee186830f00ba062c17c9185007603bc21694048077461401d912d09d2007c26582fb282101be04b849d000e37e40ce807f00ba18c48a895b5299256b4203834901ae3e8c28e806f033202ba06bc66128a221fc43b88d110ea208c26c810c80df45440378fa280ff3c4c03f8ca8812f025c2408eb1091a4ce46604097a9920174ad683492b6a101c04b817503323c4c057c931125e0c3c1ab835506b624b44a082fd14ea0a041928746812f18c4ada8f1300df0494a64805d2b5a0d24203830f26c2454417d8337261e068436e874523421d1c38093710d8a2bfa01ec483007a19040378cbc807b00f43208cbd091a198401085131d5500f632080e3197a19841a9848d007a129443c87e7258e4dfc06b8d32807b008433081e3091a010401e8f472db60fbca36846910f221dc14c829b04ca1f9c82f92c7012e03dc26b403d8082008404086610be617fc20081e3091a18c429e88f70a3e5144a2a8a4f2aea21e443b827102aa443c82f9161012e0a3c14c829b033a06bc0578771007a15dca36846904ca044461d821b0f56107c2108321109624443a786ba807b377401e8e50815f145c24e86ab0ab602ba071c0e301f504160e280a300324bb48ec91ab21f21b14082406b9e9601aca4080fa821f1c9c33a8ab6821b122c29e852480d73c846ab806b1e95038e2c3859108a654e413e846d0476477409a844d0dde3b6a035c06b093a030e00a8f4880d701ac43781e301863d1c07180fa81870084020848f2db619c41f780c310ee51c482f825d04ca025c0d881af1059030e0108041091e5b6c33883ef10f221dc23494710fce417c12e92c7012e0f0407b81b4815f14f448a851e80d7120c03580af018604342409034821b123c99c849d002a3422035c4831aae01ac775848f2672342a035cd57091e120c001806b1d5617d407e8021021a4cd40b887e5099a55d482f865b22c20a3c7f8919d1ff101ae2418d5700d632f4406810f1dce038e348845301c5043e0108041091e5b6c33883ef28da21dc234826504ba417c04b83c101ee0462035c003021e3aac0358cf2821f008c247810f02ee4dfc03584cd0fce21e4b6d8ee720ca3bb2087cca90046152c08a941281c716b42c885ea81af353c01e8d22819b2f7475540c7802a3a32061ceeb093a005477440af9b3e127400a8d9c813717cc27a848d288e2b6c43c88770842107c8be91eb0a2242e43968725109d022e7948089802a3f3a03fc5f30cc24532037c0210cc2215c789406b8a9604548de83dd26fe1f9c43c87e520be123c88c948b051e485a026c04d0009013e8a6847701c500160028f04808f122c03f403384e611ca00ec0c71fa10016790801d24c600742428d571e420074215802d2912001432d8f39003a10ac02b90232486123c252816110f2443c6ef8dd12cd2377200ec01d1e6200cc00e92751e72001432d916d19ca000c7dd8dff0916282a019c01d0162005493a8f390066344c8b6809b1a0900ce00e8f311e72001432d8003003a02c400a927510ba00cc8b686991c16000c26494551df215247ff4033803a3ce4061800309e10076790801d1979005e13b801701150076860801d0316048c017804f05fe03bc58486eb0ea1007679c806b003a011c07e401d800a00cc0358699024600bc79c865b000600544eb801d1ff101ae65e80050cb63ce40198015297e4f543f38879019a366c9aa8d9e803b15240018029003a03cc527401d800635c400e8d8c806700cc0238f390006001432d8f9b023603f40bd872f00d500ce05780050d5e3ce432d8065006602247d3403383d61cbc0378033102901be0bd806e815f238478c8cc081133e94a828cd880df1cbc035803318d501ae01494330271011e017812313ad005e3f680470fc900167828017002a001403092751e720acc6ab868102da3d2a02ac4c91bb1005e00b804da3da10aa00bcf05002e001479c877124861d143408abf13e9005e00b8f04806f15e42ef40179e923c8465e8f39002e0012019c48f006d005e0148a4a800b00142418f39000a005c2428f8324861d1481b8679200227d200bc005090a00cc002801700aa49d40268d7f1a7634ac057850f080a35ca026c55702fe06f49ed814e806700140168033291201340198005002e01549a084d11e72273c035863102be19c47bf404d9e423ce400b800500aa155c026867f0d09013626889df139e1c3428284c91c36490c0a040339e72001400b80550aae077403780331eca123ca4f804d1efe396c6f485f302f101be24780031f7201bc33c811a80df000c252887910c248ec705404d9be2069473140339ec239646f380af0a1e10147af40059e9a001424080331e72001400a801724ea05240448ccd1f023df4332935510f21f9c4308d65009a4d049d6937f1bc9013603793c510f21f9c7b293791cb500ce0028481197a005c0028f390856022400a8033009902262ab81e0809b49d40268d510256155c9e288790fce3f4414b8cf91dde0004138808902aa) (ReplayFast.packedGroup 6 0x393201ac9d1287219e4013c70d008e3ba48278e8c8023002401980430022009c01a4041801200cc65e8041091e009405b85be8023002401980110cf200d6020935903c6168412f829113a239a424784a510ee417c8e780f70105004602180031fea009400480330b7a010c8178043002200940048033206a2744a1c84290db216f4020848f0b5a00d42d08e69094a096c43b925120be270c4f793d3239e179c14980f7034e27c201ac65b0d0240dc3ad915480670024021849d0576276a013c2bb093a196c0134011981e0044021849d00120aec058806f004a1234336937b27f621ec3f0887910c2443c84a803309864b7c2648bab006a060c08280b5053e024401f8a7480df127415d80b1212a3672019c025091a19b49bd90950066106c62c84c91a4100ce012848d0cda4dec26193fb10f2443c84a841b18b24b7cb1e8d368023010c03780331766010c03780330052123402180108067009484a93fb10f21f9c336848d26f600cc24e82bb016231aca1a870c80674fec43c910f0066106c24e82bb0162009484a87e700fe19b4246937b098655f2019d095093a0aec058866d091a00cc63792df18c901fe03f94351146478203fcc6f18b2317a019c0332b41010e0218c0e80e747fc0fc4043a41e002402180730006127400a8ff680e7000c15d8025091a19b49fd81b701524dec43c857109861f9c8f0815500e629542784073810e03ca021c009008601cc03f40b7804a123c05b93c50b4221dc15e8d90816f0b04165858522c101fe24e801500fe3aac4338d9e80ff127400a80c504e2031c01280b70a92502443c816500fd031ea5e80c5a48a06cc6cf4073804a123433693fb212a06dc054937b10f209cc2b887e723c2055478984c3248a29546954043808601ca05bc49d002a043c03f4043891a010c99c8eaa80e71274039404383c612740049361051e0094211848d0cda4fec054937b10f221fc43d87e71d8e23443ea87e123c202dc2e082632352337c40282d7008603142cc86472cee175a05bc0810db2106c130407fa48a387a037c009181d01ae01a818302120242030ceb9191e37a201bc75b0d1a1942004cf0500c22bbc00180610012001c035948100de17d401b827f28823cca037c27f28f501ae0308009000e01bc03f806b0cbe488c0c380d7018e02dc6fc853d033a3a3c26d8e1e81af009420d848d18b2198409d937a80d7001c030800900de01fc911827f00d63d2a05bcef1191e389a035c0250006106c2468c590cc253ec054937b10f215c4264917d23ba028c0ce806b030602dc7558e0d287637d205bc0d71c3101ae05180031c76151c2a5810b00d6075c8b88e6680ff01bc0308009000e02dc141865f25d201fc0638df91d1e06748dc8e1e818f000c7558c8f1c1d02de063922304fe065405b8f4a818f000ca7f81cf1bf206ec755407f891a198405485712d2e01fa05bc48d0cc202a42b895c300ff4774977406f80c2490c0038061001201bca5292232886055403f853d09de54349c4887922fa14443978dd080ff108c08c406fa94a000c211841b093a4544231806f1fee134462c813b137d01be8a180132ae20a940e28189193602da004c0091aad00de012803680130024030800700de01fc24e8015004a108c13f8a11022e109a03fd443008e127400a80c7209e3ba2037c00700120184086806f04fe01fc6e48a11287101be003848f004a4f0c030806f04fe284491d8ddc80df0104012827f248628440378428823303b47d1410da886011c086406f8ae21a44ab0823b05ce4384147940d0c1e4d62023c48f004a4cec0ce9407239e04443f992f719a10026030800700de04646af8485008e046c08f8d231aba009420d8c590cc253ec9bd8879098645f4b1e80091a7a38eca1d8d36801353ec440881b10f61f8443c8861098621dc2f9841b0306041466880092452044495e84fb0a0645a49648d46823f011c08d94431a55046e01284c924764dec431866110f654346d141199b3e121408c848d023e046c3308d2f0ffe352a08dc0250235047e6ce827f006a123420d8c590cc202a42b895c3134234ec478933a82331214a218025091a046408dd17b26f504663308d9c820b00d4a80407f991e3762037c00700c201fc03795f110c621eca768eaa80df001c030807f00de1214082410d9c9a413c75541059dd2413c32c931e80df01bc7a5408386ca53ca03fcaef00de09fca218a112476387a037c48f0106009420d866129f657749bd80a910f2140488781a92d65018624e800700c232f400a8d40806f19c401b4061821a04140038cbd0232018475585f502e24cd42a7933925021fac32d846f0ae241f42888723026501860018f2f00fe3d2c24693391d56000c797869b091a12748a895b500c25584138911d0a7614f40378f5280ff108c24e807e823340d424693391dd2000c7fa915129925a0443c87e7258e3a32086c10d1e95043e5339038821b12340828007004a106c65e808103ca4d5433295410ae615ec43c95a126f61f9c9bb817b098a140c23c85fb04f621244154105a10a001a03fd15100fd038e91e8eca815f04546ec40978916366203fc46b2b6a45cca02830f061a4992037c40d0d4a01748a895b52b5a1c043b7406bab4e208a01ec7e710f253ea01dd5290209001e0038f04803f127432d819e801b)))) (q (q (ReplayFast.packedGroup 6 0x1f4397837d03de18640278001274101fe0258495185206740b89060809305c4024407d82de1ca203bc5672a0d01be4a48f4680db3c846ec924500c101ae1f2872f06f9018646080068077048c01d40578d820892029c02124ae472c72b403780a60132016c02522fe1f8c8b3802d26ee4a141388155006e373a029c69708ae010cb5a908a809b1a3c2d68613296d011e0cb8c3f1261010e347804280831a4c020404388ae16b42258bd9096501063ad85530a6a12cc44e921f08b2194408593e0807b05c4554403b88be01f201bc1112d7900d67e0803a806701940a8402d9dfa459a015c279011d009e23e8014803f11fc00340018002170a00ec0011ec500460008fc8801b000478f400980023d02003c0011e71000e7ba8001893a000400a80031e9500162c6890e8007000c023802900121234002866d0a250016002851b000d002624e8007000a064401940059aae000c02388671d56000c24e8001002a0044003800520d2002400e90c080130004008849d000e00141408009002a41a4247801d00fe128c43c87e70499002634f93288007483c000cf49000e000404e8047093a000c0038f3f00123622000c00d0002011ca828007093a3cfc0048d9a801b00040238007093a3cfc00481f11ac90026000848f008e581400380fb013a3d1a000c007197a0004016948901f500060138001008e32f4004801f001a12740038f3f1e8e051ca27887910c24f3401580351a9e58246914035a89e21e48be943a804f00040238cbd001201da006cf4f000e127479f8009004e007c6ac848f2c0e00347d196091bb50036247806d10f2443c8be857924221274003804d02fa033a004c007093a3cfc01a80372446409c006803d008638fc004865f00d6413c7364009801a001c91180431c7e409c01e8dfb00120102021d027001a4b5c01e40418a8a12740d592e2807b00f4020400da04e001c911827f06a6050c006806b1d5e24042b885071ab50106761865f1b9500f60038ec31a9214f415191f11c7500366e5800d1a5900de01a8007093a3cfc01e80370122197c75181471a9d00de9118155006d00f6048806b1d5a393c8278d58806b001c016818d006a00f4911944302aa01046fd84ef0a7a4e22020c1431bb900f601a8007005a063491181551e2600de3388144806b001c016818d00a6510c7d1801101d900760088007093a21ca004d1f103b1000601e849d000200240588007003a00d407d805726c6116c22785991aae19e4247948b10fe23440694035807a3c1200ec03d00ed002624e8007009a0044037800900a2010c33c8eab000600d401680bb259645ac739819d02ba01d489981112365002624e8007009a01bc28b801100c200dc755804100ae4d8c22d844f0b32007405c848d2422511c43b8011000e176c0048d38803b004424793b110fe234400e4037800e027401b4061893a001c026806f0022000c7b0805726c6116c2278f6d0b32511c43f88d11d75000601e804700ee32f424e80b100c23d1c2a58679226621e48be910f2c3221849e680011aae323c82788a1033a376499d968280c33df42a5849d000e01343388579226621e48be910f019e3d7cb04806080ef12740198006807b32f4023800704fe488c016803d010a020c003809d1d56004424e800303a100f6003827f007a024432f8b2900ee3c4a048c00703223aac0488c8f1e2647c40b18d2a81231cbc2a593991bb1020e32f8b290105021613f9223005a06340299443030a021400d91dd0472163c2f1880a810b593403a81210422083c10182e30a6a14cc9208f5c810706140ca890101b2178c17682e7079215b48ac80dd25420384113870680ff00447684077800e004424e827f24460d4c0c2846100ae456401e802d032a240455580d901ba03842b594610e0e165c59586bd069e0d741fb83cb079a158c29a403d800e09fc911802d002212740c69443030a118402b91592c9a08441078203007a5a8c9ce82e280df00448af406d8ce21292023c0111e41010e0088f648083004403b403d844e54f419d9460806f004409b403580223392019c04d1d55009e24e8007009a3ab2008c0031e5e47b4003400982ba0022003c007181d002624685f3010a026c0d191e8800f00240038003006a009c00880372922354a013c0350012001c013803304c6004413b942524b60a3c01f80a4802300d400880fc806b010401e8009000e00dc0138679006a09dc38b9491012d01060048007007a00dc13180270cf200d413b91cb20921c5ca4880d50fd20f74237853b0fc201b40888041043e08840ce81bd02aa2c1469d40418a96351201ec0370012001c0138679006a09dc3ab40338066040a01bc0331e8d00d60088cbc806700440198cbc8023120c008403381f6009c00480070022114c01a80332a7203248e587e710f219e4a288f50806700d40198009000e009c8e587e710f2129c3f2905f2416039a01ac009000e00cc0138011006a161c22995390b22472c3f2905f04ee008433c8f4b0b5a1b4c01b848f149e473c29d819d0a6a1d848fd84d30bd900de2d68a4b006e368201ac009000e009c8e587e520be482c6ab403380223ff40138009000e3d2c01e91ca804f3d2424080119e4200266078033008600240088041006a2744a1c802700fe011c037407f9cd202bc6e4406f819a) (q (ReplayFast.packedGroup 6 0x4b6044863c82574e1c000412581123e0a091d24f00010486044934082030404000411fa2e6000208dd295000104669768000822f5194000410fa5660002086d4050001042e95c80008163000404480b0821302240e941079cd60002082d1450001040ea33800081fb0224a4e40fba6ca000207ccdf9000103de7d9800081e73ec400040ed81121ab2073c0891efd03860448f7a81bb02247b240db81120ac206cc2ad0001035e155800081ab022420a40d38112105a067c0890519000e044800280a3014400040a7814e0002051c0a3000102960528000819b073c000405d80ba0002064c08904c63c12063ce911dda0e246864047811210547cc80468183000404480c0818b0cd4445403f807e0002061c001011208fc9fe82270d6503064d091dd0d6502ee5fb80b9011200cc7a388db017502fe08a80db1c3102ee07c8ed4817349ec6544099800242f4052409781123c12007d05b001e563a049c9370126245a04ac329040e02543c8878916ad02561038b590f2e2e6a022c045088102260448006812707dc498408988fa3d2423d90d680b3000402c81c90145007629f8ee480370074009801a80b7248c48e82cf123101365008a0503de280a00dcbf30001004e000801d039e004401380072596024c044801308f611fc026830700b630a409684d1003624849a0809904ee1c3202dcf19035a3302026c001000e11fc04480130126009c00e8011009a519420a828d09fd0136000800708fe009c00e8011009a0a3401b8fb0809b0004008801d004e001c96580930112004c23f801b025a246a00dcc0f0066300c054871124f5004e000805b055a073c04a804d020e054c009946506961b1497684ea802700040088095010e016c0268107236a066c0e78153071e4bb4ac092b90026006ca46404d8002021c0038027003a073c008924f0a7212ac8ec8fb1106201344b94095800e0044476405b8002073c053404d9dd23a84651401d800e000404d805900b6017400980190322073c008809508fe029c84f82a9009a1a9c23d801d2466452466d81b9250e4db495680f4809b00040e780a70552026c00c815300b2017423d95cb009a0f4cb3980010136016402e81cf014e0aa405c84eb0d8e11ecae5847d0d82165c00c91b502a602541a583850726597c04b87690e0612bc4649375206502e600081cf249e14e42a9808c81375604000401d800206440e780110032017423186a7229212ac00e40899f82000203fd60d2a6901c613b86ca80d31164607405780424ccc0b89502807f4a54038403b994a00e401d936510e20a348c282fb2c5900ee43893651f66026a00ec1cf047a48da00aceab0023000400392ed0aaa454400a8011038a14d400e8532806b106c3f488630fca0084040849313ba109a00ed201011900560e28557000e0a84976943122960874a509185002a11fc35484fd0076066200ad571038a0a841588011805a450c02c805b00ba00fc009801924ea071401391b1002200542aa80b92ae24d942999303106e1d84327847f006a0d4400e887100fe044447a80570386026421388690fc601a45d4405791ea3374a0090af282e0664233805706620cb40aa83a9074e17a203fc219043e59ac1fe9020803b0054ab885552286071423f828f2362009c01f930524ea30bc1838ce51e5600747b286771f9d007677f802122ce1fb43f48ec70fc20b548e08068802346c4013914300b201749829275038a29a42aa80b1002243d423190970112007403f853927ce1c9c5bb864d2ae102e60e288372d1902de36e8740802b4c1400a858281533884776409da6ee233c66f409b87fa062c8c2809b0ab2088204dc3fd0316461417c81bf01de013c84b80a527ce533204bd1d907a648da04ac1d52b6d024e0e78ba6811b1da40ea808c8123526c83f9506811f13bca47406580ca04b2046c3d7014d022e5199082810b425c95687f70be1020e877959880ff19dc335808a801f003c23a813c800300046ab407d8d821d4418180be80df2594164897e809f006400980ea8047008c027401784ee005a036c457243901ae35187010be1013e08a80ca8003007c000404d8aa61aa42594001800232f200bc08d20ae4eba000c007242a001c23e8d41000e11f4025800100963c147a48029002d012e90a8006809311f4003404388f63f42020c00708fa3d22000c42300023d2a01dd57122860a9400c8034806f0e3c8ec8192805b11ec003402b927a0e944fa40018002030c23e8f490003024c0368001000e00ec01b802d208600aa016c001000e01b401d904300c202540608093183a00dc7be9083005a21a201dc0410002001c01d8049008600aa020c001000e018401d804900863aac02087111e9901260308029007650d43f282bb000e0004049804d1d5600ac7a2845925b500ee03081f11e0900ae0378c0e80033c840158f2f0076018400081e300da030424a804904ee295c3f28c0f20be491c2098a9480770184000800700da0124a82803b1e8d01260308001012a3c12015c0271e91000600080611e5e3aac01583791ced00ae01492891c9900060138f491d563cbc0308f2100da02d4014807f000209dc52b80490fda0674429956d029a0ce40aa806b1e250006036802900fe012c24a8f1302de09e401590610fda1f940ce885320be21acab690730672) (ReplayFast.packedGroup 6 0x1b6c03382f104b620ea01dc02f005612f40018de2805f000c017403780063f4a017c47b1fa500ae7558001800e11ec000402780063bb200ec1db1e8d006600c80068007001c001801988fa04e2001c00708f6000c000c0011e41003600f80ce8007001c23f800d0ee2000c00c855f003a025c01389b4803b153400e40278ee204ec1f38ebe8033006c3b88097008e0052001c00d00060d4c0158019022e00bc04b8027006e00541f68cbd295e00ec498839f132500ee006809707da26dc0718f47107a26e42f389b0806f025c01b83ed002900de00389bb0f1a26d425589b0804f00ac003847b0ee20e941d08037221a41d4077804f061a425c01380b6806f1dc4003802b006e027c257815a806f0e9423e871b0e821b9c3728896805f0464003877100a204a4051811b007600dc2968127095a025401782b4806f04a408c8037005f00bc08540378ee2001c01d802f006e0d7c0219374807700bc01d80b8808712c403c4037800e00bc23d8771074a0e8401b80430956049a021c0070ee201ec31180ed00775aa409340378dba44345844019805600643b8855f000e11ec04f807d0dba44349309075074a0e4418780ef009e04f41b984ce803300ac00380190ee2157c23d80b1218a034c037918100760e7c01c80370ed6425c078810123ae4dac05380c10c9a025201bc3d901b2029a015c04300be00dc0c9805900b600ac04b406f80a204a408d806e80b704bc032830b00de04a2015c04300be00dc0c9839f02aa0354003877108fa02c42af808d01764ff4052811b0c9a00ac02d867717ee01ba05dd2b70dbe1794259408d81ee025427b864d020e029a02fc0d50086001c3b8808d0abe02c4862847d075608c4115926105ee0254482805f0d1e12b403a80bb123d03560218771074a034c046c0f30aa20232069d45d0b8a029a046c00708f61344498893502420fb408e4043800e11ec268877100860e941d0808d0abe03cc6ec855127de24c44a187b10efe24fa046c00708f61dc40468121023a0fb404f8931136a44340f9891c811b001c23d84d113a626cc3c289cc80871dc4021855f00fb01f44de89bb0eee26d203ec07d13fa1e444f2407d8ef21e144f14043806e03cc2a8894312621de44a0400d80061dc407e813301aa003409a839d0662010c03e8019277501f6003847b09a21dc42af825080871dc400380030086003419980d5073a03f407988e700fa11fc2a8407d8ee2000c07e8007001a0cc40798133026a04dc23d80ef00722c2407586eb00f9010e0068331026604d407e847b01f603cc23f804309a237642a893ee808711ec02780ef014a028c84b908d0a5a02349c9864f0966010c0698131007245bc68c40fb81aa0e7407e847b0abe428484b825081731c2c19a807480df001c3b8855f016251743b5864d0d7a12cc04a96a90e05000e003806f1306000c4b887830f0a25f40a78976800701bc4c18003000e1dc4006833312e625fc3bd877d12fa12c44bb406f800e01bc4be84ad12e501be003847d00de25c43ca878f12fe02e44c0406f8006001c096897f12e61e4c25589768007001c23d877100220004001814b1306431405880fb028211f49ab898102d20ff41d48971065e1e2c037414b829a052c4bb414d800e05344be814f896225ca0a6c7750ef61e0c4c0897f29b225c20a5c0070002004423d853f1f9500de0088036805726dc015879113bd052613b8f02815302a4a9a8ff8827f056409f4103849e44ac87e40d3806201d203bc001000d003609980d2800311f47a481030bfe11fc65e800d1e8e051404b91cb0fd2218c014847b084e10a42618571000201da081cdd908fe32f404b82772a4100362ff847b0af2040c2ff800c820711fc65e813924de040a05ec1112c41003600f800d012e02f465e400d801a04e4036814500c23d2c04b91670fda44c43f28081083600442f993af2c9200d47f84103828200c408180748217042c072c0e500e904e6003847f0271051e0148f9c827332f409c8277012d04e607394a7197903fe04b827722ce1fa43f082431fed036e77d80891db1034607f80748187016407b8316813304a406d803100f201a40a28331066a0c34028847b018622e404c81390d2632f47a3860d0ae2434c06894c2818711ec26881211269030619a832f01e101de01c8077018208ac06140db861a0c2c06d414580625aa403c412980a20292093c02f00f301e4607407580ea303a081c129181d03960938c0e805f00bc60740318062303a028c051181d0006000800680af05c402b408595da0212023c1e3008d00de01b819a812305c4048409d813a025a071d049012d022e0458096803302d400c40998bba026206eccdf012d02e63d08c7280db0224036407980a201e203ac05100e9010e02e84508013010c00440b397ee02e413b88df01c501de01c80c1047e0bfc0674057a66a1fac83e87e50102015c03b94f681630394a6880a68007037423d80028113115c0814027804e050a01dc2ff07550036058800c80330064059813c80030004044803a811b0234000406d811201b4000414381121acc00040e981d2000201bc0370001014e0448052807b022401e407380e60002019c08900650506438800080bf017c000413d8a8e000209dc08907d104e60448d10826f0224535413581120e52099c8b30001))) (q (ReplayFast.packedGroup 6 0x2e002811a801300140514007800604a2002c0510007001404b804100c2472c3f4800b00ee001c3f080090005002e0048036800f025c020806104ee00242ff800720021d140068980800f002417f8007006e001404b804100c209dc00480770042010a003c00900c20bfc00280410bfe001a004c00900c2009404b4009803e32f4015804b0012025c02091cb0fd2218c3f0800f002254d405782ff001500460028f2e801f01042ff800d02e2001404b804123961fac83e87e504ee02043e9800f012250ec30394f71f35003e04b804123961fa443187ed10a609dc7d181470e5e0bbc0454009808217fc004801f197a00ac0f1809704ee004c007800d15ed003e01f80090eb60044019800f021e14d2008c5af01ae195a007c03f0e0255e2004c00f003e32f400280970082472c3f280810022002403e808f00dd004604b804104ee106c87f926f098a004400280970082472c3f280811fee59247f8401180ee004477580572055004604b804123961fb489885f3006a4eba007c005012e010428b8011003e00cc0138123197a02048e58277295e1f9400a802904b6097c016800f21fe49bc2ba8f2f0102025c02091cb0fca00b43f5907d0fd21f8482d953502265964442888d0e4a13cc023884b002e07b4747833d027d00b6002804100ca00245c7807c804f136400a802709b2003e002809700824b3c65e8dd9239609dc0b890ff001e1fb43f487d30986131c26288530fc215c4014802d0a0a005c7fb807f05de0bfc0458fa8805b025c02091cb0fd641f43f2886b0aca05c4023884523fa22d4aca85a68053001404b804123961fb4763827701fe198c026400f800a025c02091cb0fca21ac00794771e5d009e65e8005012e01048e580091c9601f2007c005008a3fda002c097008200a40388089003e003c65e82771dd60014013400f80e2007c01d8011013a0224014805d08720104042802d00ee04ac07c806d0072014c031819d0be6125c3f28167001d00b60208cbd00f6028404091cb0836037a014c0410052205c3f391cb00c100a600c80710076047c2d8810d011200a40f18041003e01848e581710fda3b1c02f8073051e0444082819d011a02bc033803f14fa2c44043802d073604241e5832b01e9019e02091cb0fda44c4033806b006d01c6012806080d743fc28293ae805300a4020866301123d2a014c0290081009602080a51e8d001602085f30cc600ec08f85b1021a00fc8e580710f7e1fb42b887231d8e017c147806b020a559c1ec83cb000a1f22003c025000d016e02d8006800b001c00291c8814b00140a44003800602a2050c0070006036a04cc099000d027e0a2800680d301a4003409da82a001a042c003205900b6016808480d701ac0034053805a014a044c089000d01ce0028072813700b428440958d26001a049c02d09a1023600281fc811700141c04087800a2d22041c00512e101f60168fb880f700b40018ed280df00b47e5406d805a000c7f34067800640e2032c02d1ced018e001802d1d0100de016803680bf001416a4055800a0b42026c00505b1010e0018ed8807f1a8c003403b88ae001a01cc02d000633ba019c553000d00be0168fce800b001400340298ce63d1a002c0050066025a002c01f000a32f200ec051023600ba002c00508fa0bfc01c802b03c60074028812901ca046c014802f8186013a014c17100a2028c0ce803901ca04e423d8029023200fc05587510ae21b445b98e768053014405181e30075007690a802b000a0bfc0148139004205c4797813900da03e400e8f47033a03240174021a7aa1fa443187e1004254d421380bd24dd00ce01583e51e2500bea9b84c32afa1694746402980461cf400283dd05122944754869d28510096017800300524ccc0b887e9206e3fe43f088632506002c0a28f468047000c7a6400b804210a4a9a80bd084d001600f8023001611ec01581e307ba134403280050aa637640578cbd02d6009402689ff019a064a012c05524290016011847b09a2485400580430d46007c65e800500aa00ac0f1802500662fdc13b80be804b00ac0f18065140e0094015939b02e2020c3f48dd901c21f843fd80cb059e4b9a002d2150086002c015809707ca376425e80051f45010e0219214808f1c946ca40439e8e007c01580230016025c1f2804724f6017c34e802501ba1f7c43092cf085231ec2b8804280bf49ec04592cf190d011e0118097003e00ac23d81e3008e05c4059809c808f00ac011809707ca002c0b8869d013a4a042b881151bee010e39e8a648047007c23e8022807b1cec378402388f6134401581e30046010c0188129001604e4027869300be011c01e8063139e0b3c4ad406382e2028202fc00b0d2611ec26880590056078c1ee819b00b625d44be8121059e254202dc0f70d2600c41d2807500f212ac3cc404f80a2050c0818074808f11ec26889350242002c1ee86931171010e0188051014600ee068813c80470144005847b0056078c1ee847f0aa6026c0c985510126134487e8935024222e4349814280170184001802b007640b4043800b00a2028c04d819d1bb2000c0f180c68017000c017802b024a4e6c3f487fb0fc205c401483e107ca0fac6ec84c9022a002c01182c925cd002e001812527361fa43fd87e102e200a426490f1022a008c031800b015a) (q (ReplayFast.packedGroup 3 0x8c008800300c200c40058019001201d41988005009e026c04c819b00b6020a004c007001a000c000801c800b0014004800d000e000c00080190062002c08180c51116229c196804f0026020c001800f001a007c02480070046000411480950016024c018807900d203a4a15822d019e00f439a86c90f8a063c3e34013800e001400480030002003403080310206222c1968019273e08fa005c00b002200340038003006202d4072909e80230164006400f80360036001809f009201840068f47001e3a34073802f02ce4ddc94087ed1d8e04e402f85d100a9003e024813900c2012c03b8579295e1b42006c28f000d) (ReplayFast.packedGroup 0 0x1c00f800d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37092 : (runProg 6 (evenMask 217) (s37092,get4 s37092 0) p37092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h46 h72 h82 h84 h85 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have good : Claims4 f s37092 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,Z7791,(R u1 Z3 1)⟩,⟨(R Z803 u8 8),Z4928,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1646,Z6789,Z1646,Z1646⟩,⟨Z2754,(R (R Z7250 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3696,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u82 Z1134 82),(R Z5155 u36 36),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u102 (R u101 Z1937 101) 102),Z6909,(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,⟨Z2879,Z7361,Z2879,Z2879⟩⟩,⟨⟨(R u91 Z546 91),Z3880,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u82 Z1351 82),Z5452,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u46 Z2335 46),Z7014,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3096,(R (R Z7569 u21 21) u85 85),Z3096,Z3096⟩⟩,⟨⟨Z700,(R (R Z4811 u8 8) u72 72),Z700,Z700⟩,⟨Z1526,Z5839,Z1526,Z1526⟩,⟨(R Z2564 u18 18),Z7133,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3272,(R (R Z7671 u44 44) u108 108),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3509,Z7815,(R u1 Z36 1)⟩,⟨(R Z829 u72 72),(R (R Z5078 u36 36) u84 84),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6826,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u102 Z2793 102),(R (R Z7277 u44 44) u108 108),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3762,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1180,Z5178,Z1180,Z1180⟩,⟨(R (R Z2032 u36 36) u38 38),Z6931,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2901,(R (R Z7411 u21 21) u85 85),Z2901,Z2901⟩⟩,⟨⟨Z596,(R (R Z4742 u8 8) u72 72),Z596,Z596⟩,⟨(R u27 Z1399 27),Z5493,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2398,Z7037,Z2398,Z2398⟩,⟨(R (R Z3155 u109 109) u117 117),(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z726,(R (R Z4840 u8 8) u72 72),Z726,Z726⟩,⟨Z1544,Z6713,Z1544,Z1544⟩,⟨Z2606,(R (R Z7157 u44 44) u108 108),Z2606,Z2606⟩,⟨Z3291,(R (R Z7705 u44 44) u108 108),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3570,Z7848,(R u1 Z89 1)⟩,⟨(R u82 Z934 82),Z5096,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R Z1789 u36 36),Z6862,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2824,Z7306,Z2824,Z2824⟩⟩,⟨⟨Z459,Z3813,Z459,Z459⟩,⟨Z1205,(R Z5273 u36 36),Z1205,Z1205⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z6968 u21 21) u85 85),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2933 121),Z7439,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z643,(R (R Z4766 u8 8) u72 72),Z643,Z643⟩,⟨Z1476,(R Z5667 u36 36),Z1476,Z1476⟩,⟨(R u46 Z2439 46),(R (R Z7069 u21 21) u85 85),(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨(R Z3205 u110 110),(R (R Z7610 u21 21) u85 85),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z757,(R (R (R Z4861 u8 8) u36 36) u72 72),Z757,Z757⟩,⟨(R u27 Z1570 27),Z6732,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2647,Z7187,Z2647,Z2647⟩,⟨Z3310,(R (R Z7741 u44 44) u108 108),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1007,(R Z5128 u36 36),Z1007,Z1007⟩,⟨(R Z1865 u108 108),Z6886,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2862,Z7340,Z2862,Z2862⟩⟩,⟨⟨Z498,Z3840,Z498,Z498⟩,⟨Z1242,(R Z5399 u84 84),Z1242,Z1242⟩,⟨(R (R Z2195 u44 44) u59 59),Z6992,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u121 Z2975 121),Z7465,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z677,(R (R (R Z4794 u8 8) u72 72) u84 84),Z677,Z677⟩,⟨Z1507,Z5752,Z1507,Z1507⟩,⟨(R Z2485 u110 110),(R (R Z7106 u21 21) u85 85),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3251,Z7643,Z3251,Z3251⟩⟩,⟨⟨Z776,(R (R Z4886 u8 8) u72 72),Z776,Z776⟩,⟨Z1614,Z6760,Z1614,Z1614⟩,⟨Z2684,(R (R Z7225 u21 21) u85 85),Z2684,Z2684⟩,⟨Z3353,Z7765,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3441,(R (R Z7798 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z809,Z5038,Z809,Z809⟩,⟨Z1650,(R (R Z6808 u21 21) u85 85),Z1650,Z1650⟩,⟨Z2760,Z7256,Z2760,Z2760⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3721,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u82 Z1139 82),Z5160,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u37 Z1959 37),Z6916,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2887,(R (R Z7378 u44 44) u108 108),Z2887,Z2887⟩⟩,⟨⟨(R u91 Z555 91),Z3885,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5462,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u46 Z2345 46),(R (R Z7019 u44 44) u108 108),(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R (R Z3102 u108 108) u123 123),(R (R Z7574 u21 21) u85 85),(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z708,(R (R (R Z4816 u8 8) u36 36) u72 72),Z708,Z708⟩,⟨Z1531,Z5849,Z1531,Z1531⟩,⟨(R u82 Z2574 82),(R (R Z7138 u44 44) u108 108),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3276,Z7680,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3527,(R (R Z7824 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z5083 u84 84),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6835,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2797,Z7286,Z2797,Z2797⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3778,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1184,Z5182,Z1184,Z1184⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z6939 u44 44) u108 108),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2905,(R (R Z7415 u21 21) u85 85),Z2905,Z2905⟩⟩,⟨⟨Z608,(R (R Z4753 u8 8) u72 72),Z608,Z608⟩,⟨(R u27 Z1404 27),Z5507,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2414,Z7043,Z2414,Z2414⟩,⟨Z3173,(R (R Z7595 u21 21) u85 85),Z3173,Z3173⟩⟩,⟨⟨Z732,(R (R Z4845 u8 8) u72 72),Z732,Z732⟩,⟨Z1548,(R (R Z6718 u21 21) u85 85),Z1548,Z1548⟩,⟨Z2621,Z7168,Z2621,Z2621⟩,⟨Z3297,(R (R Z7716 u44 44) u108 108),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3577,Z7852,(R u1 Z100 1)⟩,⟨(R u27 Z941 27),Z5101,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1811,(R (R Z6867 u44 44) u108 108),Z1811,Z1811⟩,⟨Z2837,(R (R Z7323 u21 21) u85 85),Z2837,Z2837⟩⟩,⟨⟨Z480,Z3818,Z480,Z480⟩,⟨Z1212,(R Z5333 u84 84),Z1212,Z1212⟩,⟨(R u46 Z2135 46),Z6973,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7445,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z656,(R (R Z4776 u8 8) u72 72),Z656,Z656⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z5713 u36 36),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u46 Z2449 46),Z7078,(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨(R Z3210 u110 110),(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z761,(R (R (R Z4866 u8 8) u36 36) u72 72),Z761,Z761⟩,⟨(R u91 Z1584 91),Z6738,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2652,(R (R Z7195 u44 44) u108 108),Z2652,Z2652⟩,⟨Z3314,Z7747,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3641,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1012 u18 18),Z5135,(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R Z1869 u108 108),Z6893,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2867,(R (R Z7346 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨Z504,Z3859,Z504,Z504⟩,⟨(R Z1251 u72 72),(R Z5403 u84 84),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2219 u108 108) u123 123),Z6997,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u121 Z2979 121),(R (R Z7471 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u46 Z681 46),(R (R (R Z4798 u8 8) u72 72) u84 84),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1511,(R Z5773 u36 36),Z1511,Z1511⟩,⟨(R u121 Z2516 121),Z7114,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3259 u123 123),Z7648,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z781,(R (R Z4890 u8 8) u72 72),Z781,Z781⟩,⟨Z1622,Z6764,Z1622,Z1622⟩,⟨(R Z2695 u84 84),(R (R Z7231 u44 44) u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3375,(R (R Z7769 u44 44) u108 108),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,(R (R Z7802 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z816,Z5065,Z816,Z816⟩,⟨Z1654,(R (R Z6813 u21 21) u85 85),Z1654,Z1654⟩,⟨Z2771,(R (R Z7265 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3743,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1154,Z5164,Z1154,Z1154⟩,⟨(R u37 Z1969 37),Z6921,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2892,(R (R Z7382 u44 44) u108 108),Z2892,Z2892⟩⟩,⟨⟨Z565,Z4551,Z565,Z565⟩,⟨(R u91 Z1387 91),(R Z5469 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z7028,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R u57 Z3110 57),(R (R Z7579 u21 21) u85 85),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z718,(R (R Z4826 u8 8) u72 72),Z718,Z718⟩,⟨Z1535,Z5853,Z1535,Z1535⟩,⟨(R u82 Z2583 82),(R (R Z7145 u44 44) u108 108),(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3280,Z7688,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3542,(R (R Z7828 u44 44) u108 108),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z926 82),(R Z5087 u84 84),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u102 Z1751 102),Z6844,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2806,Z7290,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z417 1),Z3786,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1196 u85 85),Z5188,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2054,Z6944,Z2054,Z2054⟩,⟨Z2909,(R (R Z7420 u21 21) u85 85),Z2909,Z2909⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4757 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1426 91),Z5596,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2429 u103 103) u109 109),Z7051,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3180,(R (R Z7600 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z744,(R (R (R Z4849 u8 8) u36 36) u72 72),Z744,Z744⟩,⟨Z1552,Z6723,Z1552,Z1552⟩,⟨Z2630,Z7172,Z2630,Z2630⟩,⟨Z3302,Z7729,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3602,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z977 91),Z5106,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6877,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R (R Z2853 u103 103) u117 117),(R (R Z7328 u21 21) u85 85),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨Z485,Z3824,Z485,Z485⟩,⟨(R Z1222 u8 8),(R Z5370 u84 84),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2165 u108 108) u110 110),Z6979,(R (R Z2165 u108 108) u110 110),(R (R Z2165 u108 108) u110 110)⟩,⟨(R u57 Z2950 57),Z7451,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R (R Z4784 u8 8) u72 72) u84 84),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R (R Z1499 u85 85) u89 89),Z5735,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R Z2460 u44 44),(R (R Z7097 u21 21) u85 85),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3231,(R (R Z7625 u21 21) u85 85),Z3231,Z3231⟩⟩,⟨⟨Z766,(R (R Z4874 u8 8) u72 72),Z766,Z766⟩,⟨(R u91 Z1591 91),Z6748,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2660,(R (R Z7216 u21 21) u85 85),Z2660,Z2660⟩,⟨Z3319,(R (R Z7752 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z176,Z3649,Z176,Z176⟩,⟨Z1095,Z5141,Z1095,Z1095⟩,⟨(R u37 Z1880 37),Z6900,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2871,Z7351,Z2871,Z2871⟩⟩,⟨⟨Z509,Z3863,Z509,Z509⟩,⟨(R (R Z1329 u18 18) u25 25),(R Z5409 u84 84),(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z7001,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨Z2998,Z7481,Z2998,Z2998⟩⟩,⟨⟨(R u46 Z686 46),(R (R Z4802 u8 8) u72 72),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1515,(R Z5779 u36 36),Z1515,Z1515⟩,⟨Z2541,Z7119,Z2541,Z2541⟩,⟨Z3264,(R (R Z7653 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z789,(R (R Z4895 u8 8) u72 72),Z789,Z789⟩,⟨Z1631,Z6770,Z1631,Z1631⟩,⟨(R Z2699 u84 84),Z7236,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3382,(R (R Z7777 u44 44) u108 108),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3472,Z7811,(R u65 Z25 65)⟩,⟨(R Z825 u72 72),(R Z5073 u84 84),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1658,(R (R Z6817 u21 21) u85 85),Z1658,Z1658⟩,⟨(R Z2778 u38 38),(R (R Z7273 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z323 u8 8),Z3752,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1167,Z5174,Z1167,Z1167⟩,⟨(R u37 Z1973 37),(R (R Z6925 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2896,Z7392,Z2896,Z2896⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4735 u8 8) u72 72) u84 84),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1394,Z5489,Z1394,Z1394⟩,⟨Z2383,Z7032,Z2383,Z2383⟩,⟨(R u57 Z3123 57),(R (R Z7585 u21 21) u85 85),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4834 u8 8) u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1539,Z5863,Z1539,Z1539⟩,⟨Z2594,(R (R Z7153 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3284,Z7696,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3551,(R (R Z7832 u44 44) u108 108),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R u82 Z930 82) u84 84),Z5091,(R (R u82 Z930 82) u84 84),(R (R u82 Z930 82) u84 84)⟩,⟨Z1765,Z6851,Z1765,Z1765⟩,⟨Z2811,Z7296,Z2811,Z2811⟩⟩,⟨⟨(R u65 Z443 65),Z3799,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1200 u85 85),Z5192,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u57 Z2076 57),(R (R Z6961 u21 21) u85 85),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2926 57),(R (R Z7427 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z619,(R (R Z4762 u8 8) u72 72),Z619,Z619⟩,⟨Z1447,(R Z5615 u36 36),Z1447,Z1447⟩,⟨(R (R Z2434 u103 103) u109 109),Z7058,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨Z3195,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z752,(R (R Z4856 u8 8) u72 72),Z752,Z752⟩,⟨(R u27 Z1560 27),Z6728,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2642 u123 123),Z7178,(R Z2642 u123 123),(R Z2642 u123 123)⟩,⟨Z3306,(R (R Z7734 u44 44) u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3616,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z985 u84 84),Z5115,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1851,Z6882,Z1851,Z1851⟩,⟨(R (R Z2858 u103 103) u117 117),Z7334,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨Z491,Z3833,Z491,Z491⟩,⟨(R Z1227 u8 8),(R (R Z5377 u36 36) u84 84),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2170,(R (R Z6985 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u57 Z2954 57),Z7460,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z673,(R (R (R (R Z4789 u8 8) u36 36) u72 72) u84 84),Z673,Z673⟩,⟨Z1503,Z5748,Z1503,Z1503⟩,⟨Z2481,(R (R Z7102 u21 21) u85 85),Z2481,Z2481⟩,⟨Z3239,(R (R Z7629 u21 21) u85 85),Z3239,Z3239⟩⟩,⟨⟨Z772,(R (R Z4882 u8 8) u72 72),Z772,Z772⟩,⟨(R u91 Z1598 91),Z6753,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2674,(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),Z2674,Z2674⟩,⟨Z3339,Z7761,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3690,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1115,(R Z5151 u36 36),Z1115,Z1115⟩,⟨(R (R u37 Z1888 37) u38 38),Z6905,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2875,Z7357,Z2875,Z2875⟩⟩,⟨⟨(R u27 Z522 27),Z3873,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1345,Z5431,Z1345,Z1345⟩,⟨(R u37 Z2291 37),(R (R Z7009 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3076 u44 44) u59 59),Z7487,(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨(R u46 Z690 46),(R (R Z4807 u8 8) u72 72),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1519,Z5798,Z1519,Z1519⟩,⟨Z2553,Z7126,Z2553,Z2553⟩,⟨Z3268,Z7663,Z3268,Z3268⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4901 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1642,Z6777,Z1642,Z1642⟩,⟨(R u37 Z2712 37),Z7243,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3390,(R (R Z7781 u44 44) u108 108),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3434,Z7793,(R u1 Z4 1)⟩,⟨Z804,Z5003,Z804,Z804⟩,⟨Z1647,Z6790,Z1647,Z1647⟩,⟨Z2755,Z7253,Z2755,Z2755⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3716,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1135,(R Z5156 u36 36),Z1135,Z1135⟩,⟨(R u102 (R u101 Z1938 101) 102),(R (R Z6910 u44 44) u108 108),(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,⟨Z2881,Z7365,Z2881,Z2881⟩⟩,⟨⟨(R u91 Z548 91),Z3881,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u82 Z1353 82),Z5457,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u46 Z2336 46),Z7015,(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨(R (R Z3099 u108 108) u123 123),(R (R Z7570 u21 21) u85 85),(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z702,(R (R Z4812 u8 8) u72 72),Z702,Z702⟩,⟨Z1527,Z5843,Z1527,Z1527⟩,⟨(R Z2565 u18 18),Z7134,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3273,(R (R Z7672 u44 44) u108 108),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3510,Z7816,(R u1 Z37 1)⟩,⟨Z830,(R Z5079 u84 84),Z830,Z830⟩,⟨Z1712,Z6829,Z1712,Z1712⟩,⟨Z2794,Z7283,Z2794,Z2794⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3763,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1181,Z5179,Z1181,Z1181⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6933 u21 21) u85 85),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2902,(R (R Z7412 u21 21) u85 85),Z2902,Z2902⟩⟩,⟨⟨Z602,(R (R Z4747 u8 8) u72 72),Z602,Z602⟩,⟨(R u27 Z1401 27),Z5503,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2401,(R (R Z7040 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3158,(R (R Z7592 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z727,(R (R Z4842 u8 8) u72 72),Z727,Z727⟩,⟨Z1545,Z6714,Z1545,Z1545⟩,⟨Z2613,Z7164,Z2613,Z2613⟩,⟨Z3293,(R (R Z7713 u44 44) u108 108),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,Z7849,(R u1 Z90 1)⟩,⟨(R (R u82 Z935 82) u84 84),Z5098,(R (R u82 Z935 82) u84 84),(R (R u82 Z935 82) u84 84)⟩,⟨Z1791,(R (R Z6864 u44 44) u108 108),Z1791,Z1791⟩,⟨Z2829,(R (R Z7320 u21 21) u85 85),Z2829,Z2829⟩⟩,⟨⟨Z466,Z3814,Z466,Z466⟩,⟨Z1206,Z5294,Z1206,Z1206⟩,⟨Z2117,(R (R Z6969 u21 21) u85 85),Z2117,Z2117⟩,⟨(R u121 Z2939 121),Z7440,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z645,(R (R Z4767 u8 8) u72 72),Z645,Z645⟩,⟨Z1477,(R Z5668 u36 36),Z1477,Z1477⟩,⟨Z2443,Z7071,Z2443,Z2443⟩,⟨(R Z3207 u110 110),(R (R Z7611 u21 21) u85 85),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z758,(R (R (R Z4863 u8 8) u36 36) u72 72),Z758,Z758⟩,⟨(R u27 Z1571 27),(R (R Z6735 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2648,(R (R Z7189 u21 21) u85 85),Z2648,Z2648⟩,⟨Z3311,Z7743,Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z139,Z3635,Z139,Z139⟩,⟨Z1008,Z5129,Z1008,Z1008⟩,⟨(R Z1866 u108 108),(R (R Z6888 u21 21) u85 85),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2863,Z7341,Z2863,Z2863⟩⟩,⟨⟨Z499,Z3841,Z499,Z499⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5400 u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2207,Z6993,Z2207,Z2207⟩,⟨(R u121 Z2976 121),Z7467,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u46 Z678 46),(R (R (R Z4795 u8 8) u72 72) u84 84),(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1508,(R Z5770 u36 36),Z1508,Z1508⟩,⟨(R (R Z2487 u108 108) u110 110),Z7108,(R (R Z2487 u108 108) u110 110),(R (R Z2487 u108 108) u110 110)⟩,⟨Z3252,Z7644,Z3252,Z3252⟩⟩,⟨⟨Z777,(R (R Z4887 u8 8) u72 72),Z777,Z777⟩,⟨Z1618,Z6761,Z1618,Z1618⟩,⟨Z2685,(R (R Z7226 u21 21) u85 85),Z2685,Z2685⟩,⟨Z3359,Z7766,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3443,(R (R Z7799 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z810,Z5058,Z810,Z810⟩,⟨Z1651,(R (R Z6809 u21 21) u85 85),Z1651,Z1651⟩,⟨Z2762,(R (R Z7258 u44 44) u108 108),Z2762,Z2762⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3722,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u82 Z1140 82),Z5161,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u37 Z1960 37),Z6917,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2889,(R (R Z7379 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨(R u91 Z557 91),Z3886,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),Z5463,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 Z2348 46),(R (R Z7020 u44 44) u108 108),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R (R Z3103 u108 108) u123 123),(R (R Z7575 u21 21) u85 85),(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z709,(R (R Z4819 u8 8) u72 72),Z709,Z709⟩,⟨Z1532,Z5850,Z1532,Z1532⟩,⟨(R u82 Z2577 82),Z7140,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3277,Z7682,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3530,(R (R Z7825 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u82 Z914 82),(R Z5084 u84 84),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R Z1737 u38 38),Z6837,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2798 102),Z7287,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z406,Z3780,Z406,Z406⟩,⟨Z1193,Z5183,Z1193,Z1193⟩,⟨(R u102 Z2048 102),Z6941,(R u102 Z2048 102),(R u102 Z2048 102)⟩,⟨Z2906,(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),Z2906,Z2906⟩⟩,⟨⟨Z612,(R (R Z4754 u8 8) u72 72),Z612,Z612⟩,⟨(R u91 Z1421 91),Z5508,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2415,(R (R Z7046 u44 44) u108 108),Z2415,Z2415⟩,⟨(R u46 Z3174 46),(R (R Z7596 u21 21) u85 85),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z733,(R (R Z4846 u8 8) u72 72),Z733,Z733⟩,⟨Z1549,Z6719,Z1549,Z1549⟩,⟨Z2623,Z7169,Z2623,Z2623⟩,⟨Z3298,(R (R Z7717 u44 44) u108 108),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z945 27),Z5103,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z6868 u44 44) u108 108),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2839,(R (R Z7324 u21 21) u85 85),Z2839,Z2839⟩⟩,⟨⟨Z481,Z3820,Z481,Z481⟩,⟨Z1214,(R (R Z5353 u36 36) u84 84),Z1214,Z1214⟩,⟨Z2152,Z6974,Z2152,Z2152⟩,⟨(R u57 Z2947 57),(R (R Z7446 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4777 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5718,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u46 Z2450 46),Z7079,(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨Z3211,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z763,(R (R (R Z4867 u8 8) u36 36) u72 72),Z763,Z763⟩,⟨(R u91 Z1585 91),(R (R Z6741 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2654,Z7198,Z2654,Z2654⟩,⟨Z3315,(R (R Z7749 u44 44) u108 108),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3642,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1013 u18 18),Z5136,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R Z1870 u108 108),(R (R Z6894 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2868,Z7348,Z2868,Z2868⟩⟩,⟨⟨Z506,Z3860,Z506,Z506⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5404 u84 84),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R (R Z2220 u108 108) u123 123),Z6998,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u121 Z2980 121),(R (R Z7472 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z682,(R (R Z4799 u8 8) u72 72),Z682,Z682⟩,⟨Z1512,(R Z5774 u36 36),Z1512,Z1512⟩,⟨(R u121 Z2523 121),Z7115,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3260 u123 123),Z7649,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z783,(R (R Z4891 u8 8) u72 72),Z783,Z783⟩,⟨Z1623,(R (R Z6766 u21 21) u85 85),Z1623,Z1623⟩,⟨(R Z2696 u84 84),Z7233,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3376,Z7771,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,Z7808,(R u65 Z19 65)⟩,⟨Z819,Z5066,Z819,Z819⟩,⟨Z1655,(R (R Z6814 u21 21) u85 85),Z1655,Z1655⟩,⟨(R Z2774 u38 38),Z7268,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z300,Z3746,Z300,Z300⟩,⟨Z1156,Z5165,Z1156,Z1156⟩,⟨(R u37 Z1970 37),Z6922,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2893,Z7388,Z2893,Z2893⟩⟩,⟨⟨Z570,Z4657,Z570,Z570⟩,⟨(R u91 Z1388 91),Z5481,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z7029,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R u57 Z3112 57),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4827 u8 8) u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1536,Z5854,Z1536,Z1536⟩,⟨(R u82 Z2585 82),Z7148,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3281,(R (R Z7690 u44 44) u108 108),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3545,(R (R Z7829 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u82 Z927 82),Z5088,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1752,Z6845,Z1752,Z1752⟩,⟨Z2807,Z7291,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z434 65),Z3787,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1197 u85 85),Z5189,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2062 u72 72) u103 103),Z6945,(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨Z2911,(R (R Z7421 u21 21) u85 85),Z2911,Z2911⟩⟩,⟨⟨(R Z616 u108 108),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1427 91),Z5606,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2430 u103 103) u109 109),(R (R Z7055 u21 21) u85 85),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3186,(R (R Z7601 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨Z745,(R (R Z4850 u8 8) u72 72),Z745,Z745⟩,⟨Z1553,(R (R Z6724 u44 44) u108 108),Z1553,Z1553⟩,⟨Z2632,Z7173,Z2632,Z2632⟩,⟨Z3303,Z7730,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3603,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z979 91),Z5108,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1847,Z6878,Z1847,Z1847⟩,⟨(R (R Z2855 u103 103) u117 117),(R (R Z7329 u21 21) u85 85),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨Z486,Z3828,Z486,Z486⟩,⟨(R Z1224 u8 8),(R Z5372 u84 84),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2166 u108 108) u110 110),Z6980,(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,⟨(R u57 Z2951 57),Z7452,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R (R Z4785 u8 8) u72 72) u84 84),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1500,Z5736,Z1500,Z1500⟩,⟨Z2469,(R (R Z7098 u21 21) u85 85),Z2469,Z2469⟩,⟨(R Z3233 u59 59),(R (R Z7626 u21 21) u85 85),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z768,(R (R Z4875 u8 8) u72 72),Z768,Z768⟩,⟨(R u91 Z1592 91),Z6749,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2662,(R (R Z7217 u21 21) u85 85),Z2662,Z2662⟩,⟨Z3322,(R (R Z7753 u44 44) u108 108),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z182,Z3661,Z182,Z182⟩,⟨Z1109,Z5146,Z1109,Z1109⟩,⟨(R u37 Z1881 37),Z6901,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2872,Z7353,Z2872,Z2872⟩⟩,⟨⟨Z510,Z3864,Z510,Z510⟩,⟨(R Z1330 u25 25),(R Z5412 u84 84),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R (R Z7002 u44 44) u108 108),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R (R Z3073 u44 44) u59 59),Z7482,(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩,⟨⟨(R u46 Z687 46),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1516,(R Z5780 u36 36),Z1516,Z1516⟩,⟨Z2544,(R (R Z7121 u44 44) u108 108),Z2544,Z2544⟩,⟨Z3265,Z7655,Z3265,Z3265⟩⟩,⟨⟨Z790,(R (R Z4898 u8 8) u72 72),Z790,Z790⟩,⟨Z1635,Z6771,Z1635,Z1635⟩,⟨(R u37 Z2703 37),Z7238,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3384,(R (R Z7778 u44 44) u108 108),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3475,Z7812,(R u65 Z26 65)⟩,⟨Z826,(R Z5074 u84 84),Z826,Z826⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6819,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2779 u38 38),(R (R Z7274 u44 44) u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z324 u8 8),Z3756,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1168,Z5175,Z1168,Z1168⟩,⟨(R u37 Z1974 37),Z6927,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2898,Z7393,Z2898,Z2898⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4736 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1395 27),Z5490,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2388,Z7033,Z2388,Z2388⟩,⟨(R u121 Z3132 121),(R (R Z7586 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z4836 u8 8) u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1540,Z5869,Z1540,Z1540⟩,⟨Z2597,(R (R Z7154 u44 44) u108 108),Z2597,Z2597⟩,⟨Z3285,(R (R Z7698 u44 44) u108 108),Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,Z7844,(R u65 Z70 65)⟩,⟨(R (R u82 Z931 82) u84 84),(R Z5092 u36 36),(R (R u82 Z931 82) u84 84),(R (R u82 Z931 82) u84 84)⟩,⟨(R Z1786 u36 36),(R (R Z6856 u44 44) u108 108),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2813,(R (R Z7300 u44 44) u108 108),Z2813,Z2813⟩⟩,⟨⟨(R u65 Z447 65),Z3809,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1201,Z5214,Z1201,Z1201⟩,⟨(R u121 Z2093 121),(R (R Z6963 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7429,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z621,(R (R Z4763 u8 8) u72 72),Z621,Z621⟩,⟨Z1457,Z5634,Z1457,Z1457⟩,⟨Z2435,(R (R Z7061 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3197,(R (R Z7607 u21 21) u85 85),Z3197,Z3197⟩⟩,⟨⟨Z753,(R (R Z4857 u8 8) u72 72),Z753,Z753⟩,⟨(R u27 Z1564 27),Z6729,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2644 u123 123),(R (R Z7181 u44 44) u108 108),(R Z2644 u123 123),(R Z2644 u123 123)⟩,⟨Z3307,Z7736,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z995,Z5116,Z995,Z995⟩,⟨Z1854,Z6883,Z1854,Z1854⟩,⟨Z2859,(R (R Z7336 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨Z495,Z3835,Z495,Z495⟩,⟨Z1229,(R (R Z5378 u36 36) u84 84),Z1229,Z1229⟩,⟨Z2188,Z6987,Z2188,Z2188⟩,⟨(R u57 Z2955 57),(R (R Z7461 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z674,(R (R (R Z4790 u8 8) u72 72) u84 84),Z674,Z674⟩,⟨Z1504,Z5749,Z1504,Z1504⟩,⟨(R (R Z2482 u108 108) u110 110),(R (R Z7103 u21 21) u85 85),(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,⟨Z3245,(R (R Z7631 u21 21) u85 85),Z3245,Z3245⟩⟩,⟨⟨Z773,(R (R Z4883 u8 8) u72 72),Z773,Z773⟩,⟨Z1603,Z6754,Z1603,Z1603⟩,⟨Z2676,(R (R Z7222 u21 21) u85 85),Z2676,Z2676⟩,⟨Z3341,Z7762,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3691,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1117 u18 18) u21 21),(R Z5152 u36 36),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u102 (R u101 Z1932 101) 102),Z6906,(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,⟨Z2876,Z7358,Z2876,Z2876⟩⟩,⟨⟨(R u27 Z531 27),Z3874,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u82 Z1347 82),Z5432,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u46 Z2330 46),Z7011,(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨(R (R Z3077 u44 44) u59 59),Z7488,(R (R Z3077 u44 44) u59 59),(R (R Z3077 u44 44) u59 59)⟩⟩,⟨⟨(R u46 Z691 46),(R (R Z4808 u8 8) u72 72),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1520,Z5799,Z1520,Z1520⟩,⟨Z2555,Z7128,Z2555,Z2555⟩,⟨Z3269,(R (R Z7668 u44 44) u108 108),Z3269,Z3269⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4902 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1643,Z6778,Z1643,Z1643⟩,⟨(R u37 Z2714 37),Z7244,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3415,Z7787,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,Z7794,(R u1 Z5 1)⟩,⟨Z806,Z5022,Z806,Z806⟩,⟨Z1648,(R (R Z6806 u21 21) u85 85),Z1648,Z1648⟩,⟨Z2757,Z7254,Z2757,Z2757⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3718,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1136,Z5158,Z1136,Z1136⟩,⟨(R u102 (R u101 Z1941 101) 102),Z6913,(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,⟨Z2884,Z7373,Z2884,Z2884⟩⟩,⟨⟨(R u91 Z550 91),Z3883,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1356 u89 89),Z5460,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u46 Z2341 46),(R (R Z7017 u44 44) u108 108),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R Z3100 u123 123),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z703,(R (R Z4814 u8 8) u72 72),Z703,Z703⟩,⟨Z1529,Z5847,Z1529,Z1529⟩,⟨(R Z2567 u18 18),Z7135,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3274,Z7678,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3512,Z7817,(R u1 Z39 1)⟩,⟨(R (R (R Z852 u18 18) u21 21) u25 25),(R Z5081 u84 84),(R (R (R Z852 u18 18) u21 21) u25 25),(R (R (R Z852 u18 18) u21 21) u25 25)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6830,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u102 Z2795 102),Z7284,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3775,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1182,Z5180,Z1182,Z1182⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6935,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2903,(R (R Z7413 u21 21) u85 85),Z2903,Z2903⟩⟩,⟨⟨Z603,(R (R Z4751 u8 8) u72 72),Z603,Z603⟩,⟨(R u27 Z1402 27),Z5505,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2404,Z7041,Z2404,Z2404⟩,⟨(R u46 Z3166 46),(R (R Z7593 u21 21) u85 85),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z728,(R (R Z4843 u8 8) u72 72),Z728,Z728⟩,⟨Z1546,Z6715,Z1546,Z1546⟩,⟨(R Z2616 u59 59),Z7165,(R Z2616 u59 59),(R Z2616 u59 59)⟩,⟨Z3294,(R (R Z7714 u44 44) u108 108),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3574,Z7850,(R u1 Z92 1)⟩,⟨Z936,Z5099,Z936,Z936⟩,⟨Z1799,(R (R Z6865 u44 44) u108 108),Z1799,Z1799⟩,⟨Z2830,(R (R Z7321 u21 21) u85 85),Z2830,Z2830⟩⟩,⟨⟨Z472,Z3816,Z472,Z472⟩,⟨Z1208,(R (R Z5317 u36 36) u84 84),Z1208,Z1208⟩,⟨(R u46 Z2122 46),(R (R Z6970 u21 21) u85 85),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z2940 121),Z7441,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z647,(R (R (R Z4774 u8 8) u36 36) u72 72),Z647,Z647⟩,⟨Z1483,Z5673,Z1483,Z1483⟩,⟨Z2444,(R (R Z7075 u44 44) u108 108),Z2444,Z2444⟩,⟨(R Z3208 u110 110),(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z759,(R (R (R Z4864 u8 8) u36 36) u72 72),Z759,Z759⟩,⟨(R u27 Z1572 27),Z6736,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2649,Z7191,Z2649,Z2649⟩,⟨Z3312,Z7744,Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z141,Z3637,Z141,Z141⟩,⟨Z1009,Z5131,Z1009,Z1009⟩,⟨Z1867,Z6890,Z1867,Z1867⟩,⟨Z2865,Z7343,Z2865,Z2865⟩⟩,⟨⟨Z500,Z3854,Z500,Z500⟩,⟨(R Z1249 u84 84),(R Z5401 u84 84),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2211,(R (R Z6994 u44 44) u108 108),Z2211,Z2211⟩,⟨(R u121 Z2977 121),(R (R Z7469 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z679,(R (R (R Z4796 u8 8) u72 72) u84 84),Z679,Z679⟩,⟨Z1509,(R Z5771 u36 36),Z1509,Z1509⟩,⟨(R u57 Z2490 57),(R (R Z7111 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3257,(R (R Z7645 u44 44) u108 108),Z3257,Z3257⟩⟩,⟨⟨Z778,(R (R Z4888 u8 8) u72 72),Z778,Z778⟩,⟨Z1620,Z6762,Z1620,Z1620⟩,⟨Z2687,Z7228,Z2687,Z2687⟩,⟨Z3372,Z7767,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3446,(R (R Z7800 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z813,Z5061,Z813,Z813⟩,⟨Z1652,(R (R Z6810 u21 21) u85 85),Z1652,Z1652⟩,⟨Z2764,Z7260,Z2764,Z2764⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3724,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1145 u85 85),Z5162,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1961 37),(R (R Z6919 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2890,(R (R Z7380 u44 44) u108 108),Z2890,Z2890⟩⟩,⟨⟨(R u91 Z558 91),Z3891,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1380 91),(R Z5466 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R (R Z7021 u44 44) u108 108),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3105,(R (R Z7576 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z711,(R (R Z4822 u8 8) u72 72),Z711,Z711⟩,⟨Z1533,Z5851,Z1533,Z1533⟩,⟨(R u82 Z2580 82),Z7143,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3278,Z7683,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3539,(R (R Z7826 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u82 Z916 82),(R Z5085 u84 84),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u102 Z1749 102),Z6840,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u102 Z2799 102),Z7288,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u1 Z408 1),Z3783,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1194,Z5184,Z1194,Z1194⟩,⟨(R u102 Z2049 102),Z6942,(R u102 Z2049 102),(R u102 Z2049 102)⟩,⟨Z2907,(R (R Z7418 u21 21) u85 85),Z2907,Z2907⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4755 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1423 91),Z5535,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2418,Z7049,Z2418,Z2418⟩,⟨(R u46 Z3175 46),(R (R Z7597 u21 21) u85 85),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨Z739,(R (R Z4847 u8 8) u72 72),Z739,Z739⟩,⟨Z1550,Z6720,Z1550,Z1550⟩,⟨Z2626,Z7170,Z2626,Z2626⟩,⟨Z3299,Z7723,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u27 Z954 27),Z5104,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6875,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2841,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),Z2841,Z2841⟩⟩,⟨⟨Z482,Z3821,Z482,Z482⟩,⟨Z1216,(R Z5356 u84 84),Z1216,Z1216⟩,⟨Z2163,(R (R Z6975 u44 44) u108 108),Z2163,Z2163⟩,⟨(R u57 Z2948 57),Z7448,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z4780 u8 8) u72 72),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R Z1496 u89 89),Z5732,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u46 Z2451 46),(R (R Z7095 u21 21) u85 85),(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3219,(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),Z3219,Z3219⟩⟩,⟨⟨Z764,(R (R Z4869 u8 8) u72 72),Z764,Z764⟩,⟨(R u91 Z1586 91),Z6744,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2656,Z7199,Z2656,Z2656⟩,⟨Z3316,(R (R Z7750 u44 44) u108 108),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3644,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1014,Z5137,Z1014,Z1014⟩,⟨(R u37 Z1878 37),Z6897,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2869,Z7349,Z2869,Z2869⟩⟩,⟨⟨Z507,Z3861,Z507,Z507⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5405 u84 84),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R (R Z2221 u108 108) u123 123),Z6999,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u121 Z2981 121),(R (R Z7473 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u46 Z684 46),(R (R Z4800 u8 8) u72 72),(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1513,(R Z5775 u36 36),Z1513,Z1513⟩,⟨(R u121 Z2529 121),Z7116,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3262 u123 123),Z7650,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z784,(R (R Z4893 u8 8) u72 72),Z784,Z784⟩,⟨Z1626,Z6768,Z1626,Z1626⟩,⟨(R Z2697 u84 84),Z7234,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3378,Z7774,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,Z7809,(R u65 Z21 65)⟩,⟨Z822,Z5071,Z822,Z822⟩,⟨Z1656,(R (R Z6815 u21 21) u85 85),Z1656,Z1656⟩,⟨(R Z2776 u38 38),Z7270,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z321 u8 8),Z3749,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1157,Z5171,Z1157,Z1157⟩,⟨(R u37 Z1971 37),Z6923,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2894,Z7389,Z2894,Z2894⟩⟩,⟨⟨Z576,Z4659,Z576,Z576⟩,⟨(R u91 Z1390 91),Z5487,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z7030,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R u57 Z3117 57),(R (R Z7583 u21 21) u85 85),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z720 u110 110),(R (R (R Z4828 u8 8) u36 36) u72 72),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1537,Z5857,Z1537,Z1537⟩,⟨(R u82 Z2586 82),Z7149,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3282,Z7693,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3546,(R (R Z7830 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u82 Z928 82),Z5089,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R u102 Z1755 102),Z6846,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2808,Z7292,Z2808,Z2808⟩⟩,⟨⟨(R u65 Z437 65),Z3789,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1198 u85 85),Z5190,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u57 Z2067 57),(R (R Z6959 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2916 57),(R (R Z7422 u21 21) u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4759 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1430 91),(R Z5608 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2432 u103 103) u109 109),Z7056,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3188,(R (R Z7603 u21 21) u85 85),Z3188,Z3188⟩⟩,⟨⟨Z747,(R (R Z4852 u8 8) u72 72),Z747,Z747⟩,⟨(R u27 Z1554 27),Z6726,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2639,(R (R Z7175 u21 21) u85 85),Z2639,Z2639⟩,⟨Z3304,Z7732,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z980 91),Z5109,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1848,Z6879,Z1848,Z1848⟩,⟨(R (R Z2856 u103 103) u117 117),(R (R Z7330 u21 21) u85 85),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨Z488,Z3829,Z488,Z488⟩,⟨(R Z1225 u8 8),(R (R Z5375 u36 36) u84 84),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2168 u110 110),Z6982,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u57 Z2952 57),(R (R Z7454 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z671,(R (R (R Z4787 u8 8) u72 72) u84 84),Z671,Z671⟩,⟨Z1501,Z5737,Z1501,Z1501⟩,⟨Z2470,(R (R Z7099 u21 21) u85 85),Z2470,Z2470⟩,⟨(R Z3234 u59 59),(R (R Z7627 u21 21) u85 85),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z770,(R (R Z4876 u8 8) u72 72),Z770,Z770⟩,⟨(R u91 Z1596 91),(R (R Z6751 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2665,(R (R Z7218 u21 21) u85 85),Z2665,Z2665⟩,⟨Z3326,Z7759,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3663,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1110,(R Z5148 u36 36),Z1110,Z1110⟩,⟨(R u37 Z1882 37),Z6902,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2873,Z7354,Z2873,Z2873⟩⟩,⟨⟨Z511,Z3866,Z511,Z511⟩,⟨(R (R Z1331 u18 18) u25 25),(R Z5415 u84 84),(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z7005,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R Z3074 u59 59),Z7483,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z688,(R (R Z4804 u8 8) u72 72),Z688,Z688⟩,⟨Z1517,(R Z5783 u36 36),Z1517,Z1517⟩,⟨Z2547,Z7124,Z2547,Z2547⟩,⟨Z3266,(R (R Z7660 u44 44) u108 108),Z3266,Z3266⟩⟩,⟨⟨Z793,(R (R Z4899 u8 8) u72 72),Z793,Z793⟩,⟨Z1640,(R (R Z6772 u44 44) u108 108),Z1640,Z1640⟩,⟨(R u37 Z2706 37),Z7239,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3385,(R (R Z7779 u44 44) u108 108),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3477,Z7813,(R u65 Z31 65)⟩,⟨(R Z827 u72 72),(R Z5076 u84 84),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6822 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2790,(R (R Z7275 u44 44) u108 108),Z2790,Z2790⟩⟩,⟨⟨Z326,Z3757,Z326,Z326⟩,⟨(R Z1170 u21 21),Z5176,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2011,Z6928,Z2011,Z2011⟩,⟨Z2899,Z7394,Z2899,Z2899⟩⟩,⟨⟨Z592,(R (R Z4740 u8 8) u72 72),Z592,Z592⟩,⟨(R u27 Z1396 27),Z5491,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2389,Z7034,Z2389,Z2389⟩,⟨(R u121 Z3138 121),(R (R Z7588 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z724,(R (R Z4838 u8 8) u72 72),Z724,Z724⟩,⟨Z1541,Z5870,Z1541,Z1541⟩,⟨Z2600,(R (R Z7155 u44 44) u108 108),Z2600,Z2600⟩,⟨Z3288,Z7700,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3564,Z7845,(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R u82 Z932 82) u84 84),Z5093,(R (R u82 Z932 82) u84 84),(R (R u82 Z932 82) u84 84)⟩,⟨(R Z1787 u36 36),Z6859,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2815,Z7303,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z450 65),Z3810,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1202,Z5215,Z1202,Z1202⟩,⟨(R u121 Z2100 121),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2931 121),Z7430,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z640,(R (R Z4764 u8 8) u72 72),Z640,Z640⟩,⟨Z1463,Z5659,Z1463,Z1463⟩,⟨(R u46 Z2437 46),Z7063,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3199,(R (R Z7608 u21 21) u85 85),Z3199,Z3199⟩⟩,⟨⟨Z754,(R (R Z4858 u8 8) u72 72),Z754,Z754⟩,⟨(R u27 Z1565 27),Z6730,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2645 u123 123),Z7185,(R Z2645 u123 123),(R Z2645 u123 123)⟩,⟨Z3308,Z7737,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,Z5125,Z999,Z999⟩,⟨Z1860,Z6884,Z1860,Z1860⟩,⟨Z2860,Z7338,Z2860,Z2860⟩⟩,⟨⟨Z496,Z3837,Z496,Z496⟩,⟨Z1231,(R (R Z5379 u36 36) u84 84),Z1231,Z1231⟩,⟨(R (R Z2193 u44 44) u59 59),Z6988,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u121 Z2973 121),Z7463,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u46 Z675 46),(R (R (R Z4792 u8 8) u72 72) u84 84),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1505,Z5750,Z1505,Z1505⟩,⟨(R (R Z2483 u108 108) u110 110),(R (R Z7104 u21 21) u85 85),(R (R Z2483 u108 108) u110 110),(R (R Z2483 u108 108) u110 110)⟩,⟨Z3246,(R (R Z7632 u21 21) u85 85),Z3246,Z3246⟩⟩,⟨⟨Z774,(R (R Z4884 u8 8) u72 72),Z774,Z774⟩,⟨Z1606,(R (R Z6757 u44 44) u108 108),Z1606,Z1606⟩,⟨Z2679,(R (R Z7223 u21 21) u85 85),Z2679,Z2679⟩,⟨Z3351,Z7763,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z3692,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u82 Z1132 82),(R Z5153 u36 36),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u102 (R u101 Z1934 101) 102),Z6907,(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,⟨Z2877,Z7359,Z2877,Z2877⟩⟩,⟨⟨(R u91 Z541 91),Z3875,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u82 Z1348 82),Z5441,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u46 Z2332 46),Z7012,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨Z3089,(R (R Z7567 u21 21) u85 85),Z3089,Z3089⟩⟩,⟨⟨Z698,(R (R Z4809 u8 8) u72 72),Z698,Z698⟩,⟨Z1524,Z5800,Z1524,Z1524⟩,⟨Z2558,Z7129,Z2558,Z2558⟩,⟨Z3270,(R (R Z7669 u44 44) u108 108),Z3270,Z3270⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4903 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1644,(R (R Z6780 u21 21) u85 85),Z1644,Z1644⟩,⟨(R Z2722 u21 21),Z7246,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3417,Z7789,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3439,Z7796,(R u1 Z7 1)⟩,⟨Z807,Z5025,Z807,Z807⟩,⟨Z1649,(R (R Z6807 u21 21) u85 85),Z1649,Z1649⟩,⟨Z2758,Z7255,Z2758,Z2758⟩⟩,⟨⟨Z247,Z3719,Z247,Z247⟩,⟨(R u82 Z1138 82),Z5159,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R (R u102 Z1957 102) u110 110),Z6914,(R (R u102 Z1957 102) u110 110),(R (R u102 Z1957 102) u110 110)⟩,⟨Z2886,Z7376,Z2886,Z2886⟩⟩,⟨⟨(R u91 Z554 91),Z3884,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1364 27),Z5461,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u46 Z2342 46),(R (R Z7018 u44 44) u108 108),(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R (R Z3101 u108 108) u123 123),(R (R Z7573 u21 21) u85 85),(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z705,(R (R Z4815 u8 8) u72 72),Z705,Z705⟩,⟨Z1530,Z5848,Z1530,Z1530⟩,⟨(R u82 Z2571 82),Z7136,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3275,Z7679,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3515,(R (R Z7823 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z5082 u84 84),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6832 u44 44) u108 108),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u102 Z2796 102),Z7285,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3776,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1183,Z5181,Z1183,Z1183⟩,⟨(R (R Z2035 u8 8) u38 38),Z6938,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2904,(R (R Z7414 u21 21) u85 85),Z2904,Z2904⟩⟩,⟨⟨Z605,(R (R (R Z4752 u8 8) u72 72) u84 84),Z605,Z605⟩,⟨(R u27 Z1403 27),Z5506,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2406,Z7042,Z2406,Z2406⟩,⟨(R u46 Z3172 46),(R (R Z7594 u21 21) u85 85),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z729,(R (R Z4844 u8 8) u72 72),Z729,Z729⟩,⟨Z1547,Z6716,Z1547,Z1547⟩,⟨(R Z2618 u59 59),Z7167,(R Z2618 u59 59),(R Z2618 u59 59)⟩,⟨Z3296,(R (R Z7715 u44 44) u108 108),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3575,Z7851,(R u1 Z99 1)⟩,⟨(R u27 Z938 27),Z5100,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1801,(R (R Z6866 u44 44) u108 108),Z1801,Z1801⟩,⟨Z2831,(R (R Z7322 u21 21) u85 85),Z2831,Z2831⟩⟩,⟨⟨Z475,Z3817,Z475,Z475⟩,⟨Z1210,(R Z5320 u84 84),Z1210,Z1210⟩,⟨(R u46 Z2134 46),Z6972,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z2942 121),Z7444,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z650,(R (R Z4775 u8 8) u72 72),Z650,Z650⟩,⟨Z1489,Z5695,Z1489,Z1489⟩,⟨Z2445,Z7077,Z2445,Z2445⟩,⟨(R Z3209 u110 110),(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z760,(R (R (R Z4865 u8 8) u36 36) u72 72),Z760,Z760⟩,⟨(R u91 Z1580 91),Z6737,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2651,Z7192,Z2651,Z2651⟩,⟨Z3313,Z7746,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3639,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1011 u18 18),Z5134,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R Z1868 u108 108),Z6891,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2866,Z7344,Z2866,Z2866⟩⟩,⟨⟨Z501,Z3858,Z501,Z501⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5402 u84 84),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2214,Z6996,Z2214,Z2214⟩,⟨(R u121 Z2978 121),(R (R Z7470 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u46 Z680 46),(R (R (R Z4797 u8 8) u72 72) u84 84),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1510,(R Z5772 u36 36),Z1510,Z1510⟩,⟨(R u57 Z2493 57),Z7113,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R Z3258 u123 123),Z7647,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z780,(R (R Z4889 u8 8) u72 72),Z780,Z780⟩,⟨Z1621,Z6763,Z1621,Z1621⟩,⟨Z2690,Z7229,Z2690,Z2690⟩,⟨Z3373,Z7768,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3449,(R (R Z7801 u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z815,Z5064,Z815,Z815⟩,⟨Z1653,(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),Z1653,Z1653⟩,⟨Z2766,Z7263,Z2766,Z2766⟩⟩,⟨⟨(R Z272 u38 38),Z3742,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1148,Z5163,Z1148,Z1148⟩,⟨(R u37 Z1962 37),Z6920,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2891,(R (R Z7381 u44 44) u108 108),Z2891,Z2891⟩⟩,⟨⟨Z560,(R (R Z4021 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1381 91),(R Z5468 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 (R Z2351 u38 38) 46),Z7027,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨(R u57 Z3106 57),(R (R Z7578 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z714,(R (R Z4824 u8 8) u72 72),Z714,Z714⟩,⟨Z1534,Z5852,Z1534,Z1534⟩,⟨(R u82 Z2582 82),Z7144,(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3279,Z7685,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,(R (R Z7827 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u82 Z918 82),(R Z5086 u84 84),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u102 Z1750 102),(R (R Z6841 u44 44) u108 108),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2801 u117 117),Z7289,(R Z2801 u117 117),(R Z2801 u117 117)⟩⟩,⟨⟨(R u1 Z411 1),Z3784,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1195 u85 85),Z5187,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u102 Z2051 102),Z6943,(R u102 Z2051 102),(R u102 Z2051 102)⟩,⟨Z2908,(R (R Z7419 u21 21) u85 85),Z2908,Z2908⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4756 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1424 91),Z5587,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2427,Z7050,Z2427,Z2427⟩,⟨(R u46 Z3178 46),(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z742,(R (R Z4848 u8 8) u72 72),Z742,Z742⟩,⟨Z1551,Z6721,Z1551,Z1551⟩,⟨Z2627,Z7171,Z2627,Z2627⟩,⟨Z3301,Z7728,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z973 91),(R Z5105 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6876,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2850,(R (R Z7327 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨Z484,Z3823,Z484,Z484⟩,⟨Z1219,(R Z5366 u84 84),Z1219,Z1219⟩,⟨(R (R Z2164 u108 108) u110 110),Z6978,(R (R Z2164 u108 108) u110 110),(R (R Z2164 u108 108) u110 110)⟩,⟨(R u57 Z2949 57),Z7450,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z4783 u8 8) u72 72),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R (R Z1498 u85 85) u89 89),Z5734,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2455,(R (R Z7096 u21 21) u85 85),Z2455,Z2455⟩,⟨Z3225,(R (R Z7623 u21 21) u85 85),Z3225,Z3225⟩⟩,⟨⟨Z765,(R (R Z4872 u8 8) u72 72),Z765,Z765⟩,⟨(R u91 Z1590 91),Z6745,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2658,(R (R Z7215 u21 21) u85 85),Z2658,Z2658⟩,⟨Z3317,(R (R Z7751 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3645,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1015 u18 18),(R Z5138 u36 36),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u37 Z1879 37),Z6898,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2870,Z7350,Z2870,Z2870⟩⟩,⟨⟨Z508,Z3862,Z508,Z508⟩,⟨Z1307,(R Z5408 u84 84),Z1307,Z1307⟩,⟨(R u46 (R u37 Z2278 37) 46),Z7000,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u121 Z2982 121),Z7480,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z685,(R (R Z4801 u8 8) u72 72),Z685,Z685⟩,⟨Z1514,(R Z5776 u36 36),Z1514,Z1514⟩,⟨(R (R Z2537 u97 97) u117 117),Z7118,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨(R Z3263 u123 123),Z7652,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z787,(R (R Z4894 u8 8) u72 72),Z787,Z787⟩,⟨Z1629,Z6769,Z1629,Z1629⟩,⟨(R Z2698 u84 84),Z7235,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3380,Z7775,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3470,Z7810,(R u65 Z22 65)⟩,⟨(R Z824 u72 72),Z5072,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1657,(R (R Z6816 u21 21) u85 85),Z1657,Z1657⟩,⟨(R Z2777 u38 38),Z7271,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z322 u8 8),Z3750,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1158,Z5172,Z1158,Z1158⟩,⟨(R u37 Z1972 37),Z6924,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2895,Z7391,Z2895,Z2895⟩⟩,⟨⟨Z582,(R (R Z4733 u8 8) u72 72),Z582,Z582⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5488,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2382,Z7031,Z2382,Z2382⟩,⟨(R u57 Z3118 57),(R (R Z7584 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4831 u8 8) u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1538,Z5860,Z1538,Z1538⟩,⟨Z2588,Z7151,Z2588,Z2588⟩,⟨Z3283,Z7695,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3550,(R (R Z7831 u44 44) u108 108),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z929 82),Z5090,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R Z1762 u97 97),(R (R Z6849 u44 44) u108 108),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2810,(R (R Z7294 u21 21) u85 85),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z441 65),Z3792,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1199,Z5191,Z1199,Z1199⟩,⟨(R u57 Z2070 57),(R (R Z6960 u21 21) u85 85),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2923 57),Z7426,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z618,(R (R Z4761 u8 8) u72 72),Z618,Z618⟩,⟨(R Z1446 u84 84),(R Z5610 u36 36),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R Z2433 u103 103),Z7057,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3193,(R (R Z7604 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z751,(R (R Z4855 u8 8) u72 72),Z751,Z751⟩,⟨(R u27 Z1558 27),Z6727,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2641 u123 123),Z7177,(R Z2641 u123 123),(R Z2641 u123 123)⟩,⟨Z3305,Z7733,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z982 91),Z5113,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1850,Z6881,Z1850,Z1850⟩,⟨(R Z2857 u103 103),Z7333,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z489,Z3830,Z489,Z489⟩,⟨(R Z1226 u8 8),(R (R Z5376 u36 36) u84 84),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2169 u108 108) u110 110),Z6983,(R (R Z2169 u108 108) u110 110),(R (R Z2169 u108 108) u110 110)⟩,⟨(R u57 Z2953 57),Z7459,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z672,(R (R (R Z4788 u8 8) u72 72) u84 84),Z672,Z672⟩,⟨Z1502,Z5747,Z1502,Z1502⟩,⟨Z2471,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z2471,Z2471⟩,⟨(R Z3236 u59 59),(R (R Z7628 u21 21) u85 85),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z771,(R (R Z4879 u8 8) u72 72),Z771,Z771⟩,⟨(R u91 Z1597 91),Z6752,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2672 u36 36),(R (R Z7219 u21 21) u85 85),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3337,Z7760,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3689,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1111,(R Z5150 u36 36),Z1111,Z1111⟩,⟨(R u37 Z1885 37),(R (R Z6904 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2874,(R (R Z7355 u44 44) u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u27 Z518 27),Z3868,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u82 Z1344 82),(R Z5417 u84 84),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u37 Z2290 37),Z7008,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R (R Z3075 u44 44) u59 59),Z7485,(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨(R u46 Z689 46),(R (R Z4806 u8 8) u72 72),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1518,(R Z5784 u36 36),Z1518,Z1518⟩,⟨Z2552,Z7125,Z2552,Z2552⟩,⟨Z3267,Z7662,Z3267,Z3267⟩⟩,⟨⟨Z796,(R (R Z4900 u8 8) u72 72),Z796,Z796⟩,⟨Z1641,Z6776,Z1641,Z1641⟩,⟨(R u37 Z2708 37),(R (R Z7241 u44 44) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3386,(R (R Z7780 u44 44) u108 108),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3508,Z7814,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R Z828 u72 72),(R Z5077 u84 84),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6825,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u102 Z2791 102),(R (R Z7276 u44 44) u108 108),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z343,Z3760,Z343,Z343⟩,⟨(R Z1174 u21 21),Z5177,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2019,Z6929,Z2019,Z2019⟩,⟨Z2900,Z7395,Z2900,Z2900⟩⟩,⟨⟨Z593,(R (R (R Z4741 u8 8) u36 36) u72 72),Z593,Z593⟩,⟨(R u27 Z1398 27),Z5492,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2392,Z7036,Z2392,Z2392⟩,⟨(R u121 Z3144 121),(R (R Z7589 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z725,(R (R (R Z4839 u8 8) u36 36) u72 72),Z725,Z725⟩,⟨Z1543,Z5871,Z1543,Z1543⟩,⟨Z2604,(R (R Z7156 u44 44) u108 108),Z2604,Z2604⟩,⟨Z3290,Z7701,Z3290,Z3290⟩⟩⟩,⟨⟨⟨Z88,Z3568,Z7846,Z88⟩,⟨(R (R u82 Z933 82) u84 84),Z5095,(R (R u82 Z933 82) u84 84),(R (R u82 Z933 82) u84 84)⟩,⟨(R Z1788 u36 36),Z6860,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2821,Z7304,Z2821,Z2821⟩⟩,⟨⟨(R Z455 u89 89),Z3811,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1203,Z5221,Z1203,Z1203⟩,⟨(R u121 Z2106 121),(R (R Z6967 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2932 121),(R (R Z7437 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z642,(R (R Z4765 u8 8) u72 72),Z642,Z642⟩,⟨(R (R Z1469 u21 21) u25 25),Z5661,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u46 Z2438 46),Z7065,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3202,(R (R Z7609 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨Z755,(R (R (R Z4859 u8 8) u36 36) u72 72),Z755,Z755⟩,⟨(R u27 Z1566 27),Z6731,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2646 u123 123),Z7186,(R Z2646 u123 123),(R Z2646 u123 123)⟩,⟨Z3309,Z7740,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1006,Z5127,Z1006,Z1006⟩,⟨Z1863,Z6885,Z1863,Z1863⟩,⟨Z2861,Z7339,Z2861,Z2861⟩⟩,⟨⟨Z497,Z3839,Z497,Z497⟩,⟨Z1236,(R Z5397 u84 84),Z1236,Z1236⟩,⟨(R (R Z2194 u44 44) u59 59),Z6990,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u121 Z2974 121),Z7464,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z676,(R (R (R Z4793 u8 8) u72 72) u84 84),Z676,Z676⟩,⟨Z1506,Z5751,Z1506,Z1506⟩,⟨(R (R Z2484 u108 108) u110 110),(R (R Z7105 u21 21) u85 85),(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,⟨Z3247,(R (R Z7636 u44 44) u108 108),Z3247,Z3247⟩⟩,⟨⟨Z775,(R (R Z4885 u8 8) u72 72),Z775,Z775⟩,⟨Z1608,Z6759,Z1608,Z1608⟩,⟨Z2681,(R (R Z7224 u21 21) u85 85),Z2681,Z2681⟩,⟨Z3352,Z7764,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z3694,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u82 Z1133 82),(R Z5154 u36 36),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u102 (R u101 Z1935 101) 102),Z6908,(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,⟨Z2878,Z7360,Z2878,Z2878⟩⟩,⟨⟨(R u91 Z544 91),Z3879,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u82 Z1350 82),Z5443,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u46 Z2333 46),Z7013,(R u46 Z2333 46),(R u46 Z2333 46)⟩,⟨Z3093,(R (R Z7568 u21 21) u85 85),Z3093,Z3093⟩⟩,⟨⟨Z699,(R (R Z4810 u8 8) u72 72),Z699,Z699⟩,⟨Z1525,Z5819,Z1525,Z1525⟩,⟨(R Z2563 u18 18),(R (R Z7130 u44 44) u108 108),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3271,(R (R Z7670 u44 44) u108 108),Z3271,Z3271⟩⟩,⟨⟨(R Z802 u8 8),Z4912,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1645,Z6782,Z1645,Z1645⟩,⟨Z2753,Z7248,Z2753,Z2753⟩,⟨Z3420,Z7790,Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37092 ok37092)
