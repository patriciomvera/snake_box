import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s41113 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8389566573) (lf 8707754992490189996044) (lf 57349)) (node (lf 122606218043535) (lf 3252619) (lf 9445624786226239815748) (lf 122606218043535)) (node (lf 106115557073053) (lf 9372062974519473537064) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930162520133) (lf 738675004706947098) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 9740205143286557491204) (lf 141304358904001) (lf 108861181181966) (lf 9740205143286557491204)) (node (lf 11342766215) (lf 8855337958876459368472) (lf 8781713156148537688168) (lf 11342766215)) (node (lf 125908377182341) (lf 9298059828740921819182) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454227529) (lf 1112497972765573188) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 46732801155093) (lf 3293467) (lf 846761396367786010) (lf 46732801155093)) (node (lf 4362461225) (lf 8264952078723155656732) (lf 4362461225) (lf 4362461225)) (node (lf 1712209) (lf 9150666030031676768320) (lf 1712209) (lf 1712209)) (node (lf 110621361578709332567834702) (lf 8781280757807751200776) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1269787) (lf 3162443) (lf 999907975236206624) (lf 1269787)) (node (lf 3825639465) (lf 9371846796239801221150) (lf 3825639465) (lf 3825639465)) (node (lf 6510305365) (lf 98415417753608) (lf 6510305365) (lf 6510305365)) (node (lf 9224480056518695862450) (lf 78074720927756) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1335443) (lf 115457138711704186634747998) (lf 8707908114877520871436) (lf 1335443)) (node (lf 10625756950164884652056) (lf 3359103) (lf 9445777908613570691140) (lf 10625756950164884652056)) (node (lf 4362592287) (lf 1080969475228827712) (lf 4362592287) (lf 4362592287)) (node (lf 128108474425509) (lf 103358119960608) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 110512261243017) (lf 9482770504547611443392) (lf 9445795893325266255886) (lf 110512261243017)) (node (lf 3825541129) (lf 6420178592157042720796) (lf 3825541129) (lf 3825541129)) (node (lf 1646665) (lf 8412580087702768582708) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 13288529990) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 99516339658901) (lf 3162411) (lf 107762474844186) (lf 99516339658901)) (node (lf 1466531) (lf 8855301932278463594524) (lf 1466531) (lf 1466531)) (node (lf 16175079633) (lf 9150611991234194735176) (lf 16175079633) (lf 16175079633)) (node (lf 7584211053) (lf 7305604282303086018568) (lf 7584211053) (lf 7584211053))) (node (node (lf 18143888236565) (lf 3408215) (lf 1044957166320730144) (lf 18143888236565)) (node (lf 12416524441) (lf 1135001675372658728) (lf 12416524441) (lf 12416524441)) (node (lf 53332690001951) (lf 1112470481216372748) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980549861) (lf 9445399575458545303564) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221568645) (lf 9408965512754617893054) (lf 7231817309306648477710) (lf 13221568645)) (node (lf 10773132748219717271556) (lf 6641530511643681980440) (lf 8781650087062056714310) (lf 10773132748219717271556)) (node (lf 17114325167) (lf 1144030865128407124) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 130849266098208) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105864873598982) (lf 3211529) (lf 90169885884436) (lf 9961593105864873598982)) (node (lf 1044936279962452104) (lf 8486258964412544385052) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912455614601) (lf 8855337977568157040698) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 1044949469739221043) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838675991) (lf 3522869) (lf 129752707727386) (lf 5838675991)) (node (lf 6936804533563976614036) (lf 8855446047466539712540) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852433429) (lf 9371954912317672259668) (lf 7852433429) (lf 7852433429)) (node (lf 132507192107217) (lf 103363220307976) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 33537050976269) (lf 3309923) (lf 108862657576996) (lf 33537050976269)) (node (lf 855787295844221082) (lf 9150422822457658785832) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1144037465621446814) (lf 78068748386318) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 13872528070710259515496) (lf 999876089398689804) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 79187223900077411688054791) (lf 70926889525313) (lf 90169483231246) (lf 79187223900077411688054791)) (node (lf 99517413499013) (lf 783720903363379224) (lf 8707908152260916215888) (lf 99517413499013)) (node (lf 140750441922744) (lf 1144050656337707128) (lf 140750441922744) (lf 140750441922744)) (node (lf 9076870068535266394278) (lf 1044933530847346724) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812111379) (lf 3326223) (lf 9445624759837960749076) (lf 1812111379)) (node (lf 1433647) (lf 1135001674567352348) (lf 1433647) (lf 1433647)) (node (lf 1941713) (lf 8855337980866691924032) (lf 1941713) (lf 1941713)) (node (lf 1639378441600868452) (lf 1112516666208354398) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 18143619768329) (lf 3408193) (lf 12616957984) (lf 18143619768329)) (node (lf 1564857) (lf 9372080982320913285148) (lf 1564857) (lf 1564857)) (node (lf 122609976631495) (lf 8855473108646722584676) (lf 122609976631495) (lf 122609976631495)) (node (lf 679987) (lf 8560226073697495678984) (lf 679987) (lf 679987))) (node (node (lf 18144022454287) (lf 3260781) (lf 9445615774628938547260) (lf 18144022454287)) (node (lf 11658900736126696767516) (lf 8486511172588747358248) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 15101313232) (lf 81367283269652) (lf 15101313232) (lf 15101313232)) (node (lf 8389615723) (lf 8191201122429109239820) (lf 8389615723) (lf 8389615723))))) (node (node (node (node (lf 155655) (lf 141304224768189) (lf 8560226075896518934540) (lf 155655)) (node (lf 999903581552427150) (lf 3449251) (lf 8781587035567761784900) (lf 999903581552427150)) (node (lf 139100905971885) (lf 954858790057574446) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930430971973) (lf 882803943590625306) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 10268778631) (lf 141304224751809) (lf 8191291195521168441358) (lf 10268778631)) (node (lf 11745419399) (lf 8855446045267516456984) (lf 11745419399) (lf 11745419399)) (node (lf 47833655336967) (lf 8855446057362144362542) (lf 47833655336967) (lf 47833655336967)) (node (lf 57731139051561) (lf 13154312260) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 83418980732527781374738436) (lf 3211553) (lf 10335027226) (lf 83418980732527781374738436)) (node (lf 167130062766120) (lf 7084387479601361141788) (lf 167130062766120) (lf 167130062766120)) (node (lf 1513262256791076936) (lf 9372062987713613070400) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140203907735783) (lf 78074452492296) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10404368998033204142098) (lf 3342667) (lf 1153030364848504864) (lf 10404368998033204142098)) (node (lf 4362543129) (lf 9298194927933650157598) (lf 4362543129) (lf 4362543129)) (node (lf 8389402709) (lf 882803942382665736) (lf 8389402709) (lf 8389402709)) (node (lf 8121131093) (lf 5682263784414951669772) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1409359877) (lf 115457101795695841518534718) (lf 9445795892225754628108) (lf 1409359877)) (node (lf 1335331) (lf 3473791) (lf 8191291226307494019142) (lf 1335331)) (node (lf 8523341883) (lf 1008916279237279816) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132901) (lf 108856349188128) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 17985282052) (lf 3195139) (lf 7674539170375017906196) (lf 17985282052)) (node (lf 92919941079177) (lf 7895918118056491204636) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874311) (lf 8855337974269622157364) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789388489) (lf 1044943977214443590) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117110136316053) (lf 3309867) (lf 7674737332057157451802) (lf 117110136316053)) (node (lf 93089501971846011145191444) (lf 8412616103305648078876) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6107619411) (lf 9150620998433449492552) (lf 6107619411) (lf 6107619411)) (node (lf 7584211025) (lf 8707556831907562078216) (lf 7584211025) (lf 7584211025))) (node (node (lf 15944730714125) (lf 3178845) (lf 1153049056546455584) (lf 15944730714125)) (node (lf 1531963) (lf 8412499016312405999656) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 135799081533452) (lf 69825364418591) (lf 69825364418591)) (node (lf 16443547829) (lf 7305604284502109274124) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13221666949) (lf 70927023841377) (lf 738668406630514702) (lf 13221666949)) (node (lf 10773348927599102173188) (lf 8855139800492854706200) (lf 9445777909713082318918) (lf 10773348927599102173188)) (node (lf 4362592289) (lf 1035951071141085280) (lf 4362592289) (lf 4362592289)) (node (lf 61029808136231) (lf 882795691481915428) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95668115988614) (lf 3326217) (lf 103364025614356) (lf 95668115988614)) (node (lf 163834346553390) (lf 783720903631814684) (lf 163834346553390) (lf 163834346553390)) (node (lf 1044949476249747652) (lf 8855392020763685584954) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8255299691) (lf 1153035862406725683) (lf 8255299691) (lf 8255299691))) (node (node (lf 10268893331) (lf 3473719) (lf 8781695098869074690074) (lf 10268893331)) (node (lf 9002857884217955877012) (lf 8486529180390187106332) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 9372062998708729348180) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347177) (lf 7305793433487435923464) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 86322065875085) (lf 3539301) (lf 8191291207615796346916) (lf 86322065875085)) (node (lf 1548349) (lf 8265006128515753967656) (lf 1548349) (lf 1548349)) (node (lf 8657838175) (lf 806234502782550030) (lf 8657838175) (lf 8657838175)) (node (lf 13872528070710259417144) (lf 1152998479010988044) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 13355786375) (lf 70926620958785) (lf 8781388847497343172622) (lf 13355786375)) (node (lf 6641602578041397330052) (lf 1008900884732313624) (lf 127558247841886) (lf 6641602578041397330052)) (node (lf 680003) (lf 9150395804158429397038) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 882808893070671932) (lf 1908841) (lf 1908841))) (node (node (lf 82814444134824463330082835) (lf 3277077) (lf 9445669795834234535956) (lf 82814444134824463330082835)) (node (lf 909359) (lf 7822203199355556839452) (lf 909359) (lf 909359)) (node (lf 1941645) (lf 8265096213702441074752) (lf 1941645) (lf 1941645)) (node (lf 139104396091565) (lf 1153051255569834092) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 84626873552489231146975240) (lf 3178821) (lf 1071960072789655584) (lf 84626873552489231146975240)) (node (lf 1564851) (lf 864785697058848798) (lf 1564851) (lf 1564851)) (node (lf 1108007568553951430) (lf 9150666050922397696102) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007267) (lf 130851011411976) (lf 2007267) (lf 2007267))) (node (node (lf 52229017165847) (lf 3211631) (lf 8560181066288524214332) (lf 52229017165847)) (node (lf 106115557187757) (lf 9371954888128416448552) (lf 106115557187757) (lf 106115557187757)) (node (lf 17181712592) (lf 882803943187972116) (lf 17181712592) (lf 17181712592)) (node (lf 8523833403) (lf 9445579719443640451084) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 548883) (lf 141304224653501) (lf 122055186694156) (lf 548883)) (node (lf 35736342749209) (lf 3187075) (lf 129755526299716) (lf 35736342749209)) (node (lf 9298023808194401697964) (lf 864790096044884020) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 64328745918533) (lf 1112503467505221658) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 110511187370119) (lf 141303956250849) (lf 122055320911886) (lf 110511187370119)) (node (lf 1384489) (lf 9150666008041444212760) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 9298239972726016966702) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500509225) (lf 1044942872669356083) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 83418980840616371656237060) (lf 3195173) (lf 7231862351899992031258) (lf 83418980840616371656237060)) (node (lf 167133284139048) (lf 8855274910680699322396) (lf 167133284139048) (lf 167133284139048)) (node (lf 15101206729) (lf 9371909869724328706120) (lf 15101206729) (lf 15101206729)) (node (lf 139654084813030) (lf 6051198663690790535176) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 102814874558611) (lf 3260753) (lf 1062963868517138464) (lf 102814874558611)) (node (lf 8120639513) (lf 783720904437121064) (lf 8120639513) (lf 8120639513)) (node (lf 1567320846489043028) (lf 999873892053663752) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 8389566517) (lf 7231790286609372577804) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 2483134469) (lf 141304358756543) (lf 6936642382528994508814) (lf 2483134469)) (node (lf 319523) (lf 1080947480969371672) (lf 9445669823322025230406) (lf 319523)) (node (lf 12953575611) (lf 1135017068803883080) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079461) (lf 135803645329440) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 11611119757) (lf 3318163) (lf 882786895388737556) (lf 11611119757)) (node (lf 128105521160357) (lf 774711505353768988) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120437257) (lf 9298167918430513791028) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803241) (lf 1112518863621029958) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 6641530511650192507012) (lf 3244337) (lf 114359544709146) (lf 6641530511650192507012)) (node (lf 93091568025196665124454420) (lf 9298059818845317169180) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134419) (lf 9372026963314640552008) (lf 14430134419) (lf 14430134419)) (node (lf 8657969261) (lf 7231862342004387381256) (lf 8657969261) (lf 8657969261))) (node (node (lf 1946378253) (lf 3342685) (lf 103365099356196) (lf 1946378253)) (node (lf 67624059232283) (lf 8412526037910170271784) (lf 67624059232283) (lf 67624059232283)) (node (lf 105785658223678075989245982) (lf 1112503466565697548) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 1040503) (lf 8707556834106585333772) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1006706695) (lf 70927023808577) (lf 936826793187606542) (lf 1006706695)) (node (lf 99517413499043) (lf 7822131139562495524888) (lf 127557308317776) (lf 99517413499043)) (node (lf 4362543137) (lf 1144037462198173792) (lf 4362543137) (lf 4362543137)) (node (lf 131407277777123) (lf 891811143516471332) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14026907785) (lf 3260685) (lf 8191237155624174780436) (lf 14026907785)) (node (lf 130304812884133) (lf 900814493943660572) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044949476249731208) (lf 9150666026733141884986) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941613) (lf 15839158380) (lf 1941613) (lf 1941613))) (node (node (lf 10671546515) (lf 3440955) (lf 891802890870751264) (lf 10671546515)) (node (lf 417831) (lf 9371972895929856196636) (lf 417831) (lf 417831)) (node (lf 1098995421161226388) (lf 9298185957018279116896) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153054011731837160) (lf 8707745983091911983112) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 846763051944411276) (lf 3457383) (lf 129753378816036) (lf 846763051944411276)) (node (lf 33539064504349) (lf 9371810772940340330536) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329633) (lf 882803942785318926) (lf 70925010329633) (lf 70925010329633)) (node (lf 141303956185273) (lf 7674584201973245181964) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 13355901063) (lf 116061638501487749844697152) (lf 8781496933888400261134) (lf 13355901063)) (node (lf 8412526040113556504708) (lf 7379481339386699038744) (lf 129757942218856) (lf 8412526040113556504708)) (node (lf 11953940565910847266882) (lf 9297996778346138517550) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 57731273498665) (lf 12617932860) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403111059) (lf 3326231) (lf 130851816718356) (lf 10403111059)) (node (lf 7449468943) (lf 8486285986010308657180) (lf 7449468943) (lf 7449468943)) (node (lf 7449747535) (lf 8412724209487914467392) (lf 7449747535) (lf 7449747535)) (node (lf 15906676909) (lf 630578716770140168) (lf 15906676909) (lf 15906676909))) (node (node (lf 84122774184073) (lf 3293509) (lf 13153894432) (lf 84122774184073)) (node (lf 1564823) (lf 1008900885134966814) (lf 1564823) (lf 1564823)) (node (lf 9076798001593970114710) (lf 9298276037806919712880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023651) (lf 8781650052977196253192) (lf 2023651) (lf 2023651))) (node (node (lf 52228882915343) (lf 3457393) (lf 127555966140476) (lf 52228882915343)) (node (lf 103916399665309) (lf 9298185926231953539112) (lf 103916399665309) (lf 103916399665309)) (node (lf 106993846205060452603936802) (lf 12013699092) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 17114816699) (lf 8560172032700990390284) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1204357) (lf 1153060609606910140) (lf 140746884644876) (lf 1204357)) (node (lf 53328528777241) (lf 3416479) (lf 8707863109667572662340) (lf 53328528777241)) (node (lf 9298023808193998979228) (lf 1135009372222488634) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 107598678076773038304280644) (lf 1062934182441615386) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 92919001325701) (lf 9482770506747171700960) (lf 140747018862606) (lf 92919001325701)) (node (lf 3825541157) (lf 9372062965723380514840) (lf 3825541157) (lf 3825541157)) (node (lf 117661167575174) (lf 7379535397975390371892) (lf 117661167575174) (lf 117661167575174)) (node (lf 136904835916005) (lf 1071964475467087940) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 99516339626131) (lf 3375401) (lf 7305757414586021543962) (lf 99516339626131)) (node (lf 417827) (lf 7379562406379015110684) (lf 417827) (lf 417827)) (node (lf 1843409) (lf 9298167929425630068808) (lf 1843409) (lf 1843409)) (node (lf 139654017630382) (lf 8707529810309797806088) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 102265185861787) (lf 3277139) (lf 15570108448) (lf 102265185861787)) (node (lf 16711622837) (lf 1008900885806055464) (lf 16711622837) (lf 16711622837)) (node (lf 1567320846488993820) (lf 1062924286836965384) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 16980582645) (lf 8191020978444014092300) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 4630814725) (lf 9445881521099734106334) (lf 8707529813608332689422) (lf 4630814725)) (node (lf 15235080355) (lf 1080987063388209219) (lf 130855172161606) (lf 15235080355)) (node (lf 12819325103) (lf 1026937274816561236) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229092) (lf 2023456) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1215997190170861574) (lf 3383707) (lf 1044916484389994516) (lf 1215997190170861574)) (node (lf 1044936279962468516) (lf 7379454319987958022172) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12101532530700077023240) (lf 7379562422871689527354) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 8855486620552901755048) (lf 13960110160) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7822230220957683957892) (lf 3391797) (lf 8781587012478017601562) (lf 7822230220957683957892)) (node (lf 134702591025317) (lf 8855392004271011168284) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704933397) (lf 8412724220483030745172) (lf 5704933397) (lf 5704933397)) (node (lf 8657969233) (lf 8707601867903835865096) (lf 8657969233) (lf 8657969233))) (node (node (lf 2214830101) (lf 3342687) (lf 8191237164420267802660) (lf 2214830101)) (node (lf 94905178124558541550665754) (lf 7084387486198430908456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699579551) (lf 16577036300) (lf 140202699579551) (lf 140202699579551)) (node (lf 2089207) (lf 882782497342226444) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1543626759) (lf 70926889590897) (lf 1071934784021987342) (lf 1543626759)) (node (lf 95119098552453) (lf 8264898033328603856920) (lf 8560289163674697580624) (lf 95119098552453)) (node (lf 141300197728441) (lf 1117024660526923888) (lf 141300197728441) (lf 141300197728441)) (node (lf 128108608413863) (lf 11006828580) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13959807112) (lf 3211535) (lf 7674737328758622568468) (lf 13959807112)) (node (lf 129754989961380) (lf 1026915283510263836) (lf 129754989961380) (lf 129754989961380)) (node (lf 876611) (lf 7896107289032050409536) (lf 876611) (lf 876611)) (node (lf 13429788193594314408036) (lf 17181335680) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14429642887) (lf 3277117) (lf 1062939679260966944) (lf 14429642887)) (node (lf 319511) (lf 9298239962830412316700) (lf 319511) (lf 319511)) (node (lf 52232641372183) (lf 9372026976508780085344) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153054011597586640) (lf 8560181037701221892104) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 846763051944411276) (lf 3309929) (lf 7305793462074738245692) (lf 846763051944411276)) (node (lf 68723839311925) (lf 8855337967672552390696) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010214945) (lf 9529876494) (lf 70925010214945) (lf 70925010214945)) (node (lf 1121531563521933496) (lf 8707601870102859120652) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 40134925950983) (lf 141304359002305) (lf 8560172033800502018062) (lf 40134925950983)) (node (lf 6912548903) (lf 8855301930079440338968) (lf 140753327095916) (lf 6912548903)) (node (lf 14295834821) (lf 8412616113201252728878) (lf 14295834821) (lf 14295834821)) (node (lf 66527500755017) (lf 1071960072789655603) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1220629) (lf 3522841) (lf 9445777882225291624468) (lf 1220629)) (node (lf 104465350049934) (lf 9371729701549977747484) (lf 104465350049934) (lf 104465350049934)) (node (lf 5302181903) (lf 9298167925027583557696) (lf 5302181903) (lf 5302181903)) (node (lf 69826572574823) (lf 76974940848136) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 101165338640532) (lf 3227975) (lf 1071964470836232224) (lf 101165338640532)) (node (lf 2023575) (lf 7379562407478526738462) (lf 2023575) (lf 2023575)) (node (lf 745499) (lf 129754385539180) (lf 745499) (lf 745499)) (node (lf 2056371) (lf 6051171644292049518604) (lf 2056371) (lf 2056371))) (node (node (lf 122606218076311) (lf 3424627) (lf 7674737355146901635140) (lf 122606218076311)) (node (lf 139100906021021) (lf 9150666016837537234984) (lf 139100906021021) (lf 139100906021021)) (node (lf 126459139874978) (lf 1062930883168067604) (lf 126459139874978) (lf 126459139874978)) (node (lf 68727732019261) (lf 7674737324360576057356) (lf 68727732019261) (lf 68727732019261)))))) (node (node (node (node (node (lf 155653) (lf 8389500989) (lf 9445624755439914237964) (lf 155653)) (node (lf 122608365592719) (lf 3375481) (lf 114362363281476) (lf 122608365592719)) (node (lf 139101174472877) (lf 9372080988917983051816) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930162520101) (lf 806234503587856410) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 9740205152082650513412) (lf 141304358772929) (lf 8191246159524894654478) (lf 9740205152082650513412)) (node (lf 15503532199) (lf 9371846792941266337816) (lf 9445795942803289505896) (lf 15503532199)) (node (lf 1026937276696404100) (lf 9371846805035894243374) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 62129454227497) (lf 936856486645727300) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 46732801187861) (lf 3359007) (lf 882790193923620890) (lf 46732801187861)) (node (lf 7583686697) (lf 8855247889082935050268) (lf 7583686697) (lf 7583686697)) (node (lf 62127843434569) (lf 9298239982621621616704) (lf 62127843434569) (lf 62127843434569)) (node (lf 110621361578709332567834670) (lf 639585916024897544) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 32437673631771) (lf 3195211) (lf 1044943972181000224) (lf 32437673631771)) (node (lf 3825639449) (lf 8265096195010743402526) (lf 3825639449) (lf 3825639449)) (node (lf 8389402715) (lf 738665109102297096) (lf 8389402715) (lf 8389402715)) (node (lf 2007157) (lf 8190993956846249820172) (lf 2007157) (lf 2007157)))) (node (node (node (lf 89070240841860) (lf 115457138711704186634747966) (lf 8781695091172493295628) (lf 89070240841860)) (node (lf 10625756967207516225564) (lf 3383707) (lf 8781713136357328388164) (lf 10625756967207516225564)) (node (lf 8523358271) (lf 1116998272247857216) (lf 8523358271) (lf 8523358271)) (node (lf 130307497681061) (lf 103366105989152) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7379454317793297612932) (lf 9482761497348356702400) (lf 9445804900524521013262) (lf 7379454317793297612932)) (node (lf 7046897705) (lf 6862900449926877265948) (lf 7046897705) (lf 7046897705)) (node (lf 44535120453701) (lf 8855301945472603127860) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915945) (lf 16577511494) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 117108525703317) (lf 3195179) (lf 8560172040397571784730) (lf 117108525703317)) (node (lf 1466515) (lf 9150449837458353291292) (lf 1466515) (lf 1466515)) (node (lf 5839167571) (lf 9298185943824139583560) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 7674539163777948139528) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143888236557) (lf 3473751) (lf 1062971565098647584) (lf 18143888236557)) (node (lf 16711622825) (lf 1144008874627416104) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701855) (lf 806229005090111500) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980549845) (lf 693631310576697356) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 10000375941) (lf 2105473) (lf 7674539167076483022862) (lf 10000375941)) (node (lf 10773348927599102173218) (lf 7084252369413516525592) (lf 9445732873716808532038) (lf 10773348927599102173218)) (node (lf 17114325151) (lf 1008923975818674262) (lf 17114325151) (lf 17114325151)) (node (lf 57731273482311) (lf 130849870561312) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 10671480967) (lf 3227913) (lf 8707601874500905631764) (lf 10671480967)) (node (lf 7181131823) (lf 8855193845887406506012) (lf 7181131823) (lf 7181131823)) (node (lf 128106595147913) (lf 9298059835337991585850) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742819) (lf 1044949474772582480) (lf 7315742819) (lf 7315742819))) (node (node (lf 5838659603) (lf 3359031) (lf 130852219371546) (lf 5838659603)) (node (lf 9002857885867424759972) (lf 9150593952646429409308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 9298185950421209350228) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363561) (lf 8191201120230085984264) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1946329101) (lf 3375461) (lf 8707755005684329529380) (lf 1946329101)) (node (lf 1126004373065261234) (lf 9297996775047603634216) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139652943757470) (lf 98415820406798) (lf 139652943757470) (lf 139652943757470)) (node (lf 113643749955258445950943288) (lf 1044912086343483404) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 9597689991) (lf 70926889394241) (lf 8191093037137563779086) (lf 9597689991)) (node (lf 125906229502117) (lf 864785696656195608) (lf 8781713142954398154832) (lf 125906229502117)) (node (lf 140750441906360) (lf 1144052855360962684) (lf 140750441906360) (lf 140750441906360)) (node (lf 9076843046387410583718) (lf 1062947929356861476) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5570207763) (lf 3391763) (lf 114359142055956) (lf 5570207763)) (node (lf 385063) (lf 1144008873822109724) (lf 385063) (lf 385063)) (node (lf 1712269) (lf 9150485886046581620800) (lf 1712269) (lf 1712269)) (node (lf 16175177957) (lf 1071984262045827123) (lf 16175177957) (lf 16175177957))) (node (node (lf 18143619751945) (lf 3440961) (lf 999902477677985824) (lf 18143619751945)) (node (lf 1515687) (lf 7084306415907579953182) (lf 1515687) (lf 1515687)) (node (lf 122609976631447) (lf 9150621013826612281444) (lf 122609976631447) (lf 122609976631447)) (node (lf 111830139851395718072385586) (lf 122054918258696) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 34636831121435) (lf 3309933) (lf 7674737350748855124028) (lf 34636831121435)) (node (lf 11658900734477227950108) (lf 8855446054063609479208) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 17181712606) (lf 135799618404372) (lf 17181712606) (lf 17181712606)) (node (lf 8389615707) (lf 8560136003903971360780) (lf 8389615707) (lf 8389615707))))) (node (node (node (node (lf 286727) (lf 139105067180221) (lf 8707800028486463782924) (lf 286727)) (node (lf 18144022470681) (lf 3473785) (lf 9445669822222513602628) (lf 18144022470681)) (node (lf 139100905971869) (lf 1008901985586118702) (lf 139100905971869) (lf 139100905971869)) (node (lf 59930430971941) (lf 891797393312735258) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 11342520455) (lf 141304224686305) (lf 8707800029585975410702) (lf 11342520455)) (node (lf 15503581351) (lf 9150593950447406153752) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768226848834) (lf 9150593962542034059310) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642313) (lf 16577495108) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 83418980840616371656237074) (lf 3277089) (lf 1044919782924877850) (lf 83418980840616371656237074)) (node (lf 167133283991592) (lf 7379535384781250838556) (lf 167133283991592) (lf 167133283991592)) (node (lf 1513271052884099144) (lf 9372081002112122585152) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 132507192058031) (lf 8707502788712033533960) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10404369013426501156891) (lf 3178833) (lf 13959299104) (lf 10404369013426501156891)) (node (lf 8120705081) (lf 9298239963929923944478) (lf 8120705081) (lf 8120705081)) (node (lf 6510256157) (lf 936823494652878856) (lf 6510256157) (lf 6510256157)) (node (lf 8121131061) (lf 666609712812425228) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 2483101701) (lf 141304358985967) (lf 5682263785514463297550) (lf 2483101701)) (node (lf 2617548835) (lf 3506559) (lf 8560226107782356140102) (lf 2617548835)) (node (lf 4228243487) (lf 1026930677746794568) (lf 4228243487) (lf 4228243487)) (node (lf 134705812644037) (lf 108863664209952) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 17985404941) (lf 3227907) (lf 84672327663636) (lf 17985404941)) (node (lf 128104447402149) (lf 8264852999531353325596) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453641) (lf 9298059832039456702516) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789388457) (lf 1062958370958917683) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 99516339626117) (lf 3326251) (lf 108861986488346) (lf 99516339626117)) (node (lf 93091568025198314593337380) (lf 8486403079600620503068) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102157552558725185994768402) (lf 9371981927318366765128) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129722695761) (lf 891787497707929608) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 33537051025429) (lf 3195229) (lf 1071986461069115424) (lf 33537051025429)) (node (lf 4228358203) (lf 9297942731852075089960) (lf 4228358203) (lf 4228358203)) (node (lf 105785658228184424664186958) (lf 806234502648332300) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16443416757) (lf 7674539165976971395084) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13221798021) (lf 70927023841345) (lf 846754799298019342) (lf 13221798021)) (node (lf 95119098552483) (lf 774706007527112728) (lf 8781713137456840015942) (lf 95119098552483)) (node (lf 4362575905) (lf 1080987067414872160) (lf 4362575905) (lf 4362575905)) (node (lf 108203214782563847118798886) (lf 882803944261713956) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9597722761) (lf 3178765) (lf 7305793440084505690132) (lf 9597722761)) (node (lf 163834346553378) (lf 810742501396086812) (lf 163834346553378) (lf 163834346553378)) (node (lf 936859236700815496) (lf 9298113878533520130106) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 909419) (lf 15570722920) (lf 909419) (lf 909419))) (node (node (lf 10671562903) (lf 3522871) (lf 9445777885523826507802) (lf 10671562903)) (node (lf 466995) (lf 8855464061865049227292) (lf 466995) (lf 466995)) (node (lf 134154714497220) (lf 9372081013107238862932) (lf 134154714497220) (lf 134154714497220)) (node (lf 132507057856721) (lf 7674728314962298044424) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 103914386186389) (lf 3359079) (lf 8707800041680603316260) (lf 103914386186389)) (node (lf 35738222026805) (lf 8855301938875533361192) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510338081) (lf 738668412200583182) (lf 6510338081) (lf 6510338081)) (node (lf 141303956283625) (lf 6936714439023520940044) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 10134610055) (lf 70926084087873) (lf 9445471634152094990350) (lf 10134610055)) (node (lf 8412526040113757855906) (lf 1080958478770372632) (lf 129757271130206) (lf 8412526040113757855906)) (node (lf 811075) (lf 9297969756748374245422) (lf 811075) (lf 811075)) (node (lf 62129454243941) (lf 882808889044140092) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10134659219) (lf 3293461) (lf 122055723565076) (lf 10134659219)) (node (lf 3154436111) (lf 7895990175650529263644) (lf 3154436111) (lf 3154436111)) (node (lf 129756332327052) (lf 8855392024062220468288) (lf 129756332327052) (lf 129756332327052)) (node (lf 16175177901) (lf 1153052358504087662) (lf 16175177901) (lf 16175177901))) (node (node (lf 10330428900450345598996) (lf 3195205) (lf 1153024867290284064) (lf 10330428900450345598996)) (node (lf 1466535) (lf 900814494077878302) (lf 1466535) (lf 1466535)) (node (lf 1108007568553951382) (lf 9298240003512342544486) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007251) (lf 140746616209416) (lf 2007251) (lf 2007251))) (node (node (lf 34636831121423) (lf 3285391) (lf 8707755018878469062716) (lf 34636831121423)) (node (lf 106115557187741) (lf 8486529186987256873000) (lf 106115557187741) (lf 106115557187741)) (node (lf 1859683) (lf 882786898811584532) (lf 1859683) (lf 1859683)) (node (lf 8255266875) (lf 7305793435686459179020) (lf 8255266875) (lf 8255266875))))) (node (node (node (node (lf 548899) (lf 139104664527037) (lf 127552744914956) (lf 548899)) (node (lf 53328528793625) (lf 3219847) (lf 130855037943876) (lf 53328528793625)) (node (lf 9298023808194401697948) (lf 1135006073687605300) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 64328745918501) (lf 10335182874) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 10268778629) (lf 141303956250817) (lf 127552879132686) (lf 10268778629)) (node (lf 2751782949) (lf 9298239960631389061144) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 9298276001523035996206) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487820840) (lf 1044942877702815812) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 86321931657363) (lf 3227941) (lf 90170288537626) (lf 86321931657363)) (node (lf 1466419) (lf 9150422815860589019164) (lf 1466419) (lf 1466419)) (node (lf 16174948553) (lf 8486511190180933402696) (lf 16174948553) (lf 16174948553)) (node (lf 131957436235950) (lf 7305577260705321746440) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 102815008776339) (lf 3293521) (lf 1071971067906097184) (lf 102815008776339)) (node (lf 12953526453) (lf 864785697729937448) (lf 12953526453) (lf 12953526453)) (node (lf 1567305452923551772) (lf 1044933528968298504) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 7852564565) (lf 7305577262904345001996) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 4630618117) (lf 140204578824415) (lf 7231790287708884205582) (lf 4630618117)) (node (lf 811043) (lf 756690503801831452) (lf 122059079008326) (lf 811043)) (node (lf 12953575599) (lf 1144024268058640456) (lf 12953575599) (lf 12953575599)) (node (lf 130307497435301) (lf 417824) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1286285) (lf 3514795) (lf 891794094777696276) (lf 1286285)) (node (lf 128104447385737) (lf 6420223628153316507676) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 8855464075059188760628) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835670185) (lf 1112519963132674118) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7822122132367603810436) (lf 3309873) (lf 8191291202118238208026) (lf 7822122132367603810436)) (node (lf 103916265447589) (lf 9371846795140289593372) (lf 103916265447589) (lf 103916265447589)) (node (lf 117661972979858) (lf 9298276015816687157320) (lf 117661972979858) (lf 117661972979858)) (node (lf 7584194641) (lf 7305649318299359805448) (lf 7584194641) (lf 7584194641))) (node (node (lf 4093878299) (lf 3162463) (lf 7305793448880598712356) (lf 4093878299)) (node (lf 4228341787) (lf 8855247895680004816936) (lf 4228341787) (lf 4228341787)) (node (lf 140202833862871) (lf 9395658764) (lf 140202833862871) (lf 140202833862871)) (node (lf 974951) (lf 9445426597056309575692) (lf 974951) (lf 974951)))) (node (node (node (lf 1543577607) (lf 70927023743073) (lf 9529720846) (lf 1543577607)) (node (lf 125905692565667) (lf 8264852997332330070040) (lf 129756331606096) (lf 125905692565667)) (node (lf 8657575969) (lf 1035953270164340836) (lf 8657575969) (lf 8657575969)) (node (lf 128108608643271) (lf 936838887815667748) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 9530605704) (lf 3293453) (lf 8560172037099036901396) (lf 9530605704)) (node (lf 130303739076749) (lf 954857689472204828) (lf 130303739076749) (lf 130303739076749)) (node (lf 745551) (lf 9298239979323086733370) (lf 745551) (lf 745551)) (node (lf 68727060930667) (lf 15838666860) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14429642899) (lf 3522875) (lf 936838887815544864) (lf 14429642899)) (node (lf 417815) (lf 8855473069064303984668) (lf 417815) (lf 417815)) (node (lf 134154714382484) (lf 8855473106447699329120) (lf 134154714382484) (lf 134154714382484)) (node (lf 1085498367919587536) (lf 8781532959386884407304) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 86321998758028) (lf 3506535) (lf 130852890460196) (lf 86321998758028)) (node (lf 68723570860085) (lf 8265042157312772997160) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838161) (lf 882783600276701198) (lf 8657838161) (lf 8657838161)) (node (lf 1153058410315284712) (lf 90169349013516) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 13356032135) (lf 141304359002361) (lf 7305793436785970806798) (lf 13356032135)) (node (lf 8412526040113757855876) (lf 7379562404179991855128) (lf 130857453863016) (lf 8412526040113757855876)) (node (lf 11953868501719538221060) (lf 7379562416274619760686) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66528037642343) (lf 12617441340) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161207443) (lf 3375385) (lf 140747421515796) (lf 14161207443)) (node (lf 7449468943) (lf 8855220867485170778140) (lf 7449468943) (lf 7449468943)) (node (lf 5436465167) (lf 8486511185782886891584) (lf 5436465167) (lf 5436465167)) (node (lf 16980484269) (lf 6936606350433440595976) (lf 16980484269) (lf 16980484269))) (node (node (lf 101715094446217) (lf 3342661) (lf 999906875724562464) (lf 101715094446217)) (node (lf 2023615) (lf 1135001674701570078) (lf 2023615) (lf 2023615)) (node (lf 778331) (lf 9372063014101892137072) (lf 778331) (lf 778331)) (node (lf 2023635) (lf 8707908112678497615880) (lf 2023635) (lf 2023635))) (node (node (lf 86440483642843358226989070) (lf 3482023) (lf 129754989428796) (lf 86440483642843358226989070)) (node (lf 139100906021045) (lf 8855473075661373751336) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504023779) (lf 9933086740) (lf 15504023779) (lf 15504023779)) (node (lf 139654890217658) (lf 8707745985290935238668) (lf 139654890217658) (lf 139654890217658))))) (node (node (node (node (lf 1335429) (lf 1139548161054703804) (lf 8560289126291302236172) (lf 1335429)) (node (lf 53330676293661) (lf 3441021) (lf 8781650085962545086532) (lf 53330676293661)) (node (lf 1564735) (lf 900825490133680192) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 1071941381091909658) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11342651529) (lf 9482770506747171700928) (lf 8707908115977032499214) (lf 11342651529)) (node (lf 2751766537) (lf 9372080980121890029592) (lf 2751766537) (lf 2751766537)) (node (lf 126457260597382) (lf 8264979113515059462196) (lf 126457260597382) (lf 126457260597382)) (node (lf 128108608659657) (lf 1153029268759904324) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 117108525670547) (lf 3408169) (lf 103364428267546) (lf 117108525670547)) (node (lf 417811) (lf 7822284264148849655836) (lf 417811) (lf 417811)) (node (lf 1974481) (lf 9371954905720602493000) (lf 1974481) (lf 1974481)) (node (lf 1974385) (lf 6051225685288554807304) (lf 1974385) (lf 1974385))) (node (node (lf 102265051635858) (lf 3342675) (lf 15838576672) (lf 102265051635858)) (node (lf 12953526441) (lf 1026915284315570216) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 666609714087493644) (lf 1826911) (lf 1826911)) (node (lf 16712114405) (lf 8559955859918876213260) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 9463472261) (lf 9445881521099734106302) (lf 8781316789903305113614) (lf 9463472261)) (node (lf 1017911383462019235) (lf 5829873772398985314328) (lf 140750776959046) (lf 1017911383462019235)) (node (lf 12819325087) (lf 1080980470345105492) (lf 12819325087) (lf 12819325087)) (node (lf 8707908163813707907236) (lf 122052099334176) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1216014782356905990) (lf 3424519) (lf 1062930883167911956) (lf 1216014782356905990)) (node (lf 1044928033423917192) (lf 7822176177757792567324) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147973) (lf 8265006138411358617658) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150634525732254580904) (lf 13959618640) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7822230220957885309060) (lf 3424565) (lf 9445669799132769419290) (lf 7822230220957885309060)) (node (lf 103915996881045) (lf 8265105201110486532124) (lf 103915996881045) (lf 103915996881045)) (node (lf 46734814781461) (lf 8855446078252865290324) (lf 46734814781461) (lf 46734814781461)) (node (lf 111225898279995991999184976) (lf 8781388844198808289288) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 33537319477261) (lf 3490145) (lf 8707745998485074772004) (lf 33537319477261)) (node (lf 105016045559963) (lf 7379535391378320605224) (lf 105016045559963) (lf 105016045559963)) (node (lf 139653010940118) (lf 1044933529236733964) (lf 139653010940118) (lf 139653010940118)) (node (lf 2023655) (lf 891789696731185164) (lf 2023655) (lf 2023655)))) (node (node (node (lf 2617368583) (lf 70926889590881) (lf 1152999578522615822) (lf 2617368583)) (node (lf 125905692598437) (lf 8855193843688383250456) (lf 8707863116264642429008) (lf 125905692598437)) (node (lf 106115624304824) (lf 1135039059036438640) (lf 106115624304824) (lf 106115624304824)) (node (lf 131407143526599) (lf 16577232932) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 13959790728) (lf 3244303) (lf 108861583835156) (lf 13959790728)) (node (lf 129753983254668) (lf 1035922482765021212) (lf 129753983254668) (lf 129753983254668)) (node (lf 876635) (lf 8265042170506912530496) (lf 876635) (lf 876635)) (node (lf 1639371844329750628) (lf 17180917879) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 7895918115861830975622) (lf 3309885) (lf 1071946878649925664) (lf 7895918115861830975622)) (node (lf 974871) (lf 9372026939125384740892) (lf 974871) (lf 974871)) (node (lf 12618104422856248672278) (lf 9298276029010826690656) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974965) (lf 8707754990291166740488) (lf 974965) (lf 974965))) (node (node (lf 103364630315148) (lf 3178861) (lf 107764756545596) (lf 103364630315148)) (node (lf 68723839311901) (lf 9150485872852442087464) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450596896) (lf 1044933529370951694) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1153058410315186360) (lf 7231970430594467725324) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 40134925950981) (lf 141304358969585) (lf 8707745986390446866446) (lf 40134925950981)) (node (lf 6912598055) (lf 9298023787849274884120) (lf 140753461313646) (lf 6912598055)) (node (lf 15369576645) (lf 8486403089496225153070) (lf 15369576645) (lf 15369576645)) (node (lf 66527500754985) (lf 891820483057057843) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 46730922074131) (lf 3162395) (lf 8781713109969049321492) (lf 46730922074131)) (node (lf 130854635823270) (lf 6862999529118679597084) (lf 130854635823270) (lf 130854635823270)) (node (lf 7449862223) (lf 9371954901322555981888) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897071) (lf 8190984947447971807240) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 828746454143238280) (lf 3375433) (lf 1153029265336860704) (lf 828746454143238280)) (node (lf 9076653869361316282518) (lf 8265006123018195828766) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376087635) (lf 693629112828510216) (lf 6376087635) (lf 6376087635)) (node (lf 1859795) (lf 7231763265011608305676) (lf 1859795) (lf 1859795))) (node (node (lf 105014032031887) (lf 3473779) (lf 108864805060676) (lf 105014032031887)) (node (lf 106115557138605) (lf 9298239969427482083368) (lf 106115557138605) (lf 106115557138605)) (node (lf 1876069) (lf 1062930883906732052) (lf 1876069) (lf 1876069)) (node (lf 8658067565) (lf 108861046964236) (lf 8658067565) (lf 8658067565)))))) (node (node (node (node (node (lf 286725) (lf 114852675792889672658419772) (lf 114358605185036) (lf 286725)) (node (lf 855771350710796430) (lf 3408249) (lf 8191291225207982391364) (lf 855771350710796430)) (node (lf 139101174472861) (lf 864786797510000686) (lf 139101174472861) (lf 139101174472861)) (node (lf 55531981545509) (lf 846761396367941658) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 9740205152083657170950) (lf 141304224751857) (lf 8707754993589701623822) (lf 9740205152083657170950)) (node (lf 11745419427) (lf 8265096191712208519192) (lf 11745419427) (lf 11745419427)) (node (lf 1630279) (lf 8265096203806836424750) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 13153894451) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 46732801122309) (lf 3440927) (lf 891797393312579610) (lf 46732801122309)) (node (lf 7583834159) (lf 9150395794262824747036) (lf 7583834159) (lf 7583834159)) (node (lf 62128917192783) (lf 9372026958916594040896) (lf 62128917192783) (lf 62128917192783)) (node (lf 110620845065368920025317422) (lf 6051171642093026263048) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 32437673615379) (lf 3260747) (lf 1062958370958917664) (lf 32437673615379)) (node (lf 8120639541) (lf 9298113863140357341214) (lf 8120639541) (lf 8120639541)) (node (lf 8389353557) (lf 806234502379896840) (lf 8389353557) (lf 8389353557)) (node (lf 8389599349) (lf 8559928838321111941132) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1089541) (lf 115457138711704186634616894) (lf 9445777877827245113356) (lf 1089541)) (node (lf 10625756967207516225560) (lf 3408255) (lf 9445795923012080205892) (lf 10625756967207516225560)) (node (lf 4228341807) (lf 1135012670757371968) (lf 4228341807) (lf 4228341807)) (node (lf 125909316706469) (lf 107756703342624) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155085) (lf 3162371) (lf 6936669407425293664276) (lf 1155085)) (node (lf 7046766601) (lf 7084261378811794538524) (lf 7046766601) (lf 7046766601)) (node (lf 57729259987013) (lf 9298023803242437673012) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608430249) (lf 999907975236206643) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 99516071190661) (lf 3244331) (lf 8707745992987516633114) (lf 99516071190661)) (node (lf 1482805) (lf 9298023790048298139676) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 9371972920119112007752) (lf 6107603027) (lf 6107603027)) (node (lf 7584211049) (lf 84671522357256) (lf 7584211049) (lf 7584211049))) (node (node (lf 33537319477275) (lf 3490135) (lf 1062977062656868384) (lf 33537319477275)) (node (lf 16711622809) (lf 7379481348182792060968) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451415) (lf 1112473779751305228) (lf 69825364451415) (lf 69825364451415)) (node (lf 16980549813) (lf 6936669403027247153164) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 11074117765) (lf 70927023841401) (lf 84671925010446) (lf 11074117765)) (node (lf 10773348921001831055364) (lf 7822122132363240767512) (lf 8707908146763358076998) (lf 10773348921001831055364)) (node (lf 1581121) (lf 1144031964640034902) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 140746078707744) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 11745222791) (lf 3260681) (lf 7231970434992514236436) (lf 11745222791)) (node (lf 163831125229602) (lf 9150341751067296202780) (lf 163831125229602) (lf 163831125229602)) (node (lf 128106595131529) (lf 9371846811632964010042) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255283307) (lf 1112518864292118608) (lf 8255283307) (lf 8255283307))) (node (node (lf 5838725143) (lf 3408183) (lf 140747824168986) (lf 5838725143)) (node (lf 9002857885867424759956) (lf 9298167905236374257692) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308434414017740820) (lf 9298239993616737894484) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507192074449) (lf 8560136001704948105224) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 4093878293) (lf 3391845) (lf 9445624768634053771300) (lf 4093878293)) (node (lf 9224227824150620029082) (lf 7379562412976084877352) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 78073311789070) (lf 1843297) (lf 1843297)) (node (lf 13872528070710259515448) (lf 1062926485121400844) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 10134560903) (lf 70926621089889) (lf 8560027918612425900046) (lf 10134560903)) (node (lf 125905692565637) (lf 900814493675225112) (lf 9445795929609149972560) (lf 125905692565637)) (node (lf 565315) (lf 6862999539014284247086) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 1071946878650048548) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1812127763) (lf 3195157) (lf 8191291198819703324692) (lf 1812127763)) (node (lf 516143) (lf 7084333436405832597532) (lf 516143) (lf 516143)) (node (lf 1941701) (lf 9298059838636526469184) (lf 1941701) (lf 1941701)) (node (lf 132507057823917) (lf 1153049059969204328) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 31338296188949) (lf 3522881) (lf 1044938474622779424) (lf 31338296188949)) (node (lf 1515671) (lf 7379454321087469649950) (lf 1515671) (lf 1515671)) (node (lf 118211661586583) (lf 9150666049822886068324) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023669) (lf 127552476479496) (lf 2023669) (lf 2023669))) (node (node (lf 52229017165851) (lf 3342701) (lf 108864268189756) (lf 52229017165851)) (node (lf 11658900736126696718364) (lf 9150593959243499175976) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 140752589668560) (lf 846775146168942612) (lf 140752589668560) (lf 140752589668560)) (node (lf 8389615675) (lf 8707709956493916209164) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 548871) (lf 141304224719085) (lf 8781587004781436207116) (lf 548871)) (node (lf 35736342749213) (lf 3506553) (lf 122058944790596) (lf 35736342749213)) (node (lf 139100905906333) (lf 1080959579624177710) (lf 139100905906333) (lf 139100905906333)) (node (lf 64328477483077) (lf 936833390257528858) (lf 64328477483077) (lf 64328477483077))) (node (node (lf 13490004103) (lf 141304224686273) (lf 8781587005880947834894) (lf 13490004103)) (node (lf 15503515783) (lf 9298167903037351002136) (lf 15503515783) (lf 15503515783)) (node (lf 98530627489893313900199942) (lf 9298167915131978907694) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642281) (lf 999906875724562483) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 83418980840614172431630340) (lf 3293473) (lf 1062934181702795290) (lf 83418980840614172431630340)) (node (lf 167133284139054) (lf 8264979100320919928860) (lf 167133284139054) (lf 167133284139054)) (node (lf 1513271053890756686) (lf 8412670170690432434248) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 140203907735727) (lf 8781289765007005958152) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10404369013426366930962) (lf 3211601) (lf 999913472794427424) (lf 10404369013426366930962)) (node (lf 3825541145) (lf 9372026940224896368670) (lf 3825541145) (lf 3825541145)) (node (lf 8389402653) (lf 936823497270362120) (lf 8389402653) (lf 8389402653)) (node (lf 8389566565) (lf 6051198665889813790732) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 4630585349) (lf 141304358887647) (lf 666610812324053006) (lf 4630585349)) (node (lf 303139) (lf 3277185) (lf 8707800060372300988486) (lf 303139)) (node (lf 8523341871) (lf 1080973873275338824) (lf 8523341871) (lf 8523341871)) (node (lf 134705812644005) (lf 114354578415648) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 147336437276676) (lf 3252619) (lf 9445426601454356086804) (lf 147336437276676)) (node (lf 128104447402121) (lf 9150296715071022415900) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 9371846808334429126708) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899593) (lf 1062958375723958342) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117110136348821) (lf 3178801) (lf 8707755000186771390490) (lf 117110136348821)) (node (lf 93091568025198314593337364) (lf 8855337961075482624028) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 9150666034429723279432) (lf 14430150867) (lf 14430150867)) (node (lf 7584194665) (lf 9127067656) (lf 7584194665) (lf 7584194665))) (node (node (lf 1946378261) (lf 3277149) (lf 1153051255569743904) (lf 1946378261)) (node (lf 34638710399003) (lf 6862999535715749363752) (lf 34638710399003) (lf 34638710399003)) (node (lf 105784551419033653416149022) (lf 882803942651101196) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9298276040562678857908) (lf 84671790792716) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 7231862348606289805445) (lf 70927023808625) (lf 882783596853854222) (lf 7231862348606289805445)) (node (lf 99517145063587) (lf 7084261376612771282968) (lf 9445795924111591833670) (lf 99517145063587)) (node (lf 8657575997) (lf 1117015864433901664) (lf 8657575997) (lf 8657575997)) (node (lf 108203214755541699262988326) (lf 882795694904606756) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14026924173) (lf 3195149) (lf 7674728321559367811092) (lf 14026924173)) (node (lf 1342130966965370914) (lf 837764099160358940) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 8560226109437932765320) (lf 9298167921729048674362) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 876643) (lf 15570231400) (lf 876643) (lf 876643))) (node (node (lf 10268893319) (lf 3359035) (lf 8781713113267584204826) (lf 10268893319)) (node (lf 466967) (lf 9150611967044938924060) (lf 466967) (lf 466967)) (node (lf 117112082825364) (lf 8855446079352376918102) (lf 117112082825364) (lf 117112082825364)) (node (lf 141303419347153) (lf 107761266884616) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 103914386186381) (lf 3408231) (lf 122056797306916) (lf 103914386186381)) (node (lf 35738222026781) (lf 9150449844055423057960) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010329681) (lf 1112479277443743758) (lf 70925010329681) (lf 70925010329681)) (node (lf 141303956283577) (lf 7231862344203410636812) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 11208351879) (lf 116061638510497148122693696) (lf 7231970431693979353102) (lf 11208351879)) (node (lf 8412490009117514285188) (lf 1116987275789402136) (lf 130856782774366) (lf 8412490009117514285188)) (node (lf 1613893) (lf 7379535394676855488558) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 891816092325429308) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403094675) (lf 3326229) (lf 127553281785876) (lf 10403094675)) (node (lf 7449468967) (lf 8264925057125391384604) (lf 7449468967) (lf 7449468967)) (node (lf 5436465223) (lf 9298113881832055013440) (lf 5436465223) (lf 5436465223)) (node (lf 16980484325) (lf 5460866824533992112136) (lf 16980484325) (lf 16980484325))) (node (node (lf 10330428896601853558792) (lf 3227973) (lf 891820483057057824) (lf 10330428896601853558792)) (node (lf 1466519) (lf 954857689606422558) (lf 1466519) (lf 1466519)) (node (lf 1108003719927611542) (lf 9372026979807314968678) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007219) (lf 8560289124092278980616) (lf 2007219) (lf 2007219))) (node (node (lf 52229017165839) (lf 3309935) (lf 114361826410556) (lf 52229017165839)) (node (lf 139101174472891) (lf 8855464068462118993960) (lf 139101174472891) (lf 139101174472891)) (node (lf 6913040483) (lf 936830091722645524) (lf 6913040483) (lf 6913040483)) (node (lf 17114833147) (lf 107761535320076) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 9518817198302440767492) (lf 1153060609606975724) (lf 129751768203276) (lf 9518817198302440767492)) (node (lf 53330676293663) (lf 3375485) (lf 140750642741316) (lf 53330676293663)) (node (lf 9298023808194401632412) (lf 864793394579767354) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 59930162274341) (lf 1044919782925033498) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 11342520453) (lf 141303956119745) (lf 129751902421006) (lf 11342520453)) (node (lf 2751782921) (lf 9372026936926361485336) (lf 2751782921) (lf 2751782921)) (node (lf 127007083520135) (lf 9372080992216517935150) (lf 127007083520135) (lf 127007083520135)) (node (lf 108807751488355205487591464) (lf 1044942873676283972) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 99516071190675) (lf 3309861) (lf 8707601877799440515098) (lf 99516071190675)) (node (lf 434227) (lf 9297996768450533867548) (lf 434227) (lf 434227)) (node (lf 1712329) (lf 8855446071655795523656) (lf 1712329) (lf 1712329)) (node (lf 139654084812974) (lf 81372987424776) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 837756402579759250) (lf 3342673) (lf 1153035862406725664) (lf 837756402579759250)) (node (lf 12416622761) (lf 900814494748966952) (lf 12416622761) (lf 12416622761)) (node (lf 1567320846489042972) (lf 1112516660436992008) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 7852564533) (lf 7674512144379207122956) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 2483200005) (lf 140204578824383) (lf 7674512145478718750734) (lf 2483200005)) (node (lf 11208532131) (lf 94568469520412) (lf 127556637229126) (lf 11208532131)) (node (lf 12953575583) (lf 963886880033259604) (lf 12953575583) (lf 12953575583)) (node (lf 134705543946405) (lf 1466400) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1417357) (lf 3547567) (lf 936830091722489876) (lf 1417357)) (node (lf 128105521160329) (lf 6862945485923151052828) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874249) (lf 8855473082258443518004) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052579048063176) (lf 1153030368271532102) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7822230220957885309074) (lf 3326257) (lf 8560226083593100328986) (lf 7822230220957885309074)) (node (lf 103916265447573) (lf 8265096193911231774748) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 9372062992111659581512) (lf 1744981) (lf 1744981)) (node (lf 8657969257) (lf 90169080578056) (lf 8657969257) (lf 8657969257))) (node (node (lf 18143888187405) (lf 3211615) (lf 7674728330355460833316) (lf 18143888187405)) (node (lf 67624193450011) (lf 9150395800859894513704) (lf 67624193450011) (lf 67624193450011)) (node (lf 123710025162911) (lf 12013633548) (lf 123710025162911) (lf 123710025162911)) (node (lf 974935) (lf 738667307118886924) (lf 974935) (lf 974935)))) (node (node (node (lf 2617319431) (lf 70927023743041) (lf 1044913185855111182) (lf 2617319431)) (node (lf 125906229436579) (lf 774711505085333528) (lf 130855843250256) (lf 125906229436579)) (node (lf 96718788228421268288241696) (lf 1117018063457157220) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131407277777095) (lf 11006271524) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 114358739894408) (lf 3326221) (lf 8707745989688981749780) (lf 114358739894408)) (node (lf 130304812884109) (lf 963864888726962204) (lf 130304812884109) (lf 130304812884109)) (node (lf 876623) (lf 9372026955618059157562) (lf 876623) (lf 876623)) (node (lf 68726792478821) (lf 15973376110) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10671546503) (lf 3178813) (lf 11006148640) (lf 10671546503)) (node (lf 516135) (lf 9150620974244193681436) (lf 516135) (lf 516135)) (node (lf 1761367) (lf 9150666047623862812768) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837136) (lf 7674737322161552801800) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 103364630364308) (lf 3539303) (lf 140748495257636) (lf 103364630364308)) (node (lf 68723570860061) (lf 8412616109902717845544) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510223393) (lf 1112496869630050318) (lf 6510223393) (lf 6510223393)) (node (lf 9445854497302812360888) (lf 8191093036038052151308) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1122313) (lf 141304359002353) (lf 107761669537806) (lf 1122313)) (node (lf 1368103) (lf 7822284261949826400280) (lf 140753058660456) (lf 1368103)) (node (lf 11953940559313576148996) (lf 9298023799943902789678) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243913) (lf 16577429564) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14161240211) (lf 3408153) (lf 8707908119275567382548) (lf 14161240211)) (node (lf 131403384938639) (lf 9150368772665060474908) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989319) (lf 8855446067257749012544) (lf 6375989319) (lf 6375989319)) (node (lf 1135039063399366828) (lf 7231754255613330292744) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 828746454143238280) (lf 3162439) (lf 1044942872669356064) (lf 828746454143238280)) (node (lf 1368215) (lf 1144008873956327454) (lf 1368215) (lf 1368215)) (node (lf 745555) (lf 9372081028500401651824) (lf 745555) (lf 745555)) (node (lf 2056419) (lf 8781713103371979554824) (lf 2056419) (lf 2056419))) (node (node (lf 86441664369572064459407374) (lf 3359091) (lf 130854501072956) (lf 86441664369572064459407374)) (node (lf 103916399599773) (lf 9150620980841263448104) (lf 103916399599773) (lf 103916399599773)) (node (lf 15369789603) (lf 16577101844) (lf 15369789603) (lf 15369789603)) (node (lf 2072701) (lf 8781532961585907662860) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1204359) (lf 1153060609204256956) (lf 8707863078881247084556) (lf 1204359)) (node (lf 53330676293657) (lf 3473789) (lf 8707908145663846449220) (lf 53330676293657)) (node (lf 4362592315) (lf 1008911881190768704) (lf 4362592315) (lf 4362592315)) (node (lf 107598678058756990325784612) (lf 90163376324640) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 13490135177) (lf 9482770506747171569856) (lf 8781695092272004923406) (lf 13490135177)) (node (lf 7046766629) (lf 6198817663272125448220) (lf 7046766629) (lf 7046766629)) (node (lf 1035945575462789254) (lf 7379562419573154644020) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108608659625) (lf 936857586157355078) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 117110136283283) (lf 3457321) (lf 8560136011600552755226) (lf 117110136283283)) (node (lf 1482931) (lf 8265006121918684200988) (lf 1482931) (lf 1482931)) (node (lf 15101206729) (lf 8486529204579442917448) (lf 15101206729) (lf 15101206729)) (node (lf 70926084202605) (lf 6936669400828223897608) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 102265185853586) (lf 3490133) (lf 15972810784) (lf 102265185853586)) (node (lf 12953526425) (lf 1080958479844114472) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701915) (lf 806225706555179020) (lf 69825498701915) (lf 69825498701915)) (node (lf 16712114389) (lf 8707529812508821061644) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 10000343173) (lf 9445881521099733975230) (lf 9445399576558056931342) (lf 10000343173)) (node (lf 1351717) (lf 6198808653873847435288) (lf 8560289158177139441734) (lf 1351717)) (node (lf 17114325179) (lf 1117009267364134996) (lf 17114325179) (lf 17114325179)) (node (lf 9003074083391570215076) (lf 127550328561696) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1216014783430647814) (lf 3522823) (lf 1071938082556870676) (lf 1216014783430647814)) (node (lf 8560118005452542083208) (lf 8264898035527627112476) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 110514274869385) (lf 8412580091001303466042) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579047833768) (lf 16577593424) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1237015) (lf 3473717) (lf 122056126218266) (lf 1237015)) (node (lf 134702859460773) (lf 9371909845535072895004) (lf 134702859460773) (lf 134702859460773)) (node (lf 7852433477) (lf 9150593983432754987092) (lf 7852433477) (lf 7852433477)) (node (lf 132507192107241) (lf 7231970428395444469768) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2214830093) (lf 3514795) (lf 9445615761434799013924) (lf 2214830093)) (node (lf 138001528627387) (lf 8412553059507934543912) (lf 138001528627387) (lf 138001528627387)) (node (lf 123160269340830) (lf 1112518859728715788) (lf 123160269340830) (lf 123160269340830)) (node (lf 2023639) (lf 936825693675978764) (lf 2023639) (lf 2023639)))) (node (node (node (lf 4764852231) (lf 70926889590849) (lf 6936714440123032567822) (lf 4764852231)) (node (lf 125906229469349) (lf 9150341748868272947224) (lf 8781650092559614853200) (lf 125906229469349)) (node (lf 1153027620231151800) (lf 1144046258291196016) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407143526567) (lf 999889283538378788) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1204243) (lf 3260687) (lf 8560181044298291658772) (lf 1204243)) (node (lf 129754989961356) (lf 1080958479038808092) (lf 129754989961356) (lf 129754989961356)) (node (lf 1486246157188972610) (lf 8412616123096857378880) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1639378441600868458) (lf 1044957166320730163) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1253401) (lf 3350935) (lf 882808885621522464) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 9298275991627431346204) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104419007622332438) (lf 9372063005305799114848) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 958515) (lf 114358336749576) (lf 958515) (lf 958515))) (node (node (lf 1302559) (lf 3195245) (lf 8560172059089269456956) (lf 1302559)) (node (lf 68723570810909) (lf 9298059825442386935848) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345490641) (lf 1062947927880466446) (lf 141302345490641) (lf 141302345490641)) (node (lf 2056315) (lf 7305757406889440149516) (lf 2056315) (lf 2056315)))) (node (node (node (lf 40134926082057) (lf 141304358969537) (lf 8781532962685419290638) (lf 40134926082057)) (node (lf 11342766243) (lf 9371810764144247308312) (lf 8707908159957497610334) (lf 11342766243)) (node (lf 125908377215173) (lf 8855337970971087274030) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273269289) (lf 891820490371940420) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 29139004497941) (lf 3195163) (lf 9445795896623801139220) (lf 29139004497941)) (node (lf 130853629116558) (lf 7084360458003596869660) (lf 130853629116558) (lf 130853629116558)) (node (lf 6375989263) (lf 8855464081656258527296) (lf 6375989263) (lf 6375989263)) (node (lf 69826572574767) (lf 8559919828922833928200) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 101165338640520) (lf 3408201) (lf 936857579513495584) (lf 101165338640520)) (node (lf 1515577) (lf 8265042151815214858270) (lf 1515577) (lf 1515577)) (node (lf 8255168603) (lf 806229004821676040) (lf 8255168603) (lf 8255168603)) (node (lf 1859763) (lf 7305550241306580729868) (lf 1859763) (lf 1859763))) (node (node (lf 122606218076303) (lf 3506547) (lf 8560181070686570725444) (lf 122606218076303)) (node (lf 106115557138589) (lf 9372026945722454507560) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930430972003) (lf 84665818152986) (lf 59930430972003) (lf 59930430972003)) (node (lf 70926889492541) (lf 8191246158425383026700) (lf 70926889492541) (lf 70926889492541)))))) (node (node (node (node (node (lf 548869) (lf 141304224768237) (lf 8191291194421656813580) (lf 548869)) (node (lf 999903581552459926) (lf 3424633) (lf 8560226106682844512324) (lf 999903581552459926)) (node (lf 103915996946589) (lf 900815594529030190) (lf 103915996946589) (lf 103915996946589)) (node (lf 64328745951333) (lf 846775146571595802) (lf 64328745951333) (lf 64328745951333))) (node (node (lf 9740205152083657170948) (lf 141304224751841) (lf 114358739402766) (lf 9740205152083657170948)) (node (lf 15503515811) (lf 8855392002071987912728) (lf 15503515811) (lf 15503515811)) (node (lf 47834058006599) (lf 8855392014166615818286) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500738601) (lf 13154803780) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 83417800140907063963435012) (lf 3490079) (lf 936833390257373210) (lf 83417800140907063963435012)) (node (lf 7583834153) (lf 9297969746852769595420) (lf 7583834153) (lf 7583834153)) (node (lf 12396716473473078771784) (lf 9298276011418640646208) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 110621361578709332567638062) (lf 6936615357632695353352) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10404224882845128286226) (lf 3293515) (lf 1071965570347876384) (lf 10404224882845128286226)) (node (lf 4362543145) (lf 8855446048566051340318) (lf 4362543145) (lf 4362543145)) (node (lf 8389353501) (lf 846775145363636232) (lf 8389353501) (lf 8389353501)) (node (lf 8121131109) (lf 8707502790911056789516) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 872488965) (lf 115457138711701987074490430) (lf 8781713105571002810380) (lf 872488965)) (node (lf 10625756967207516209176) (lf 3441023) (lf 114362497499206) (lf 10625756967207516209176)) (node (lf 4228341791) (lf 1144019870012129344) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132933) (lf 107764152565792) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 147336437276676) (lf 3187075) (lf 7231817312605183361044) (lf 147336437276676)) (node (lf 89464347826474012186542088) (lf 7379409283991684235292) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 40136939708425) (lf 8265042163909842763828) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803301) (lf 999907980940656710) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 117108257235077) (lf 3260715) (lf 8781532969282489057306) (lf 117108257235077)) (node (lf 33538661720085) (lf 9371810766343270563868) (lf 33538661720085) (lf 33538661720085)) (node (lf 5704933395) (lf 8855473093253559795784) (lf 5704933395) (lf 5704933395)) (node (lf 8657969263) (lf 8191047997842755108872) (lf 8657969263) (lf 8657969263))) (node (node (lf 2214830107) (lf 3539287) (lf 1071984262045827104) (lf 2214830107)) (node (lf 9150449853405299277976) (lf 8264925063722461151272) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825364451359) (lf 76973800161292) (lf 69825364451359) (lf 69825364451359)) (node (lf 16443547861) (lf 7231817308207136849932) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11074183301) (lf 70927023841393) (lf 8707556835206096961550) (lf 11074183301)) (node (lf 10773348927598900822020) (lf 8264843990133075312664) (lf 8781695123058330501190) (lf 10773348927598900822020)) (node (lf 4362592317) (lf 1026943871886327904) (lf 4362592317) (lf 4362592317)) (node (lf 57731273252903) (lf 846775147242684452) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11745353871) (lf 3293449) (lf 7305757411287486660628) (lf 11745353871)) (node (lf 163834346455074) (lf 9371702679952213475356) (lf 163834346455074) (lf 163834346455074)) (node (lf 128107132035209) (lf 8265096210403906191418) (lf 128107132035209) (lf 128107132035209)) (node (lf 893035) (lf 1071971067906097203) (lf 893035) (lf 893035))) (node (node (lf 84023517438318590189256710) (lf 3424567) (lf 8707908122574102265882) (lf 84023517438318590189256710)) (node (lf 9002839869819446395028) (lf 9371954881531346681884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 9372026969911710318676) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419363537) (lf 9445579717244617195528) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 4093878285) (lf 3457381) (lf 114360215797796) (lf 4093878285)) (node (lf 1126004372998078618) (lf 7822284270745919422504) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338129) (lf 738668407637180430) (lf 6510338129) (lf 6510338129)) (node (lf 13872496543863466164280) (lf 1071933684510359564) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 11208302727) (lf 70926621089857) (lf 8707601871202370748430) (lf 11208302727)) (node (lf 125906229436549) (lf 954857689203769368) (lf 9445804936808404729936) (lf 125906229436549)) (node (lf 581699) (lf 7379508373079091216430) (lf 581699) (lf 581699)) (node (lf 9076870067985174806694) (lf 882808885621522483) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5570256915) (lf 3227925) (lf 8560226080294565445652) (lf 5570256915)) (node (lf 385039) (lf 7379481341585722294300) (lf 385039) (lf 385039)) (node (lf 1613965) (lf 9371846814931498893376) (lf 1613965) (lf 1613965)) (node (lf 16980517101) (lf 1153051255569743923) (lf 16980517101) (lf 16980517101))) (node (node (lf 31338296188937) (lf 3547567) (lf 1062952873400696864) (lf 31338296188937)) (node (lf 2023609) (lf 8264898036627138740254) (lf 2023609) (lf 2023609)) (node (lf 122609976533143) (lf 9298240002412830916708) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056437) (lf 129751499767816) (lf 2056437) (lf 2056437))) (node (node (lf 18144022421519) (lf 3162479) (lf 8191246184813662093372) (lf 18144022421519)) (node (lf 106115557187765) (lf 9298167911833444024360) (lf 106115557187765) (lf 106115557187765)) (node (lf 140752589668560) (lf 882786895388893204) (lf 140752589668560) (lf 140752589668560)) (node (lf 8523833435) (lf 8781496932788888633356) (lf 8523833435) (lf 8523833435))))) (node (node (node (node (lf 286739) (lf 141304224719037) (lf 9445669791436188024844) (lf 286739)) (node (lf 53328528793629) (lf 3539321) (lf 127556503011396) (lf 53328528793629)) (node (lf 7084401006900703232156) (lf 837768498280611892) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 57731139018789) (lf 936833392875012122) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 92919001325703) (lf 141304224555201) (lf 9445669792535699652622) (lf 92919001325703)) (node (lf 8486285992611741450374) (lf 9371954879332323426328) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 9298194936729743179822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129453998121) (lf 999906881429028932) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 83418980840616371454885892) (lf 3326241) (lf 1153006175592382490) (lf 83418980840616371454885892)) (node (lf 1369155863667130408) (lf 8412553052910864777244) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1513271053890756680) (lf 9371900862525073948744) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140203773452463) (lf 5682263782215928414216) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 102815008792731) (lf 3244369) (lf 1044949469739221024) (lf 102815008792731)) (node (lf 8120639529) (lf 9372080983420424912926) (lf 8120639529) (lf 8120639529)) (node (lf 8389304349) (lf 999873890375589896) (lf 8389304349) (lf 8389304349)) (node (lf 8389566549) (lf 6936642381429482881036) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1409392645) (lf 141304358887615) (lf 6051198666989325418510) (lf 1409392645)) (node (lf 6644080675) (lf 3309953) (lf 8781587036667273412678) (lf 6644080675)) (node (lf 8523341855) (lf 1117002670294368328) (lf 8523341855) (lf 8523341855)) (node (lf 128108474179749) (lf 114361222430752) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11610988677) (lf 3293443) (lf 846758097832902676) (lf 11610988677)) (node (lf 101716168319113) (lf 9371657643955939688476) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874309) (lf 8855446060660679245876) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899561) (lf 1062958371697426502) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117110136283269) (lf 3211569) (lf 9445624763136495632410) (lf 117110136283269)) (node (lf 93091568007182266614972436) (lf 9150485866255372320796) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14295916691) (lf 9298239987019668127816) (lf 14295916691) (lf 14295916691)) (node (lf 70926084186193) (lf 1062924286098145288) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 33537051025421) (lf 3293533) (lf 1153052355081388064) (lf 33537051025421)) (node (lf 4094124059) (lf 7084360464600666636328) (lf 4094124059) (lf 4094124059)) (node (lf 105785658228184424664121374) (lf 891811141905858572) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 991351) (lf 8559982881516640485388) (lf 991351) (lf 991351)))) (node (node (node (lf 1105927) (lf 70927023808609) (lf 891790796242812942) (lf 1105927)) (node (lf 125905424130211) (lf 7379409281792660979736) (lf 122059750096976) (lf 125905424130211)) (node (lf 70922862567457) (lf 1135030262943416416) (lf 70922862567457) (lf 70922862567457)) (node (lf 108203214782563297027211302) (lf 891802890870874148) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14026924169) (lf 3244301) (lf 107762072190996) (lf 14026924169)) (node (lf 103915460010125) (lf 864785696924631068) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044949476249747592) (lf 8855464078357723643962) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1007723) (lf 16577790056) (lf 1007723) (lf 1007723))) (node (node (lf 14429659287) (lf 3391803) (lf 882795691481792544) (lf 14429659287)) (node (lf 516147) (lf 9298185919634883772444) (lf 516147) (lf 516147)) (node (lf 134154714497172) (lf 8855464099248444571744) (lf 134154714497172) (lf 134154714497172)) (node (lf 141303419314385) (lf 8560172030501967134728) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 103914386137229) (lf 3424615) (lf 127554355527716) (lf 103914386137229)) (node (lf 68723839311931) (lf 9298023796645367906344) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332689952801) (lf 846775145766289422) (lf 53332689952801) (lf 53332689952801)) (node (lf 136905641238713) (lf 7305649320498383061004) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13355835527) (lf 116061638510494949099438144) (lf 103363622961166) (lf 13355835527)) (node (lf 8412526037914533249156) (lf 1135001674298916888) (lf 140752387571806) (lf 8412526037914533249156)) (node (lf 55531042054213) (lf 9150422825756193669166) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498697) (lf 12616958003) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161191059) (lf 3227927) (lf 129752305074196) (lf 14161191059)) (node (lf 7449600047) (lf 8412499009715336232988) (lf 7449600047) (lf 7449600047)) (node (lf 6376005711) (lf 9371900858127027437632) (lf 6376005711) (lf 6376005711)) (node (lf 139104127590573) (lf 5682227753418909384712) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330428900450345598984) (lf 3260741) (lf 936856480001851424) (lf 10330428900450345598984)) (node (lf 1564839) (lf 963864888861179934) (lf 1564839) (lf 1564839)) (node (lf 1108007568553853078) (lf 9298276032309361573990) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056439) (lf 8707863076682223829000) (lf 2056439) (lf 2056439))) (node (node (lf 52231030448159) (lf 3342703) (lf 122058407919676) (lf 52231030448159)) (node (lf 103916399665325) (lf 9150611973642008690728) (lf 103916399665325) (lf 103916399665325)) (node (lf 7181475939) (lf 9932529684) (lf 7181475939) (lf 7181475939)) (node (lf 16980598971) (lf 8191237151226128269324) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1106053) (lf 1153060609606975676) (lf 130851279847436) (lf 1106053)) (node (lf 35736342732825) (lf 3391869) (lf 8560289157077627813956) (lf 35736342732825)) (node (lf 9298010295745849426076) (lf 954865387127341114) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 64328208785445) (lf 1062934181702950938) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 13490004101) (lf 141303419248833) (lf 130851414065166) (lf 13490004101)) (node (lf 7046766631) (lf 9298275989428408090648) (lf 7046766631) (lf 7046766631)) (node (lf 127008023044231) (lf 7084387492795500675124) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789404901) (lf 1062957276212330564) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 117108257235091) (lf 3326245) (lf 7231970438291049119770) (lf 117108257235091)) (node (lf 483379) (lf 9371783744745506291740) (lf 483379) (lf 483379)) (node (lf 16175079633) (lf 9150593976835685220424) (lf 16175079633) (lf 16175079633)) (node (lf 1144046262788341934) (lf 8191020976244990836744) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 86871888846994) (lf 3227987) (lf 14898937888) (lf 86871888846994)) (node (lf 12416622745) (lf 954857690277511208) (lf 12416622745) (lf 12416622745)) (node (lf 1567320846086340636) (lf 1062924286098300936) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 7852433461) (lf 81373255860236) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4630683653) (lf 140203773386943) (lf 81373390077966) (lf 4630683653)) (node (lf 15235063971) (lf 1144024264971190339) (lf 129755660517446) (lf 15235063971)) (node (lf 17114341567) (lf 1008922876307046484) (lf 17114341567) (lf 17114341567)) (node (lf 9003074085041039229124) (lf 974880) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1171471) (lf 3358983) (lf 9932374036) (lf 1171471)) (node (lf 828755251310133384) (lf 7084306414808068325404) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12101532530700077023300) (lf 9150666023434607001652) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9150666052579048063144) (lf 13959299123) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7822230218758660702340) (lf 3375413) (lf 8707800036183045177370) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 8412670146501176623132) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933445) (lf 9372081006510169096264) (lf 5704933445) (lf 5704933445)) (node (lf 7584161873) (lf 8191093033839028895752) (lf 7584161873) (lf 7584161873))) (node (node (lf 33537319477269) (lf 3318163) (lf 107763145932836) (lf 33537319477269)) (node (lf 8254873627) (lf 9297969753449839362088) (lf 8254873627) (lf 8254873627)) (node (lf 140202833862815) (lf 9396215820) (lf 140202833862815) (lf 140202833862815)) (node (lf 2040055) (lf 846753699786391564) (lf 2040055) (lf 2040055)))) (node (node (node (lf 4764803079) (lf 70927023611969) (lf 1062927584633028622) (lf 4764803079)) (node (lf 99517413531813) (lf 7084306412609045069848) (lf 140751448047696) (lf 99517413531813)) (node (lf 141300197744829) (lf 1135032461966671972) (lf 141300197744829) (lf 141300197744829)) (node (lf 131407277777063) (lf 12013830180) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13959807116) (lf 3162383) (lf 8781532965983954173972) (lf 13959807116)) (node (lf 103365704188044) (lf 1008900885000749084) (lf 103365704188044) (lf 103365704188044)) (node (lf 745539) (lf 7822320312737077985344) (lf 745539) (lf 745539)) (node (lf 68727060930661) (lf 15972884590) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14429708439) (lf 3195197) (lf 1044925280483049504) (lf 14429708439)) (node (lf 516119) (lf 9150666010240467468316) (lf 516119) (lf 516119)) (node (lf 52232641470535) (lf 9298240000213807661152) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153054011731804368) (lf 108860778528776) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 103364630364300) (lf 3228009) (lf 8781713118765142343716) (lf 103364630364300)) (node (lf 35738221977629) (lf 8486403086197690269736) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838113) (lf 891811142040076302) (lf 8657838113) (lf 8657838113)) (node (lf 1153058410315284664) (lf 8560027917512914272268) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 22541666164743) (lf 141304359002337) (lf 8191237152325639897102) (lf 22541666164743)) (node (lf 3154452519) (lf 8265006119719660945432) (lf 130857722298476) (lf 3154452519)) (node (lf 11953940565910645915652) (lf 8265042160611307880494) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454243881) (lf 999902477677985843) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7748434236364146507923) (lf 3490073) (lf 8781695095570539806740) (lf 7748434236364146507923)) (node (lf 131404458745999) (lf 9297942725255005323292) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731143) (lf 9150593972437638709312) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 7305541231908302716936) (lf 1957999) (lf 1957999))) (node (node (lf 84122707067016) (lf 3211591) (lf 1062957271447273504) (lf 84122707067016)) (node (lf 2023591) (lf 9297942726354516951070) (lf 2023591) (lf 2023591)) (node (lf 1007707) (lf 9372081032898448162936) (lf 1007707) (lf 1007707)) (node (lf 2056403) (lf 639588115048153100) (lf 2056403) (lf 2056403))) (node (node (lf 87421577519247) (lf 3391859) (lf 140750105870396) (lf 87421577519247)) (node (lf 139100906021037) (lf 9298194933431208296488) (lf 139100906021037) (lf 139100906021037)) (node (lf 15504007331) (lf 1044933529773604884) (lf 15504007331) (lf 15504007331)) (node (lf 8389615725) (lf 9445615748240659480588) (lf 8389615725) (lf 8389615725))))) (node (node (node (node (lf 1335431) (lf 2089087) (lf 8781650055176219508748) (lf 1335431)) (node (lf 10625612834976808796184) (lf 3539325) (lf 8781695121958818873412) (lf 10625612834976808796184)) (node (lf 4362592303) (lf 1035933478955040832) (lf 4362592303) (lf 4362592303)) (node (lf 128108474425541) (lf 98417296834592) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 13490266249) (lf 9482770506746634698944) (lf 8781713106670514438158) (lf 13490266249)) (node (lf 57727112224777) (lf 774706007795548188) (lf 57727112224777) (lf 57727112224777)) (node (lf 126458200121478) (lf 8265006135112823734324) (lf 126458200121478) (lf 126458200121478)) (node (lf 132506789404841) (lf 13289021510) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 86321931657349) (lf 3522857) (lf 7305793443383040573466) (lf 86321931657349)) (node (lf 1532083) (lf 8412580074508629049372) (lf 1532083) (lf 1532083)) (node (lf 16174948553) (lf 8855464086054305038408) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946257) (lf 7231817306008113594376) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1286173) (lf 3359063) (lf 17180917792) (lf 1286173)) (node (lf 16711688377) (lf 1116987276863143976) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701911) (lf 666609718650896396) (lf 69825498701911) (lf 69825498701911)) (node (lf 16712114357) (lf 8781316788803793485836) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 11074084997) (lf 9445881518900173848766) (lf 6051225688587089690638) (lf 11074084997)) (node (lf 55528894308389) (lf 774704908015468568) (lf 8707863110767084290118) (lf 55528894308389)) (node (lf 12819226783) (lf 1135023665873649748) (lf 12819226783) (lf 12819226783)) (node (lf 9003074085041038983332) (lf 129754385448992) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1216014783430770703) (lf 3178761) (lf 7674584206371291693076) (lf 1216014783430770703)) (node (lf 1044936279962468488) (lf 8412471988117571960860) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107132035271) (lf 8855301948771138011194) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052578913616040) (lf 999913472794427443) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 2080579607) (lf 3506485) (lf 127553684439066) (lf 2080579607)) (node (lf 134702322458773) (lf 8412724189696705167388) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704818709) (lf 9298167936022699835476) (lf 5704818709) (lf 5704818709)) (node (lf 141303419363565) (lf 7305757404690416893960) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 4093911069) (lf 3228003) (lf 7674737337554715590692) (lf 4093911069)) (node (lf 138001394393243) (lf 8855274917277769089064) (lf 138001394393243) (lf 138001394393243)) (node (lf 139653010940062) (lf 1153019920293822476) (lf 139653010940062) (lf 139653010940062)) (node (lf 2039929) (lf 9395503116) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4764917767) (lf 70926889525345) (lf 7231862345302922264590) (lf 4764917767)) (node (lf 125905424130181) (lf 9297915701458217795608) (lf 9445732879214366670928) (lf 125905424130181)) (node (lf 140750441922748) (lf 1135043457082949752) (lf 140750441922748) (lf 140750441922748)) (node (lf 131407143297191) (lf 1044925280483172388) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1543675923) (lf 3293455) (lf 8707754996888236507156) (lf 1543675923)) (node (lf 1062952877763625100) (lf 1116987276057837596) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712325) (lf 8486403099391829803072) (lf 1712325) (lf 1712325)) (node (lf 1639378441399517284) (lf 1044957171353976926) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 18143619768341) (lf 3375425) (lf 891816085010481184) (lf 18143619768341)) (node (lf 1515699) (lf 9372062967922403770396) (lf 1515699) (lf 1515699)) (node (lf 12618104422856248573974) (lf 9372081019704308629600) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007667) (lf 8191291192222633558024) (lf 1007667) (lf 1007667))) (node (node (lf 18144022454295) (lf 3244397) (lf 8781532987974186729532) (lf 18144022454295)) (node (lf 11658630518499585720348) (lf 9371846801737359360040) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 140752589668560) (lf 1153019920428040206) (lf 140752589668560) (lf 140752589668560)) (node (lf 8523849851) (lf 103363488743436) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 9740061028098481635332) (lf 141304358904033) (lf 9445615749340171108366) (lf 9740061028098481635332)) (node (lf 11745435815) (lf 8265042148516679974936) (lf 8781713150650979549278) (lf 11745435815)) (node (lf 15369674949) (lf 9150485876150976970798) (lf 15369674949) (lf 15369674949)) (node (lf 66528037642341) (lf 891820486345408580) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 46731190542357) (lf 3277083) (lf 9445804903823055896596) (lf 46731190542357)) (node (lf 130854635823246) (lf 7379508363183486566428) (lf 130854635823246) (lf 130854635823246)) (node (lf 7449731087) (lf 9150611986836148224064) (lf 7449731087) (lf 7449731087)) (node (lf 69826438291503) (lf 8707493781512778776584) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101165338624136) (lf 3457353) (lf 13288128544) (lf 101165338624136)) (node (lf 4362543157) (lf 8855337962174994251806) (lf 4362543157) (lf 4362543157)) (node (lf 6376087579) (lf 74770213502984) (lf 6376087579) (lf 6376087579)) (node (lf 1728691) (lf 7674485122781442850828) (lf 1728691) (lf 1728691))) (node (node (lf 122608365592731) (lf 3539315) (lf 8781541999571487998020) (lf 122608365592731)) (node (lf 139101174472885) (lf 9298275998224501112872) (lf 139101174472885) (lf 139101174472885)) (node (lf 57731139264581) (lf 98416625713178) (lf 57731139264581) (lf 57731139264581)) (node (lf 8658067517) (lf 8560181039900245147660) (lf 8658067517) (lf 8658067517)))))))
set_option maxRecDepth 524288 in
private def p41113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fc2407c04101452026404880f0f014fee03484bd09354fe617c8718a7ef182c8db52fb853a4bea9cad39508a94fce32a8710a7e3029428284f109e6135426985c50a02175427593f10fea163482993f30b7e20b48ce53f585160bea9f9c06f03ba080410181fd1c6a38e48ce919b221220b425d938b0b76466405586db0ac2232c2fd860b1422455447d804b031606241d480dd01c21fcc01190b7046e08d419d878106f615243e687aca7e3467441685bf27e2414a9c5c9db13c628444db88fb11a64e2a9f8c1fd233644240d893eaa7df4f8405453ed9006071c9f5c6dd27d34a9c05553e78dba4f969e189aea7c70c8c1908022a7c34a9c36e53df853609029eec45906f54f6e27793d98baa465a9ebc4ef24654f5601382a525f112ee32a84bb09354f4627784e527a217548b953d1a7aa139427985c527a21cfc41685bf0e2a031c83a53d589ca174c90a53d3936e24ca9e8c4f124254f3e4ca89b10a12134c2c946b380661aca9e6c2b502e6028a9e5c02f036a029a9e4c279250d4f1e2ea850ea78b00bc05692a70db54f0e4db89e2a783012c24153bf82a615aa99bc7b9087a4cda41ec7b910794ef60768022a7770e8c15f53b98fbe1ec442386fd10454ede18e8121072e0d121e0c31f07814ed611692a49313262426e53b392d626329d8c033275f02a428493ad91aa25744ca43c188760f023ebc7b70fad154e3db8552a757020c9d4ca0111854e9e19d82ba8fb71edc3ed53a585f20a2c3885365a6ca28829d1c6dd274323649cfca1313b94b1e3db92c6a73b048c0e9539b874a4b1a9ccc437110211821dcc31703060ee29cbc31707714e564af9393944628829c8c7b707461f529c7c37108c14e360708188a717029c001818892d7284c4b5538983124e1695588ca8d674e1405345538d66154a9c3c52d0ad94e16239938391aa25744b9538192f2280446d496592ca259c50f537f941224ea9bec10106592536511894ca6f710fc17c53798506198a9bbd35506594cce3db83a326654dd63db86af0fa9498e39c87310e4e498a9b9c7b726654dc621a8460a6af1ebc1c29356a6df110438952b98f5e1e242db87c7133f4d944cf494186ba4ae448c48b5916a2502196c31506594db63dc87ed10714dae9ad816ca6d30c741ff83930f4a0d129b3c7bb0d2e4cea9b2ca23140524764f9891ca6c70d8c17c5361863e1fc41e3535f8dd220629aec963140f2824503535b916628321a4c31d06914d0e18f9342a6b30c741c98344a6af1f1c1959355a67228129a9c22126a323349a7ca1312114d363ba8814a14b06c4852534b8f4a205a9a4c8b512c94d1e21b8460a68b17cc31b534388620f029a0c9a313a327cc4e849f58f6e1e7c1cc87d4917322e44fa8762a67f4c8c479533da67223d299dc5f30cc54ce650c8938a66f1fc441e49439172250c1ae49cb9446272a99ac28b0e161992999c7990fa927c64f989f0a6631de41bd532f8fda1e02996c65706f523de3d48346916722cc47b532b863e1ee43f8878086870c741a14347863a0d1a994c33b04dd4c9e4e58a2311e54c9636386dca647288c4cf42ff8fda20ea17ec2fd06de0bfa0bdc3a1029e05ea474c235051d20764f588e886830c741a04819903a1d9c40c5321956e2ebc1e88bb8a63f1ef40a7852d0ad54c763db879b260d4c6e18f83c0a6331edc98c53038f46206a31fc7b7260518ee3dd82870bee1982231c7670eee153a0bfc63b0ed218fa0bbc17f06ca05da22fc46306c2117a5e6cbd11792213c5e6531987461e743ec531799f635644338d5ca62b34046b8884b1ae54c4e0768196a6231e9c31b530f910610dc41e49d987420afa458c8b113b14c364ef896d940225b22afc7b50abd4c2e3db855387461f6a2a6c54d0ed6154a984c7670eee152a160c82d0e290aee15d836305814c1e1d187d8a60b0e943ed5303874a1f62980c28b0be6198297fc79b0fa54bf60ab85b9088615ac3bb883ca5f700c497cc0a925ef0c2c97ac8cd142624ba979c4ad25954bc65088920a5df1194304802d08e94bae39692eaa5db43cc0b1919ea5d7182436d52e981561654973c8d125cb27ac4d652e388ca185401c8474a5c30a1c1428712a5bf0a9404152dd80560a7c0414929916224a296dc475115b22b44b652d992e224564db8914a5af02f496ad2a9058d4b4e5098922a5a30bc405e52cf817a4aa69548922a54b00c495280a8a59b00e414d84a72597015c04148a79196229c49092c98d960ba416352c78f321f5a962c039053a183c12252c3873a11824d0c55b0ec62684960ca1913ed22b645688cf015125d65088974a57f1c8436d52bd8d8e1b6a95dc35d126e4ae65118942a56f129c91d52b59242284446552b380ba02f2958c8d90179047e22187ed023d4abe46592ad9422235a955ca1111f54aa650988d8a54f278c4db88d2a54b091446789139402244a951c60b0db50d361a6835708a926ee4de89ba8b6f148c2ad411f8f7216dc43b883c8227044c08f8022a5431eec141837aa53f10f43f883c4a53b0fe40ed425f849e097c011529b873a05e294cc39d02f94a5e3dc870f0516199a94ad2951ad21a0c5fa52958cd619c45fc52938cd619bc696529185061982947c66b0bda186a946c0b103b54a2e05882dea513053c2b552878bda192a942c24b04b2008a3e0c7af0f81) (ReplayFast.packedGroup 6 0x284c4c648e5913e22641cf845b040616fa1d8c3b123c9021e50988e4810b021c000808487630ec491b545383fa075a1d8c803076151361b8845aa88b1d1c91d544387520f7aa20c8d128771d6c1135435913e50be44c839f08b550b60ab856ca857043c473ca0111cd509e070818ca84b0c7c1e15421874a0dea487c95d121d4e1e3de9386a5bf12d496f541f8896088aa04c1dd04455016137833706f54f6e186822305c2077406453d788be4e3616e8acea717490491784fb2451490627884ef2481470e386908585ba30827c9c9b712663cae174830c87630ec48f2495782ba04ca49dc8370b7d248e3a382c092431d1c16e8adc92171e6440d43b187623cac0db81a50896067c49d908109aa0b9c186892f1426277449186dd059244b486f83a911af03b40cd48c38fde0f0a1d8c90b12760ec479588c305ce4202461c92108961354186892f125a24c45098a1114022774491895711ae230c36e83e107ca4214916912d07520c9406882c71eb600140058229045a02e48e181dd008a066405881c904d2437c148816300fd248622584d512424e347becf930db93cae485893b076245f4827942101a2276c4ee8f2b1422284c46b892f1efa4606173830c9efb014427e918109fe461c2269189105a177427e918105ce02e4755c1dd0b7d242e755893b1216112c9c58a13125e0c3426a938d0dba278c4db88d301560b9c7be538d85ce42129c5c4d513ba233436e80ab2001479e5098956a20b0e7422d4921875e44141f08921142225528f1c5c90b2944be1928248a253134c9c5510589aa50ea7fcd2f113b53f3e0b9837a9f53134c9c64ef78fe20f0a49dc3b112760334913493b876224ec8f58fdd23c650c40678f3e927724ec755d40903763fea49dc3b11dee24ec485844b1d56077426a80cf283e284c4848223284a278c4db88d30156172c7fe4ef789aa48b49f58ff89d571354a158a13125e0c3418882e10192005c00f80631d560a444f089e313d626dc4ac88d301563bdc14d942d1f9d3aae36e942e92770ec449d91051f5224ec1d88eab03fa03348be81a522513aae7d4819f12760ec475581a5036e0334894931321b13ea649d83b11f52441606691e29f5324ec88281dd03fa44ac1d884d528823ea288cc5350b2d441649d8eab08960ec426a91051f5227744f08a1313d624bc4ac830d07c20b841d480c9019a00740ce9128a20b13547c98fa98dba03349164f9393c227ac4ac8f21875e0f82755c93b076203348be493b9276067c755915f1fba068c0da9119218e3abe0fe93129d573aac0fe8fa9220a06bc7dd4eab833e3aac7dd8fa9036e4c4c7c94eab833e06ec0d781c1220a4c4c859493b9ff6135405588d3136e278ca12490d93d62562485d42127d23eea436c95d11a90ec6a1a942709de0ec48f391eb22be07f488c84d50dba27844f589ad034e134c2ea859487630ec49eb48298e8620ac38a43b1a84e077426a81fd1e4224ec8bf844b07620694896912f0dba17644ee8a13121224bc4c68225062201f428743b1889613541d8912d225e1b742ec89e104461d6e4f5890a8763135426983b1280a1b721d8c44b09de13c4269924d1d5e3aac2ec82231212243450989b711fa255c4998a2f031606241f2830d062221b41d683b101c2039413b82a1053620a4a21875a9e43509c0ee81fd27b6511479081a528993c860658f20a8a324bc186544d89aa510436e80cb1eb5512e4908a1112595116a1381dd288a3ea60dd81a51f51511626a94451f524fac896544589aa5094a20c4d3280b50144ed53dba84e077426994211e564f6c0658fbb035e4e2a49dd445105a512c22584d5289a1b7449d9441125e513e50989aaa89b27844f589ad2881512ea1381dd09a650849ed89db0366501249dc30d06220b8415292450e861c523adc94712760d743ad832ea89301d4a23c50101b551162789238a883134ca20542789aa509c8f586dd13c227ac4d6915f09a617542ca819f034e06e488c9313218d510e5048a26a87f1ef42b65427a2fe112c26a84d3287e1754a1354418baa50caa1fc6dd0baa06fca1ec9e125ca1652a1dc3af059150e617094378192018c06d542b89aa277436e942aa8131354a04543589e64202a19c1bf0b2950c60139416a85f47ac800942b142624bc186831105c20a44064801d002e007c0318f5b004e0a6c05491c311a626dc4ad942d033e06bc0cb912ca85b0f9419282dd04d150ae80088cd015606ec8c25429837602aaa13d1eb284e067c0d981c5225a4c4c86f5427a3d6509c80084f3210a134c2ca89af135a26ac4db89eb1426278c499899112120c4428780cb1eb6508403e8226a84f134c0e392e8a84b1b7491b542381623092a10c4d50dba4612a0fc8cd13ba135436e8f5b2002507601380a8a837143c1889419a7a6264aa0bc4d527dd50563de87b90b85504e3de87b90b75504615780a2a81f029c46588cd1422284c47d88c10312002404147cf8f9e1e029e8d3d10ba617548cf540d864a09baa00c02701054f469e89400a81346149f68fbaa80313b42ea917ea7b707f4882538983464f2c070938891ff27ac47f53d18baa50049ed93d12811502e40191f4a813458428284d527da466aa03c8cb280b284447d9403875e062aa00d3fd09ce4ffe2ea9170a7fb17547df53f1905a16fa9edd3db27a2)) (q (ReplayFast.packedGroup 6 0x1ff406688e49243096c15d48e58ada1ff41d8913311ca3edc7f2892108be20647f484530ff6422a490c5dd124123961d887fd0ada2392490c92128a64fc2472d1f3226602ac4668a131182135446989b713c6239436e5139804e25627a3c45323ed23963fa80cf09be146428a851b11ca117c89c918d006645ac3fd8f46a2d7015c253916aa31b1fec8f0516b9a2a338410e8080a2731fec8b5513389ee47d2894c31f253d26b64d689eb12dd428640186dca10b009c152905b81524bd41885035804e503a7bbcbff17ce213c6014ef1a5ea0c3246ac5fb04dd15b61d884f909ea15b484887fd019a0ec42b688d5076215b47784f03905e0bdc38a4ef189ea404426a93ec878b0c7c21d83c491ab13d4935456d8ffa0ec427b84f911aa3bc42ee903508be20642b680cd1e0515b60cf8fa31eee07f4a0a81970332007419180f501e203242b682f70b8620cc1e14ef1a06a4214778845f10323c0e0df8f7720ae416c401844d1a061d1428f80d120aa33942568f029eef06fc0e38f76a10b067c77b80cd1f4706fc7d14ef783fa065c0cc85bf12760c8c77b4fa3838e06cc7d15035a06a03340df9058a06b06fc0e38fc69de33bc4491843326c6116a778c747105a3bc43db88a09de31d1c41693f1113e22843cc881b0eee50b42dd49f789aa134c40189f692671dd4331871891ab1ff427190350ffa0ec427c8ef1210a3e1c82b80ab0896234c46a89b712ba24cc4d8830d05c244a449190a0a253134c3ff908f8bae1652842cef1206a1ff4847844b0ffa42140fe81d712424f5a88cc1d727194216846845f0a364212847d08f03fa075c490845f103246b422687ff1649423e846845f103246b422687ff21153bc6778844b22321ff481a8ef1211e112c2ee8747105a42142dd843508b61ef40ab856d073e1dac3bb881b1131446622f88192231423e225908f0bba117c40c844b2233200c845508fa7e2117c40c851b1006340a778d0350ffa0ec427c84d5211e3bc40ee81fd03ae248422f881910062c9436e844d221e44a47e4508f89aa4fb47bb4ef1819e3bc4846c5dd27e13bc626a908d27da3bc2846c45f1032200ca188fc9089a422e16e8c24a0a30d8c17d50358ffa0ec427b84f920a240d2844c44b061940d61d884f724ee0ec427b8803206a405a828c0cd212d40d626a93ea9efb1aa413749cf9412273a49ac95d12693d7e00b8a2a9e47063400782ca93bb14b43c049398e8627723fec3b10ffa24e24fbd43d0db927763e8889a92b30a94979493989da47b247dc9f70ec51ff61d884f909ea13b426a84d30ffa23ec92d9089231a200c0df844b0dba27744f08a1313d624244978959135a0f941f08597064a14d479181dd1272410c82890e4927313d427684f912724222791c5350896032c7af83af061a0c4489982e105220a9414d9043019249648e490e5002e007c137853f0c5e4812707c3af12ab134c4aa48fb876223ec276925291f71ff41d884f909da135426988fb08963df40ee8e0f100606fc36e89dd13c2284c4f5890912b226b41f283e10b2e0c9429a8f23208640d4828c101043d410e02181c901da04e2791c4f909da410a707c1bf1efa07f40ee84d509a6200c36e89dd13c2284c4f58909125e25644d685971273112c1f2879707c213b41868311043e040406589391e423c8a49cc381084a09dc18a816105360cbc49c8a19128a0d741d78e0e9efb13dc27c84ed09aa134c0df8f7d211a200c36e89e113d626b42ca85c50bae4fc48474f7d889613547be88030dba27744f08a1313d624bc4ac830d07c2403617083a91f53032400e819c9efb112c27b84ed09aa134c7d4844b09aa44e44018f7c9f53200c36e89e113d625644d683e10b2a175c7d485c527e13ea61d7913a9eff007c1364a2b803e09a247dc3b109f213b426a84d320a2200c36e89db13c228444f588fb12b226b451581dd03fa441c0d9940294570ec427684f723261ff42698b690b2a28ac2e283e107520ebc88381990b7e20b422f881928452da60cf81b3038a441c98990b494570ec427684f7232611348ca882d09a616542e285be8ffb0ec427a84ed09aa1ff480393ed24b51ff61d884f909da13543fe8f7f27da422a3fec3b109da518c22591c3076213b4a3181bf0896135426987fd03ba07f40eb88030dba276c4ee89e113c6284450989eb136e23ec4848959135a234c88c8fa88ffb0ec427684f709f2518c80681bf089613d4a1b82f705ba1ff4515845f1032200c6124a2b908620b44838acf112e2b72483c1d703b6060407694150b86067418f83c30eee1f742b6813d06ca116c5b48c27085e1ec441081f5145626f448347fd89da13dca31900d27e21ff2806c4d527da4032a31c4d523224fb47de5043875e410aa30c0f501e215b2a14c1a51f55501e17081dd286d25561f0818b255625528e1d00b2852234c4db8933061a0b84a1b81dd03fa501c89b47fd889613b426a91c303ba07f4a3087fd0dba27844f189eb136e256446994291f5606947905461a01e501c89d51c3889613dc27684d5286e16fc17091c30ffa1b744ee8a1328a1470e22f91c324cd501e0d284d3280e50a27d4c4d328523eac0d28fa903120f9410f8f9501ba0c940ae8134a8bf13d492748e5905a2392a2ec0330c124b6aa2dc5210a3a3382a2cc59328af513c4c6545593ba) (q (ReplayFast.packedGroup 6 0xb1aa07c9a90b25500e4958988a7e325745134621846e18829f5c8fb13994f5e3bb943ea79b0bcc16353c992a64e5a9e2c06f277f0b8406453b9846a008a9cdc5470f014e2e0e1802f01594de636e84db0b294dd631286350f014d8e29f8476a6af14e42ab80e30a554d3e2f98638a5b74d243b1529393da1c12943d2ab0af2062400888eea48315e4a13522d8c8a123a883c6550e25188631086510bf1422e03780c8945f027424c4a2d8cae0a3a511c6c705ce0b22510c5bf14331fc421e9424942f0bc49594a13801202ea508c6c105e21c1a504c655093512ee03784ba9403002c06049ff817a002c16349338ede24ca4fec03325b527ee276910693f313b484549f388ca51724f5c78b26ad279e232922c93af00f49e649c78f664f224dec7b3250d19363d9864c8c9f1ecc327464b8f66192a239c46508e511de232847688e31194238447588ca11d22adc7b50ab516de3da85b68f8b1ebc3e247c98f5e1f223e1c7af0f851f1e3d787c68abb1ed42ae48258f622092413c7b1104d20863d8882090471ec4411448b88ce122a248c4670921123e233848e930b19b49494331862a0cc2194c31506510cae18a832a865f0c54197448d88ce1232461c31f1185259e51084ed248122a64b388a892a7259c4a9491f92ce247a47cc96711f12576504898491c7282447148bb941222ea0a3c95d028d24ae4ae892a922f257448b48ed92ba23b2470c95d11c125165098944802b284c00a4911942624424d2c9bd134926764de899c938b27cc4e3497f93e625fa47dca1911f503a650c80e89383286450b49b7943227124a7ca19129d018651180609207288c48145f1936e17c24dfc9b7145d256e4db895a929327ac4a449b393d628b24c0ca011301251e5008946916f280445b48ab940222aa4cdca0113ad25e6500897891df284447748a5942222924ccca1113cd265e50889b28ec727fc3b1498793fa1d8a4c2c9f90ec5260e4fd87628be327042f84981937e17c2295c99b0a5525264cc852a928f265c29544dd930a13724a2c98309b923c64c384dc91df260426e435d92920d72471c94706b922f64a2835c828f23c40a348b791de051a074c8e301d1018645b8060917722ec03048a9917a018200ac8a9002922be4578014915722ac00a48a5914a005299dc4650966182401691c2a56713e495953358f6e4e6a98ec42d27714c3e3dd9378a60f14c49df42ff8f720bfa982c3a326e94c063dd9334a5ff1eec99d52fd8f724c3a977c7b925f94ba63db9304a5831edc97f529f8f6e4c1a948c7bb26014a2625992ee90731ee441c43c7863e0f1a420c7b9108120ee3dc883a8fb31edc3ec47d58f6e1f523e9c7b70fa520fe3dc883e81ef0c8c07b4345863a0d12331c7bb0cc5199e3dd8666a4cf1eec94846618f761982332c7bb0cc908ee190823aa4cb1ef494445698f7a15a22b8c7bd0ae115ae3de856a8adf1ef42b752638d5e4c7292ec96b118127b64db89eca49b187c3158780a45f1b1c9e2522d8066185496d51eb80ca019c1bd51e18d821c1a8e1c475232b4c3436d48c992ba23228c6c98d2233233405351078952142a845c4ab0a153f862698ef7900616521e1c05728010ec61e183b123d9383e1ae8763258225121d8c3b109da1ccc8f54b6985620dea139c2dd04d709cc00d826a95ab1e8440d49ab83ee0dea1e1c3b1078626aca2f83c3076226ac9134a21a71613d427b925c935713b42778733247d252e4d58a131212088a485c2b506f5241e48381bb2851241e7de81af220d239649489008ffb0b84184456d86ba259c4a54487913e242c45043c38762121c47284ed09ee3bdc7f0844b0ada06fc22f8819184a0f0c0588b248adb1ffc40192648787117c06d83c303fa44621e1c06308be50dc17b82dd159e075c0ed803d01da008c0ce8321078620cc2f485be890f422c2768487232607f45b444878ada20b43fe85c5211613b426984870196241c5108ad503ba07f4707822322661652707ce0f220d2b5651084ed231a2b5247eca1311f9463627684d30b2a26bc4d589b71426256c48483e1044e0ea47ae816321c60ebc89881c903312b562698e310b2a26bc4db895b07c20ea41d79107033a51842e14a2189da112c8c5490789da200c92944878ffa422c1d880db120e16d40fe80c703ae0b745648ad50606121c558809f15a1241e3fe85c5211613b42b6882d09ee210c2cd80b7076250dc17b82dd14424634225890715c2223c567518d89a64ba47de4a2185ba210c2cd80b7231a112c4838a9f15c62b3c3d8842f104e225422d8a2115be0df41cd8a230f0a2ac4501868d0f85463640191908ffb15b441683b10e361ff48c65193836606fc883518da7e215b25b4c1bf16d145ae1cd845aa2c7089c899d34f1355440635f86bd0be6199a5e1c3031785422e91383b10e6648da7f0d26324cd3bde8c887312329278e01f82b304e52396472922d0e724932472c7310e6648c23fec0c70e2915b61d8856d09ee13b492a456d8ada48b4278924a8adb1c84399922e876315b41d884f920de15b43fe83b109ea23944f180cd1fc206f48b149e38ffa23940cf856d076213dc06689e31fce146477b4fe79fce3edc0d38fa49fcf06f40d8910093c73f9c0de916891cb15b41d888e513c53fa615280849fcb2304466ca131199278e27a91ee91cb) (ReplayFast.packedGroup 6 0x248ab15c1b10af20622b14c1c32716589e9738592ac4b58242519623931a25aca4a562180d21262b0fc57309de2512b0ec05d091d586e360872105e21c12b0cc1a30155585e3f783c4ac2b00ccad453e1a7c202b2b09c05d09195846920810f07a6165ab07c8030b2d51a62bc9468ac1b11cc4d68592ac174eb4286560989465662b03c173066a04c2b02c6c70595580e02b848cac034ecc23955ff836257f601980a6abf724744c155f9865e4cf40b655f784f219c415355f58f0e1f02af9c4a3094e3d72af8c70b05161982af7c6af05714bf62d992fd0eee4992af6c02327c60a141bd55eb827e084c0b7442d885a208aaf4c017003e09c2af3c2e90591579626180691411578e2518508abc3498c98c8482ab1b00c4305958cabbf1e2c3e355dd8fd24e5aaedc7df104557663fd9176abaf46943fd91a8a6b71e240b5935b0f89575642595d388461152ae8c42108a9573e20593b6ab9b04fcae5c10102d50f160c783c4ab931b9c40c55c7ab8e2f6c5eb866d17a9571eae386870cf63472ae3cd290ce234829aec85d07161f149ae8454ab8b13544c7850aab871ccc4fc55c189e6142cacf80bcab7f1fb441e51e38ae6478aadec001014d56ee27887230a1556e630592a4ab6f567c95955b5ab1e27e248dc94f123546360de918d2b3121062218840ab6708c413d82c6ab63247449e5539aa724c4a707c0291c1d4e6e2a4939aab5f072498955adab564eb4acc55ab804e56a60de80a6ab4f564c28455a58af2558aad1c7b70d6d568645588ce821b50340865463a8c6262aacfc8e113295676477898aab37078405d55998baa1422acbc72b2b2b1b1c30586db2b22245e48b89e4ab2723244ca40e981d222f2ac2d585091d56461168244ab1f25e44c75457a8ae1662ac6c6db2b174a9c0545589a75a02a2ac3c5791289561633892f2ab074ab4496541182e65042ac0c4fd03da02faabfd2d12afb002caa7557b8cb20deaabcc39702f1470e23286090e5a470aabbd2ad2ac155d649488df0171509e27c9426aa2f4b4ca8b8022aabb1ea4aae5573855e0aa4942957181d60dea949d29311e155be0058082a59b129c01692cca6771cb499d556d82ba04da96cd2d9048952fe27b94bea853232404152cda59a1854a14556b801201faaa4c8fd25a655240c455698d8e1b6c9e188f0aacf0a1411d55658072185423b55638d8e23baab0c05d09f202eaaafc53512ad55761318342aab71b1c4a25559905a1c42aabc5ad2aab155424c555385e202faaa8c2e72a9f1b1c16354db8336536c0cb554d856609baaa5d54508e5552600782c6a5a313fc96855478a7e5254aa2c9ad28f9550e3fd85d70b3155061c287c2aa7f0dd417d553d92de25cc40e88c92a7704240048080887b1fc421e883a937726ec4c355398876066aa4ac037292954de4e08804aa6b51f4a6f88e1136154ce9e692a9256554c614385f7047554be30a92beaa5b055c2b752bf8d824afaa95c15d014554a60bc80a292170ab44855527919a4f2aa92c57929fe172c955940eaa471e8431c55218d8e4baaa8fc4fb11dd54762998780aa370e5c1a2551988725092a8bc2292591545617b80c908861c62a89c2f505ee0deaa88c2012a1f080c1bd550d8a6250faa3ec5cb28f9542e1808b98aa13158c299550781de54162b08532aa0709540115501a72e254e4a98762a9ff07942bf8188a9fb123c24884f50ab553ee36582c6a9f301ac036837aa45b13dc91649ab83f626aaa7bca190b854b562bc81e125aa0622a7ac01f04dd53ce38a86970e3153c636382cb256a02aaa77c5c329db16f4a75c82d0bd153a60b3856d134d539e95480bea9cb05c41bd54e380e60deaa6fc4fd29bd53860708108a9bf07b405d54dd88765092957c0bb255e029aa6dc43b118553661cb817ca9af531c0534e0f82c602021d9c3b3076e383aa6ad38326c5534e40e88d0a96b1e7ca5a54d181da04c4a67c24d0045533609887ab0265532e3f783c4a99300cc30780a9298f4e0c23a54c583ba065a9e6c6cb045a4f32897c53508de44bc09a54c38d9650744368988a9831b2c47754bf8d962512a5ec685158952ee4a289b4a9730a4404154b78e7a441aa5ac3990fad52ce0778532a94b00841365381853652941e1413b891e4e0495941358276006409a54b1853652bea0e8fe5280152b64e689b70c3552ae023826d004204caa54c439118544e6a529138a94f4b34a52cfe52839528e0e1853f0d655286465949fa55a522aa4ec4a5292d526e406878093ff234c4658929255a27faa4cc031045a229c05654978c1e11d2a4ac53f08e5524ea4588d9119a02aaa48c8cb0159523e39293d4a91b186c4e28982a9170b9c959548990e6205a1aec9d106b9521e170830aa90b14b42b5548391fe1372a40c2a50966020c92e8472a8ff15e40c6547d8ae6164aa3dc56702b551e64b9947790da029aa3ac60f096611d2a39c7a3102d51c64ba88bea8df128424d546d8c2a08b436f8ff9058d51ae41685baa8d303840d68188a8cf0b84163546586f605560a881550045518e95680baa5ab23fc46e80ba81834b5406054618f4e1542a2fc7fb0e621b82a2ec22d058d514e0348022a87b1fec39886dca8634c7c24c52b185ce4ac4a16d2d30d8e0b9c4a28013058d50a692e8474a84f0b9c9678a22a847129c2395403a806)))) (q (q (ReplayFast.packedGroup 6 0x1e1c343979f871e1f0abcec3912c9d5e6e1c7868d0f915e660a0816aaf2f10e417c57958f0a1a343e1496587161e141e787e508aa259440257938d624c2abc8c78b06555e3e3d28342af1b04840bc41d182420742bc5c8692f131e2cb4f57878f321f4abc2c7e5272d5e0e220883eaf03212cbbfc7df10495df621c83c6aef710e438a5779a6720caabbbd2f125560b2416284db001e0632a73c4ff29ce4f32bbac33b1fbd4e0e01980a9270655929aec78526b95dce404889caee31104adf56f58af25bd49c280aaaa4f549c4c6576f8676074abb6c7e9104944f60f6913caed70fec22f5769872a1ea412e8346aecf101c16e57658d06535abb1c4bf14115d6e3cf975aaea75d4c0c4576180b2016c471575f8e6e142abaec39906895d6e1cc87d8aeb30e643cf8342aeaf02b41f19755921a2342ba9c4d301755d460de81b122115d26ba481a3035242daba4d74921555d3ea2a86dcae9b4e4c48c574ba75201fa0f8c1f120a6079484841f183e207848cb5749836a4422ba3c1ad1f594bd618892f501555d163ce863e937326e42d648e58af20ebcb8288e52bcd5d0e14182b8ae83100422f573f817e560c186573d837a02aab9dc03f06660abc13455b7ab6e27eab9cc30b070e0c32b9bc1c701555cd611692c8ae6700c4054573180fa084c66d572f85360c421ddc3bb05f55cb6037849aae570cb43cb87910b2d5ca6072813f03115a460299690ae4f014c03f57258cbe0deab33d2ad2ccd5c8e05e958306155c86173830aae3f175428655e78d96579ab8ec3a1056d4bce02b84ab25e55c6e1ba82b6a5e74bcc4fc5719872e0d02a08c03f28215c5e11d8022ae2b1c14b8482c6ae270574113559dab3a141ab88c05903ce02eaa66d4cd0a9604cab87c85719c53dfe00b8f7eae1b007c31d849aae171c14b84c92b13dd5c1e260947180d2126a4dcc9b911c202ea97bd3cd256a4e2a979d593010524064c6850c895b015c25692f328e248b226cd2f70155135e26b801109b25c141d7890112520b2ab82c3af03660632b81c39506815c060df941eadff0cec13456fd80de2822b7dc1cb1d5d5be6154823504d15bde0758171026d5bd60d88188ade74b9c05540bd85ce02f2b78c6310c461e02b77c2912ddb17ec13556ebac164e2ab74c5c72dcf13bc28656e58a164f4428756e389e213bc90d56e18082120ab6fc385065d5b7640186c127c15b6e18b84270ad95b6613c96d78bda1932b6ac06f0cb6126aac2c02d131a262c4c7896b12ea4ea4ac28474ada713c438f850cada31cdc287533b8d8e4ceab67c4f10a1559865138824acaf12bcb2b9660ad9b09b41358237067a1e0226ec6c7075e137447888ff125206340079604ad97112c18856c98af2069c0c456c7837e172c2b98ef6ad8b1ccc363850d28aa1b6ab61c02d096211cab60c03308e55afe2f686090d8a4fac4de55578ae6265c95685cb29be07b40279556ad7b56cc4de56bb80ae123ab5cc97127861b62b5bc6290de94a4634b9290ad6b06f4b59c59528ef51dc4d856b18ac25abe07a8532ad5b204437a56ab837a5aa6b1380aaad4f1cdc9ea56a5860a088aae5c3832b955a8e0a285b6ad431f7c410569f870a1f12a71c07129c55a7601780a7275a5922b4dc86518415a6604d83a102e95a5e0fe819cad2b2c3458e83cb1601569ead38080ad27015c2538080ad2301544a1568f8042006c09b568d81620b72b45c09d02f95a26a12819a932326442844b1fa4a62c7c9085687834657f2b42d59301095a0e0378498963f12c47b34b1b96322c6c2378b1ead030dc41b0817ca3034f4c8c0567f847e0f92b3ec01729e959ee27887290a1559e69aa832ea9bb066ca6e8196acef011c09b9675804209bab09c4f92c25593e3c487c4a0cb593c82f90650c12419ab27d64f0c1e185484d564fa0f6182c83c4c0f8a4217a2093c49b287d045e093811700450f4660783d115960f2c56743d1981e0f341e88c1097af593c5ed867317ad30ae6168c2b0cfe30ba60ac6550e260be4037856b093d303e5668c0f07ae3052b39d2372422128c9295671ace2309460983cb183159c6b388c1507a63042b38c3cf07b2303ab37d66f244e12c48fd566f894e12ac901566da42248dc2538f66acbb04a4b2e414d829a0524011566b896200b40405669806602a2b2cc4f301793d2e016802b1c953d267a496591e95599e4c5850aaccb18543058ff0acc723344c6850aacc318242578474a9af00cca6b565f82a6008ab2ec7ab068d3f5e7eb86152041596e45a876297ab182c5ea5659896612b48fc4f49895e12a425a8f4899870f741e88cc2acaf4ecc285563f8a1600dcb00563bac7e58eaaa0c78b2a8159563f28804aca722d450f4b538cf62d4ab28c94d1429593e34686771a51593633a868b0d1e2fd2b25c033115a11cab24c4ed0a15591e3dd87b90e21591625484a524055206038849a9acf011c0984ccf805a52024fec46513f932ce6b38ccf07a632ca34dc69b25fd55c6023813502660c74ab85643895e12a48fd563fac7e5904347868117dd5906b1f8bf90d123592b1fc68b0d221a145f6563da3d6028ab1dd63b2c7a347c3438d2cac7b1a0c3468d20ac772f645ed867f17a958e639b89faac6f14d4b1856358d8213c447756338e661432b18c50f0db612842fd8482ac5f1c8436e562d85c2) (q (ReplayFast.packedGroup 6 0xc04181873d16062c441f38b208ec300cc05488d3122a1d849ef8e548ec322a401980a9119a263418c88d31252245418b831525920b1418187610482360a454ce3b2df6603a3b0c319062a1cdc18182411c3a397c73296092bca393a3afc07501b51d7640f85ae80c3600c0308dd88b6302b4baa83de86a74e14700406189c201821a7c1c7037a3882187c2e1061d07d607681cb03e90d2e07681f5808e0cec09c4061920a07d4ad685fb300600cc6fe966911a6233c4ad896d08ee11d42c784af300a0184bfa8e1d0c5238f2030c0611c4107d648283c9069e60cc0de8061270a3832030c5fb29ae1194ad0980306a60d4436884b1094622ec0308a1b11e650ac01980a711a21d6c1a9834b0ebe1d740b685d503ea089c2298804869f24142fd8315069e38b4c02942b037a394c6f6833b03962b2a1a7c5fb30061d841a9831b0ebe0d441a78317063200cc232966911a6232c46789151252265c452896d009e11d425084b1095e128c45d88a9144e269c2ae8e1325920b1426a84db1dc60b8406481dd03fa3a942d685b10b9a208a9dfc31706324efc1624905920a00cc73780a911a6256c719d7f51c655b9e2e796e6aeaf23346f055ada3da38b4764d6152eaa5fd275fc4731c8b4ecc2874e13862e0c64019981e920b24147098e2d270a50acb0a81bd1c1a37b446988d1039624a43ad92e51d5e3afc2e5947d0a6a03b40e58e2d062e0c64052931303ba088411182c502ba0c0409980db012a2ac2709c71b270a603c70981cb1d5e38ee0198e451c765624b744e45862e0c64b0a88d3119a24a44c6971f09aa0b2a6f0c98d2dd12416c0186f50fea24146fe91ed062e0c540198de09bfb0c5c18a803303ea38846f0c1c72ead241637a88110fea24147648e2d270a50acb0a81bd1c1a37b446881cb25ca3abc8f18ebe920b20443fa9803270a50ac48281f5ac2a06f42ea81f511a212c4ad692e509a61652482ce451bfa378439c85d30396312c75785e483eb50ac9c2835306960d441a784652c2a06f42ea88d1119a56843ad92e5131a1654b0485731176018448288f303ea05b4110583f89a2126ac1ec33304d560ee076819caa4f549c28758398f520d0ac1bc7bd02ae0deac1ac411031e1062ad1c7bb2b45605e3079816b0674e146fe5831837a535ac17c475305b4eccbe95801829605e2bfec33b04d53b760a98edca5b300e496c573184225cc2afcc3832bf14b560d392d4a9a3011ca68455f8f16157aa73c2f329cd5bd60d896f492cb21744b2560989da58229adc39126b557361c195cca84f0174a135525834e54929abc46726ad28463908a10af2b00dcc00579180525ff29efc02b27bd5c161c29790ac9b15e4b82560790b25e5226bc01309ad2f5eb268bd6a93b00f4b03547b80725272a3ac02b28e901c6038947aa9471194a5145f188d617c24c0c46b130114ae234852a929311a44a4494788d2251a9b1c03726c527ae18a89eaaf4719acbd156f7807a5bdab7cc03f2df15e062119780ac3b13e4b0e576d88525db2b6cc6712db15b7e3c596deab93222cae455df870a577aaeec4292bb949060d69240938f19c44e35195a32a11d2c15c20308820322b2ec3972cb9573e3d295ceb053053c9c353078f7a4c1a982c79b2609609e18b83190d960b2ac12c60f300b00ccc025823b03a142ac10c4a52459607e05492b5059560769d98474b00700ccc0192b50151606e229830cb0331c8438258058152234c48a9804b02f12bc23a93b32b75605625795bab027161436c58118ae616b2c07d42b1bdd53360d8947e9dbb053c2b294cc9d4b3a945048edca70b06c4aff938528ff0c6c18b947eab430c6c18c80332b4257f29b7d36f0e21602e2f9980ab01b0c6c18a802f0386043ac05c69d24cd50ae019831b062a4e2c29f942aadff011cb7f54d5806653549c556578e56595ac04c5d30a19601e31793c0b00b0c6418a8031048d3b8e2fd8319062a00cc25782471dc618a47325803862e0c6417382c4a857070ca1588ce8d671194359580186360c5429f810eafff17542c957fd86360c54bfdc163020d4f7e18c831527bd0f8e18b8315038e200c1f157f986320c540188240afeb0c5c18a81bb2fe95fde39686daafeb112c1ef57f380ae59aabf8d6232b315fbe27684ab2d75551e0dc9546afdb172cbf5c5732c515fa63b4879b0cce1ae2bf3c3a50fad5f9639997e3ae3e5f869d6973cab6f1cdcadb57df89464b8abeec98b255a263496982e72fb755f405e57d992262492bebcfe501095f5608a8022afa713bc2e38508af6f13bcbdb57d180a2537abe7d4b50d7d5f362b98594af9722e450a48ed8baa12c4016853f02c606e49e788c911da54eabe4c1c91d5d53860d094e0853f00ac14f57c780160912be2c2e92b220c2c4898930af8713c438f850aaf833f9405457bf88ce15cc27a88ee853f0a7cacb57bd8ae6165a4c8c59309de4b944c857bb89fa555a51ec16314794b6696c8474af7352540b557b78b9e14224dcc1ed09fa172c2b989b8af6b06640ce80ed03b55ece2799598a85350a44b957b18ae6547ab4fc72b13f5267e1fb94a88abf0504b4f899f0abd5e46bc893552a815ebe0768194af5b01cc9dc57ab829e05e2bd4c78d0fca1b5c4024fe78f2a0cb27d1cfa31fcd5e9e2d096a2af4b1eac094951aaf4709ec37d89bcaf43) (ReplayFast.packedGroup 6 0x123c29493eb2d7925060658940b0af1b1ca2e4ff98c121b1c7fc8005232925064a09014b0ab264cc19c9ed215d2506c2a80630986126c32098332bca25047e95855816660cc8098fd30c121ccc01c965709aa46529aad3552f11571697180390c2a25b4ae29194b067032cc1944dd8af206cc26e54fb8af253eac29c73724e13fe6a908ff92a9d61462e793d8b09f54848cc584da8aa5482abdc4c313ae55ec24d5833b0664052c20c43905f542be36590aeb06702ccc1989930e664f1c7df58338e6639dc01f8063278624a4c20983309860acc051984d0932053c24d86590d8e4af436e85fb0fea613c0bc837b0406422c170954f0452008c08a826eb09f0d841d2839d05f61afc84587550b6a16e444e584d80c660cc261803f308224a424c9307004608a49649016925b00fc157892cb0970c349e2c1dd278961260108268b08f0694a0f57258932126ca0885672e496116101984385ee422ac02c1fd01da60148455841abca60ce9e1952120256096c12908b086a110c44e5825888210cc44e581fa7861b1c7aa92bcb01f11bc2cb580580460b84114954eaebf00b414d86152b215d3698380229d873a742528ec2ae2b1c8436089ed27a64f0c17492bf0dba1c1c382830b061a5ce4bc0974d2bed3d5649489152b220c0ca2e457b8af25d7a059c46d016615ecb8a966f2be63d52c01c73108a6547ca2f5133844e44cc2cc57f985d21c1abfac10104415f16167833b039e105abafc1a70b255d568f683b129f55c56065857b20095a9617b8203019135fe3638d7e8ba3114c2e88222abf75efc4d496c6a81f15cc2e581b90a7e503aaa4c5792e3e54beb1a898aa7e30b3cb7f4b6985562da2943d71f250e262a9dfc0f103394a4e0658ffa9aff57ec9c2457b894612c40598f57019615ea533c0390c2a54bc48b82448af7128c0598ffa828f195c47440b39afe051c94980db016615ea496c33704d106162da908a81671284b7e806f24aa11b458f87210d82462c2cd849b0cb2190424c855501663d7475b8ebb22620ba49df9503238e47b42bc81a714ce0c2c497892d12624e7caa489992eee4afca1e81850e061fa4bb6846f0c2218044a393f094cf0b3c148807d14ce073c19d8add0d2e09aa533c46d02ee1534871853f14cd57ee7fc945c816707f406482fb087202cc0cc457b88da15ec58f55ad83ca15fc2d6551faa2e0c429f3d6c710064f9aa8bd39f125d53ee0d284dc8af71284037849b0c82126433494fb260e493c360872109f615ec17493bf0e0a471c4f480452a2d540e22581a5075e0c34bbb892ca77f00b4390829b0c2a5f126c6c94f1179362e0dc93be8af7362c6c6857aa9f71284b7e9254a94b03b40e48132a85703b40e58d66a7bf0b3cc1e53bf8a7e51f2949c14701964012859c33b02f115ee17486c10e42119427d92930e0a15ec2be89e913de4e7c96989352a5e1b6c96497390616184430082312bf60a9a0a3cd7f028e42ca9c2c6150db542ce25884a108da2c7c037849b0c825bf43998f691e5a13c436082e90e0a27b44c9971e828f35fc25080cb00de126c32096fd028e25064a09027045a13c439486cb05d25c524a0d017045a54bc7fc92c8828f032c80a80cb1fa61ccc25080cb096201bc24d864109321554b7e8669007e0acc051815d1f7e36cc6db90170d8e13c4174870513d227bc4f692d3126a264c96495e706160c34b9c850d0016003c118841d054e08540a38940a15f0ba43824fa9894648d27b0cf61094a12cc7aa4f61a456129c7b04f2788a60c42771c1bf0b965b1c899941e9d8300fc16d4d7f9d82032c6bf84b11d9312bc7b24ec79332276a760d0051d4b12bc8094e798bae113c1114e7780c600fc9f1426784ce540a732c0192949397e18e832104e139760ed983b03ad394e01981b128ee393e2bc81b10b2938ee0fe8fa89c671eec3de806f093d38b60e381c3215d3886296854a9c3b15e42b98f269c3714fc6f84e15ab12142a709d4952165383627884ed230d382e11692d89c0b525485b4e01838642e26fec7bb093d37b611694fa9bb306f4a3e4d8f89ee580a6c1c57f11dd35fe92884b31eb935ee2b986cb2a3d241646793a9119625d427a83c30ce25aea45dc57f03ca062a454c323063e066a3b0c4f121e105460a8814b1acd0186c0180611bb10f7e251850a86a712bcbaf434f89465922030c03308ca0c6418d80a911962294027899711a6256c494834f062e01849c28e1325920b1426a84db05c203240ee8e331c0a07f47108e79115239da030c03308ca0c6418d80610152232c452804f11a21d6c4cb88d3125224541a7831705a24e1470992c9058a135426d82e1019e03240ee83df0ec207f41a993df1af51d86170876127be399472e88a98e82172c3aec75d0e291d860de8d831b1e5fe42e5830104450f7e70e93df1afd0d3e3b093852b5a0d3cc198ec91c090d3e1a7803308ca0c6418d80a91196229402788cd131a23443ad88d312b624a418b83151c260b1426a82e111520f7c18280c903fa38ea454c31706320b1471093bf0baa5c7c0ee96a48ec3018401980a9119a26344698929122a0c6416893850ec260cc1a98e0d2c124b249ef98251c16386c6bd95e51c291d86a15806105a200cc05488d31252245418b8319062a1d847168ded1ca6609c0de81cb058a6094bfc8ec71d82))) (q (ReplayFast.packedGroup 6 0x1ccc23296030f6a609c96d47f9805a26344b584750c021844b61898b12ea4e7c3998e431c82461c8b495d525e6580cb5d86dd0a46271c3fc93ea8fc7015c016898d12d611d44c784650d8e22ac18c87e2918b03b41034761a33608967878761044a1ccc9e395c5005a26344c9898f12d64f4c4f693a92d864a2423a87930c0223b4a0585d5289e4e7c39993790a6e4e7c39984650d8e4c94b0f943d0fee163c8e990c12362473472c91cf1caa47540e7895d105a1d0c51396a116b521c622987fb10e1089682197b724d6410ca8291d12cf608944b889292b324f1c93b84d50e361ce439b927124f2195441687170a0b0b84a2e4225aa0a59ec8e892772b3213549e38505292a43bc14d96c30a6a00b411689251182231448892d30eb60904a2e832505c20c1484581dd044a088c0ae819f0269249611687390e365254a3a829b005a0214041815d001249c493c8655105a1c5c170945d124a249c48988ff1ad95416c369598a08700b44c6898f11fa24444b593a923a20a6c042808302ba058c00580091adb0a6cb618535005a090419290ef026a410c0e791412c9a47ca187c1dd04220c3a4abd5050f011d8678789571ada1d82ad9c7332d951d8639993c70e6600b436391950c0218444c68993131e4f4c4f693a90ec2502e27895b28ec31ccc01686c7232a17ec4c6896b2d8614d44768761312a4e7ca0593248ec325acb618733273e4c9436384650ec2628ac45c2370bf135b64ab87331e1e4f1c016898d12d611d430096c30f264a24969939f0dee1ccc23286c7264a622cc5585372c3e50f440187f723de47dc7378e7323e223ec41687430caa28944e696a12d7a35b2c55c733131a4e7c99286c7005a25ac23a86010bf65b0c3c9853525121bdc23282cf312a23b429b961f287a1fdc87690eb1bde37cc87988fb105a1d0c51296a118b962a63a185e8b1171ccc4c6939f264a1b1c016896b08ea17ecb61853511da622cc4a98a8b11725acb6184650b0a622c86d58a98e6626349cf93250d8e25acb618465314f0ec4c51c5851289575602b95d492af3c3c4ab98a3131a264c4b593d324ee1ca4a4a90ef2d8614d401684750bf66254c4f91f2861f0c3c84558a5a15e190424d58a3acf649dac4fc44b1e55625e148826eae2b085c56149579e1e627c38d87390e6e255cbdb959909da628c93556238a6a59da4abc7370e721c6c37b8045047a00b44c6898b131e2654b11896b12ea4ea448796c308ea14d42fd8793312e43bcc4a91f33146614422589572e29628e91b927124f21954aac589fa78e1bdc11e802d131a264c4c5898f132a25ac9e989752752243cb6184750a6a17ec3c9962321de6254c4f82a5312e47cc22592370baa6286c259700b13f5b2c8f94957837e07240768957044d62761d781a516115c568a0926b0b9e5c52c4bc4ed00ae5aec041829529593c3e7878f2cb00b153461d4f0f9e1e3d9cae28f349e87195424f4f1d90063c5e36086dc9e1f3d9c3998f0f278d3c4e17095029e1f3d9cc4b84ef09da1354269898d12d64b4c47e939f289e1ccc02292bd0dba17ec3fa9495313a11cc00280032a9e581417083a91e1e5f141d8908b03ba200c0378f432d92601478e4f0f9e263c5c2ea85932116069c0fe8f0eb13b14d478a989510063d02c4bd897000a00dcc4e5379900606fc9bc589d931a4b4c9cf873308ca1b1caa796050dba251417083a90fea6274be288032c3e15e47a18e3b1e396276b0f85791e2e38ec787589b90661fcac4cd89904dd625602282cf312962660108138b12f263423286c7128a25ac2398733273e161436e5895839e0cecc49c139004209c2b35c1c911ad52b62f694ad0c955756276802d131a262c4c7896b12ea4ea4b6184752d76580c041879304f2148cb5f55c58e66571296dc6c105d2579c47786dd061a5ce438387e5079e149496d95d4ab671b044b596c325a64e7c399846505d2609caa782c9215e251436e9739061a56cc00587e5083a1ecc292966b11f662460b088bc8fc71804308802d0e661194ae184ed25e626344c5939f12d625144ba86dd2d8614943f196bb311f23ec4e689c6b11b14a406d588b89da2512c44c33b2ced55b611080dd2ad914a60658db9019614a2c43c6c10e4261d2c42d81f12e1620e30a981e9ff31cb47fc585982e66162294c529200952ee2bf94bb2b59543ea8980c9028e543ac40c40704dd61fe2bc9634aa7f0dc4a9f587da5e2553ac3dc4350802116a8abc6150c12455aa36c6c728d961e61ec9704b0ef03c40115875807218548ca587388a617641125871863a0c84137434184ae0e5420383408a53032c294586f8e5249dac36c4ed246d191632290aeb0d700e4a4b5869807a05c40758132b0cf1ce4c0d58658992028ac31c2af05520dea294c529202922de17182e51179156606f805f02be156445b494187520b32294c0b3128214a4276873307be26344b592e31fa561862228414b0bf072c0cd49a5934a16dac2ec14b06f5616619b8d668a5361644a0823d00ea02cc276873307be26344c58975132619a46d98db70a51616e0b880eb02b561668098733128261344fd494192823feac23c33b2ded5c560f298468b4b207c8f0452993da25ac969939f08ca1b1c95e89450dba14a4174971525921c1c00585a5091914a63f186010c2216142398001091a) (q (ReplayFast.packedGroup 6 0xa241bd590d8d9e5232c85c98d119a5072c84c5770b293c8e26984d51e45641e01e986902720c8c1bd59058b9a4ec2c80c1bd038e412aa3bc033038e51dcc80590391f205aac80c7ff23c554963659524b1ff34544308cdab1fb06c488658fb89861262722ce4508e963e63b9854ab1ef0e940bc57a7ac3a584cab092b304f626f49a097a6b1eb10dc38a58cb83964c4a35ec7bb0f6e1af2a92c033319550169d6961480d7066c07a8780803f011cc38801f00d650121d5c31d2a490596bd689aa82bf057c0b283ab117963ce6c78975119563c69a880a6828f01b40a358efa4da07f48a14f59895e128c2588f589d873b0c25784a31d5163b625190da9bef528c6fb54919af6071ca4858eba81627b44c997c2b1d3129c91c58e79ec6129c91958e5a49e128c91952b7a56e3daaac5d58b0dc11c763fd871cb1c749d47b595e5247563863bb88149b2b1e8440a4d939b2a364c1bd58dfa9c6159c24f58dd8ae61642c6dc6150c12473aa97d52f2f8542f619d90bc87e70fcc0cd401b8042006c09c49d3934a274ac6cc6570e2d42f685e96fe8e3b1c7478b4fa99f52635e92884a5244d63563db87b91141562e019958ab1a75eb41bd58d18a7e438ac67c6c10e3e1b72c66c6c10e3e1b6ac65c4ff31930bcc4ffc9ff0151631e84384a321015f6e05488d3119624a495697dab18b1f9c9f55601ac02142ac61c8c31432227ab6ec1c72db9630627785c7276162f6c5e87a10d7d62fe2c288eeb17b1afc35e85f30c7906be1d781af2eee5242c5dc2e103ba02e2c5cc1bd211d55b60d185d183ca1742847c7fb211d53fea7f81e52ad91c063d887b30e0150ae19d942a8be308cc2f858b78c1e535ab11c5fb2c4562d6af29254b1675b64bc08702821b003c114810cb1634f4cc4f57cd8b965f329cad739272a0c32c57c5892c95609ec1380a8816702cc05298ad88da13aab92d8452e4962ae15792a0b14f49c430791d0b14712bc938589585c2615ab07c53f0ae6583a462c0eb118962363fd93e0b0db129c1e144ad854a12b2c27d2a72a4160ce4d5908ab04f60cc469581b88a6089abf9c23700455f161c887c6af63059411357558e62606ab65c2dd06660dea2bec6c90afa23bab50c687169553fe0d194feabab1e8431e5589a6ca208aab7c333074d502e278940aaabf5624b24553d88b22282a92c39306f5543e19a8134aa0b03bc2a554fb875e579aa68c3a90fea104aa06c70d0e1e1adaa05c6c10e094c9e98483c6a5b715540ee9810a5b315e429f81ad0b2546c619b8134a32b50fc2e15169866e0e9a8b1c58908e53f8640186e09dc70ba4365822d2805382e3078e0a9c0b1fec99247cf86f62da43e786b692ab271c99397b88a5305042db43b190f20bfa07dc43305f502ce059852901f60ec4c4648ff845250321d8c3b123151d8636097b087630ec47ae92531c86471c92792d90ec247b4225802d11fe010c89881bf12aa03b40e4955f2a9523fe0f28ee28ec300b40e78e0511fe25cc02780091192384c29a924f2a4a1d840ae916929a244c23b0c8ff005a38144b489731192384c0278057249e02141489169263e11b423292270ec235ec92a4f218a5a499409849558b965b1c0df916287630ec48c548ff805a381492e808301020a440ae916887633d741d892d92f9244c21d8cf5d24a6390c8e38f5d24a64b641d888ff12e225a44b7897312b64aac97288c9034e46548f6844b12a923fe0168e0523da112c0d288ff1182479c4aac8031e4123fe0168e0523da0694225847510064b6c1d788ff07c22554040895b042626bc7f043b1a5b20ec44b4896f12e64b9446491b0876300b470291ed07624b6e23294faa5b339048714f138e42495247fc0090016069422583af2c0a249c47f890d030e0f840ee86d71e26422a8d8c1a7255615e42329755232b15e40c082cf039e0cec70985350b26165c2e287f52f8a10641d4843103160f1c0ee87f10b7d45a60e7833b27e242f60108d66a0871b0427b88ee9e1f1b0427b89449c8700b49718615053625cc96c88c92add268629e8537134139060168163292a14fc0dc953c9c270cec0e78045026a04e40ae8021010a0a449f84e0588ea11cc2fd8535312935b644b845e924b10dc41f48ed82ba0a44b3b48718e62175c43840fb8a5202cc07d988c8a0f171c283961f131922ae4c693c68ff3556c4c647e38ae6556a3b0c499093e195426842258cbe127a07dc0fb0ec20894ae2915481f71d841128f0f01f61fe4b3d919d0e66142c277850f00de01149f193d9308a1354719802d267646542fd88ab2d8625c49e186dd309e195424f856716d2543c9ef87e291576114037804527c638cc29a91990caa127c2b38b692a1e14fc85b833704de09ac01080b102711fe678782250ec226344b596c3273e1ccc01684750bf614d49928e05312a1f8e401916081f703ecae1917e81f71ccc016898d1326262c9cf92d312d64f4c4f696c308ea14d42fd80fb1c1a1f8c36087f91c266254850915e8ff300b423a86010c225b0c4ba88aa8fc73834016898d12d611d42fd96c30a6a1fe4a4a9895217903ee016898d12d611d42fd96c30a6a4e7c39984650dee03ec70998950d8e629c99240fb805a26344b584752d86263c9d4898b12ea1ccc27692f32c065aecbf982a10f6a05044e389d3116605ac07d87e29157) (ReplayFast.packedGroup 6 0x5922046c6690a060dac1b482f905f60b8471a80150a020d7c4c3884308a6619c230892f01b602344668ce12e7a28f24c3ce350baa0dac1b482fb09ca140c00a8d891d3636b44c3973d1cfa233427689009b133b6471a836b06d20bec00a89871b6a501474f4d8189ca3a6a281ce35002a140c6c0898d119a5cf46da45039c6a1cdc39c871b06d60da417c82e1002a135427685031db236246dd8ea92e7a01bc46993e3125251742728e611d26011c6fb4d8986d60da417d8e9f130f0dac1b4877f06da261a51ec4a11b765bf42728a3d1b5d360671a85d50a121cdc6c08eca9b0f14041b5836906be0db47618ea91d2612ac5848d929b030dac1b482f905f61284b7e84e5324135e639b92fa947b128c6d649e3ab060c224bcc01512f20b5c00a850101ae39dc06d49a5802a511a4bcc9791ce1261e32a9559182925e6280801506d20d7c22d8321063e0c7419183d101b6035c0318023007a076a46dc0151b69050e2ea80372fe214fc269960c81830b4431489e2815f128cae24015815e65dc27380150196030470f8e271c56370c276948b255a050c4c58e3f0e660f7a060c4e901810c4e2769624828700ec190831d05a609a404593e28183139c0578015019665dc01d81430182236c27683131d2e39a46e8873308960b9c88c973e91b73ab46eb85278e6613ccbee971e86270c8418e84ed062637746e7873307be26344c9939f27a64af4ad985fb312d0c4e276948b255a262c1ef87331da1050e7258e511cc63724251805d1479030601d877d0eda0c8418e82cf04e209a41598636802b13a4057997709ce00547138e971cfa1b1c27680c101963742060c22d05ce446402e80c0802b08b4280831308ca00e40598d811c7e35e47568ddd00ba128ca4582e711b2236c95692d312d600544bc898b28ba11cc23a85272c265edc36786cd0f26261c0a189a49b031cccae28d7f09460b9c6eb4d7d85ce35fa51ec73305ce5702057c4e70a020da41af831f01b2660c05888a9015e35f46c08d8901660b5422d989d1b0d02be28084e733020364cc180b11152391c1af836b056e0da414d80af05aa116c6f28e071bfe112c99040af8a02139ccc080d9330602c4057835f06da0c7419180b332d628f26f2c50109ce660406c9983016202bc4548e4705363d2c1af836b056e0da4190832308b666146f2802300de03145598ab71cda0c149794de59c460d7c1b6831d06460684cb58de4b30b0c7c18e83af26422ad41eb8bac9c8f0da41af831f1c3e392c70180b305aa116cc4e8e46b307140406c84e9330537a61b4835f063e0c7420784171022118251ec36d06be05d41b582b71c4e392c6c48de9053628f2cc1c35f06d6660415b84e70a020c841b683230166389c74b8e4b1b121ccc14d802b25e639f40378023008605d46f4816314a96606273850106d60d7c190831d008a660c9f180d90186661413882690bf60afc3149980b30b0da41af845b063e0c8c16980b1016606547138e691c126276225989cb307011419083230046011418e8321059e09a4138836b06be0afc31485fb09ce660628080d900de02cc7138e7d1d2e13b42ea96c4b2ff4aa4c2b59538956654a51ec1b9147965f6014997b8e6e0a949794a438956383a105ca430426082c58e4a4394ee083c5215321863e0c745c980b1264156de17395b6b2f3136c2cb592f845a00d4c9759778076514acbad44f09e617540d385792e3e25143698594b2e7262cb695921b2423a1aabbd577119565c60ee983aa2330c7c19181dd03c2067470449b582c637c2012c32106465a0c03785550046604401291191369514e190832328a565be1908323007a514a584c063326d025e59283d316110236046809727c565b60c081d2b2d705f4098596981c24b52cb3c1e515555c5e037968309364c1c32c9716b2af12c4cab4ec99d923d32ba6c06f09a25a0cb86974ca50f069c9435965801a58d2cb1c8cb2c2965862fd85350905617e07683bf30bd657e404995d9146227c3e8883106f5656e2e5924eb2b33ae43c05957896a483a19cc3390c5a09aacaad87f1315520e07681d6917715fca4188bab2a7015c4fc95931c1d654625184ab1e99653e0fe80c8b29b07f42de594b87520672806c22d30ae4034b02594983fa065ab3fc7f52cfd651e1d4994583fa60eaca1c0ed30bd65062bc81a7211d64fe40191f6b27b520ca34593b92a24e5ac9cc5fb2b2164de02093e2ae1700c40564ded8d965c2c6f659358d021a3cac8522dac92563c91659338c16314ac98c14f0add64be1938246b19b5154c6658d7894612bc92258178072605ac35cffb094a404a6d1cda51b460dea9d9d3b330d53ea6c6b84af1f5131562ea85c71f81314e6298b9b0cf63152c96c419306a074ac95d45d23a542960e390a491ab0b1c23a822911a964a629f90b6a80b5014b045927963a2d144258b46a6631dbc9985925b24a4c6c1e859259596066c56788c332470f64570592189463a7ac8fcb2d165619cc59758938676624ac8ec1bd1c3d646e5eb8d2d1a4e19ec5ec5893808e624a0c3c1870316003c26d82cab2330144707591785c20ea416243f384d639941f94a1383c2284cb645167838e06f48b3589388ea11cc2fd8535312564561f5819cb22701a42608498b2230dd41b181789a7b34f442c8d3aabc713b4af1590fabda))))) (q (q (q (ReplayFast.packedGroup 6 0x51e15581468ab33d647b041e983d215624b2c41d12c952fe23394bea6af15cc9ab4a1189fe2842b2bc6232cad616e06680b29c470e7c711553981da54e2701c7971c0525e601f897886730ac419c45f18d9a17c2c0dc06530b55fc63ce8e20ac0f0e3cb03554d82ae5532a86c1532a1938be00a8e2ead7f1844b5f512f807244ba1d9c317076554ee014953aab0b12ccac256cdb0e25b32bf5d8ff1a315e0e64497831ab15f6e29e94acae970a6c0139733254a233c005974aab7b03b4a9c8dfeaaaf010431782b3090609acbd2880e9373555c4dc88cb2b793a3e2768e8f142d5e9e95689752f4d531607681c9298904ee02e882d0e2a1c4417086410275502e38f940aae7f17748f7557b80d255eab85c6c109f66062821c467208558c6b5488d3119a14d49e1898d2c615b4601984a32abd50c625e8069056618bc40793b3a8625b826c2cd852e59284e4c68a1313150d4e25793b306a5391601c84af0e6e183c722568988ea26b42ca5657846e196c2fc55a789da12acad3562f8ef618e22ecc7250bb158969b782f8ac1f1b04b1755b58e4a0bc497d55b18e6a3c9aac1c77b0ed2153aaa9c4ff2aa53fa62598fe8a5231c2c948554d8b6a5212a7ac4f32cae0004ae0548d8ff664faa3cc73121bd512ea25921d0e6a4892a25c7310e5a4882a04c1c72e154ee698887a70ef6152a990d88104d920ee386844110754c563d0934d0c79446630a94d4a20f37dc6f498629faf636cc534fa59f4a4c547d288611aed3e96433885110ba35d27a5c845109e33e23bfc36d0efe15aa775c84d10aa308a76fcedf1fad3b96019947908ed3b7e304860f1fb1278e17389e301793b6643695a89d8717bca464eb5836a4d4c9e54ead838a583a754c7190e2620b43ac4ea783323a661d495e69d270b9cbed4e8f8e524ab44c5971e942723f49568a129cfb1b0439090a09ce307f42df4e6d8baa1cccb8f898d289e4e7c9bc4e69ae7a234c46893c325ca50f426d98b89cc70b9ca1e95172ea93986253964a9ca317bc36a87e12919392e39484f10a19391e01380ac9c7f018c0644e2b850e17dc3314e2391261a9c3ea4e1f90ba61e2705c2112ba138261ce97aa9c0f0cacad882a69c070e0c080832e9c031ecc2f6988e9bff153407698591bee37a401f91eb1bfe05c49dc837a9bff1534076930928565a226fbc76531f137a63bf876d0a9537966f28de919ee21546ae4de990a621ac6844de590ce21944268cfa9bbf011c19d82709bbb3e3c0d68fa49bb717242e392569baf49bc2e9924e9b9f21cc3884dc380ae13b4258958506a536ee6dd8e011f8536ee0dc81bd1f3536be01f94f5014536ae0d880a69b47175cc0d4d9d8a62054c07b4d938f3a1f5a6c4d5b52fdd361e21b84310fe5361632090ae9b0359ec394898d1c2a4b4c67fc005259128f63eb86b6934b0a747054987ab3e285a4bcc321063a18a4aa648dbad22257a437c29d0615176696482e90a07512c185434b8b8e5faa012c77f06da3a7c2b59682802b140400a802512f202cc1a58e971612036a1a5c0250a0225e4059834b134a2c2473b8e4a8697005428080db11b65ccc466898d0e660094280897901662c241a586c72b1a3a4caf28e7d324259221a5c8db004a14044bc80b31612389c3999733119a2634b738e8f0696018c06481fd1c12068ca4c8e988697236cb9988d312526252046c50101ad00961a588cd131a02340128e352e3e13c476a408d804a023471a80150a020dac1b4877f06da176439f8979286e140c0fe834b119a2634b73971f278e13b47538c151dbe13942578e8e8ef302dc06b45d986d20d7c23080251c6a1db41a588d3119a4f4c4c687790e7a1f5451e8ed90bb2114cb6883110d221a2461186e519fd1de64c38e35004a0d2c466898d2e3e13cc04680150a021de41b487150e26207c41e8655147a21bc6ef93c7286e01bc25085b9093121be466898d11a626fc9e985d908a621bcb6886910621261e71a88db004a0d2c466898d2e3e13b427988d10eb6023400a85011d6a261c6eb4a3d9c6a236c012834b119a2634b8f84f311a21d6c04680150a023b946ed89878bb2114c0de9409286d009646d808d1c6a1c6c39c87290e6e00947758ee5220e3ad4a028d808a070da41b694370e2a20b410340258e523b5439b871b011a009427784ed0e2a20b476f91071d4d00961a588cd131a1cdc38d88db011a38d400a85010a061754acc84a112f250dc38a81dd105a1394c9096fd004a3b7a4bcc501002a035a2c8d43701ad140e46d81bd1c690d2e51e88da811b25e471a801506d60da41af836d05c2140c04687f5130e1764c33892f27a6513c96989931b0a5c7c26984d50b2a1644a2e819f0372069c29a8dab1b3a0d2c6d14d859c6a0b844c39867125e233451ec97901565ccc0cf991d05a237a24c3c979011a20443fa85031c6a00546df85d5037a5cf446888cd25ca26342ca84d32e3d02360468979063e0c741b4835f06d60bec39f84610dd61042046c8db12f238d418f831d011a02acb99819f0346105c16888a91c050236046850306d625e41b482f905c238d418f831d11a623349e98929131a0c34185844508220b444c38a3d00de36146c384af278d361e730945d09aa5c7a6c2c2e11b0a13947494d85853a4f546c299371c9528f6754829d1ca1261e24289fb1b0e) (q (ReplayFast.packedGroup 6 0x66b421a8d63013602745f98d6d0b7e07c45538aad0d222a720eac12103a90b661cb978d05b12e1633486630cdd2e0e5f78b288ceb2d0c59f868715790b6655499ad086a0e5c16c4183b35a10d45548397033e060c16cd7af02f106964c2867483070e5ccd5818308be225c7d18895335a10d416c8b832aba13a48f996811a3a026c35f963b234a06948a34b8397d613a45c142d9b356060c22f88971f462fac44a99ad086a1b4416c8b83872e139ccd78b8330b6138c06c809b01125f54cd84b83872e5c641a187690476138cc2d82810112036216cc2d9072e55740c1845f112e225412882572216571c140817885b31b4416c4183833e66b421a8aa92af25ebc7d18aa9335a10d40cf95792f5e0454bd283972d16139ccd78d8729b201a4bea809d030613a48f981bf036644320c1cd390306162c2c7846f1a31060e5c28cc7170634fc0c1880322352e162c68ccb170a350e1078183221134e669c858b0b1a350a69ccd390b1e35426c3d68b335a55e46b1998d022a10d41b997a5063a16fc6c3808932620a04cd48533067e08dc3c059b984a266de0448280b31b66340cf8aa9335a10d4abc97af09d2139ccd799b581660362cd7d9b5222e069c8ae598d872e03440be568b833e0e5cbc784e908be22343d28aa9335a10d4abc97af022a66ac6b1881b0eee66bc04d82572d16138c2df8715331966be6b199ab335a10d4abc8aa9033e5ebc22f8889111a0e5cbc787a509d2206c3bb8115335e5a2c27185bf0e2a66c41338089331b036484580b30ae2259ccdb91ef331a477acdbd19316de66cacdac1bf0366440acd9d1731cda4862cd8d10b1efe027406480d8b35f117c4468889072e2aa4cd68435033e55e4bd7955d1a3a442eb1d86bf221566b61cb845ab3570e5c219845ab3530e5cb8c834305021da411d59a7872e0a040119719007e05d2cd2c435040d376e219828907552fae1cb811517d5375e6ed8dd6b347213c5b059a196862d144228b46844b01cc112599fa23a21644228b5aa14b216c5ac4d6990b235a26eec23504d907060e081c3214907060e08ddcb33b224c4fa58c989fe1b04c644907920e47b2ccdcedf1fe1655e237921cb237448c8ee917520f2655cc8d51658c521afa88ecb5916ba21345b04d6996ba21945a24497892e35a2885d10b22ca069c88e510b837e06cc8855937a21645941d78acc955f156455791fd0956481ac8dc1e115455a2e273819b1f4534a65f983972d152fce334963b0cf217cc59d8d6317af1c5433046799a52646c5eb86790d222fca5aacb552f5a19825aac65f1ac61c525a9cb5516a62b043398ac296a71a345a94b55958a2d5c33b8b54b24317042cf91ee96572cac33c869115812cae55c867b1655571e048817c9ad314cc6b2c7f30f01358e3dc84370755358621987bb05160eaa694d91b17ae35a433e8bf88a272cbc562867d16a913ae371847b0a2613aa4c2c985324234a433f8d269a4304840ed4d1d813a4a620e0c1c1038a06cc7c441c1838242925fac84517d12fbe55c8687165d19be33795c697d70d143b580f68cdf2fac33786890d0a2fd25f5cbeb0cf219f45f74beb97d61a446b146759a3a19d46b0868b1ac519d633c86751ac934766908d1d0ce6347ac90c6810d0a35a294acb550ce22b1259dc28716752cf6c9092951aca64dc6b14b3b851a0a02557c5591e9d2aa61cb843108b5168621894248b3f167c2d08b3b0b522d1a2d0c5a30b422cf22cfcaab1552167c55752098e661c849045999892650faccbc6fb2959665656b8ae10b122b4abeac26730710a0609297d484fb0a0413e571b87425a6404d971aabdf1fa49c982e908593b661d195ee85f71c3417d49b19db226c2a9ac1b92a69664e385908a920b2414a6b54c7805a531ca0e5991ab5606f4a20598f89e65f74b19597589e6078496a80bb00222364956898b32e966368ae84e323da13a48f985d52da626342788573245b4b4caad82e90026553a391c7232459623e12b988eb3170f24402427d84fa008acc4c7870cfe1f0acc3c6151dc966162328d7ab30714fcb1459818ae61fe2a2bc7ab04e144f62ea94572b3107c60f89109227a4112a9bc78b2a8254dc5024249805601fa121c249000a090acb9cbff109a300acabc3af22454fde9fb920ea2b345648ba51578bea08ea658ccb1079633e25c7c46d22ae45648d24b7797162ddc37e8b8eb27f1dec3b4854ab26f19dc5f75921b24264dc5f6866d17e564de343867b1ac1648634686730cfe2faa8acd92122b2183c8bb59218c12182c8a7591da60e008c24b81590add63fe03a817cb1f30dbc1b082b6922f564448b92bcb19b13cc50997b2aac35584acf95e2944360ecc658a20b1731c54388828b0cc526e627e81bd137158d6b1a9972afdb6334b6955a780ae569a235c53f2fd908be235822f1149629e17b80c8aca323044b594749827087468c43dd982630941ee8c1098270f6c1eb8c12a72f1f944029651272d6256343823f1c3d623e1ca978ea21f19fcafa4c45875e443a621c8551abd2dd657c830316b52dc63c593772a812dbe5b78c4316e216a46284b6f988a2dbc2cf8b74988b16842d18c44a9bf5edcacf94deb103537cacf96e6b0f31ca497952cb80560a6c9654f61808212f403480a29eb30a6c15291ce9e9721447a54e0b8712382a764d9571d91) (ReplayFast.packedGroup 6 0x650c5754aef95a22b645698aa732ad2bae0de98fc95d3029435f9211315a148455448259a3a0494241808f06762b0404983fb07fa0f9c1ff8397063a20945548ae9153b19a4b1d88970a422a72574c1b1037a029457480330152233c4b698ad0a421afc8e78b8f2aca163c62b4ae9a2ea440c55084352f5d20960558adf15b22b845668a3515622a9c46587870dae1f941c78add0f8e4e645018ae32726211421488251af6576a16cc02f05b12a860e88aa095834a643cf8d1d011e0e5cbad87d702f2115c449809b15461ae204ccd3901312aa6cca8ac11552313a560c58f0b1a30da554c58b187d2a8e3dd8b3b07552a8635f92a10d692a76230875906de0ae4b1d49d9863a0eac8f58239004518ee13e82b883070aa46ee409389d218ec1cb808f07fe0f9c1fe83fb01261bd4ca1819b033210d41d58765068e060c732463b93b2023c1ff83fb0126358c31d831d072e0ff4a6c8a9d0b7e1bd404d8089013a138444684331ac20eac230849b0f7a1dc43db87490b3e2e1477049d9863a0e5c04783ff07f6024c6b194d90c762a7437a89d9333a144c04d809d0cde3584270888c953b10d4c1b85bb040d276637a83970e921d2c23084350866223606b8089019118ee04783ff07f61bd444b8c0e83ab0e5c0948178812707541b7808f07fe0fec37a839708c21d3424b80931bba59741cb863b02f119960de90b48c770e5c04783ff07f61bd41b784610e9a125c04983fd09d2075404e8377063a47ac3a4889327320f9c08a8b3b328657b43378b750a2744fc0d381b11f85125e27480da892b06c40d68fa087735d1c7cb42d983864e2ca69811083ab023c1ff83fb0dea0dbc0c1c09b0305074644b84608307023c1cb846102ea1d249d34099969e2cdc2c48b3e811f0e5c047836f08b5024621383b8811f2a84334975b154219a416c81d503a22fac0c199ad06e666ac6b18aa92f4a0e5c446808f01320244bea8ab5170612545518714892b0e5c330863b0ed20a041a24091872e5e945548d63335a0dcc0c182d917d607540e88aa1111a023c04c86693356125c55a8b830122125438a8664892f0e5cbd28aa91ac666b41b9818305b22fac0ea81d11542223404780992aba571c56840998cd20c742508a9d0a261ea4bea92ff0be6125a047c669072e0ae44ec8099011e533a551c09d15452ad655a929516992ad655a8abf0cda2b0255ac67b0d0e2d22048c0911547147c06d488d95420e5cbc79369111a19a412689d9011e0a02446d9ab03060b640ea81d115420e5cbc7888d15463474b1d4aa38cd2358c12e8b530be62f5a446c88d08bd2a861cb8aa10f4a2a8c44487d695472a845519369024a0e5cbc782d903aa07445f58183335a10d4cd58d6308be223455a817d013a022404d8ae92fe6422cbea80d70d7e2d54b834ab5872e5e3c0be809d0112026c2df926904ce1afa551c88f08bd2a865518d6303aa2ad455092992af266e416f845f0dd62262574c59b3262167a551c397156a1e7cbac834504a22cd2550c397156a557416c81d503a2060ccd68435083666ac6b18aa92f4a35b422f8843112a2bdc5518ae915422be457a8aef15e61e4c5f78ab32f3e280c9c9977f2bb6166c2d486f70df22bac578926532621dec24986bf0cc12a8e1cb97a50836557457b8b6116a22cdc5a58b4d263a2c5c5514b61872e106caae8af70f1a2d845ab8b5b17e62fbc5614bf3af3e280c9c982e92bb52d861cb841b2aba2bdc5b08bef06062b1a5f7c257013663e25b0c6d70dfa4c745138a29140e27c439d8501060657d4562809b01b52bde58a8b6115ee2d3c5ac8b5d0fd21bf44118a27140e57d255acbef2f4a060c16c81d503a2358ccd58ad30f262b24cd6843508360e5c54f8bf315be2ad456b8d6d15ba0c0c5588cc7813605f255acae115c621142d18ab497e75d6411e83970f3e0d14bd28ae115a62b8c564878f17e62ac41268281011e0afc35186b115b62b7437c827b0dae52b25f9c30315ba224c22f4bef85b207540e881833356358c5548bef0f3e5d6456c825d1c462b24558830315b92fbebd2839715b260e412e8b7595c22b4c5718acd15922b7c558878f108a57bc501979e966b66dc0be4b178f121e3c5ae4b0fa7265db255acae115c62b7cbbf8aa3a6ca1f024b3c38f04ee0a9a3eec6850d122f920eac183335a10d420d99ab1ac65e940ea87a52b9e13a440c881b1086223c444888d0fba259c55a8aa315d22ce41818aba956b2d1c5768b3516862d0455e87890dfa5624556c68d2f3d2a8e0ea87a52b9e0e5cbc784e910361f743bb8819111a222444799ad10864da40c18435083666ac6b18aa91546259c55a8b0f162e1e245564b1795ea2d5c1818ac4962701d406c4b0f8b3649942cf4ab5b35634a2556c7c114064e4cbb68b75158d259e3d295cf072e13a440d87771032139c04d82bf09c616fc41480d92116616c2b889670b3e2ab2551caa3162e2c4c58885a3104a289c503910f2f362c3c12e8ab483ab075422f41f190b621245af41d583060b64cd681d503e25364554843517d6032c1cb97a509ce026c04e80892faa669ccd4825115b22b44569846f3236665444b8b2b912a1afa556d1ef336648120f8c39703e205f2553ca9d1705144e5958512953b2a7434494bc953b2d343488abe83e355e416c81d50cd25d6ccd580cb0306))) (q (ReplayFast.packedGroup 6 0xbc439989db13ca4f0c2118999126a264c508830d10ae5b4a61ac14d02f1306636390a0982f33fc0544bf7806606c42bc960c97e7200cb594bef90161e025f5c5e10bd22f5e39f82c0979b21ccadf4bab87160d5e10695d081ff085c07f885d26ba0d5c9ad4b89873e1f52446c88d01b52e1619d80473131296eb8a8a5a970710fca324b77887e61725bac79107b20caa5b9c79d2fcd2db6701933d2b95102e205934a96c30e84b8d809b2d3208f41ba97050cd20afa0b4c389127e4ce44598961069a05a25aac44511363e948fb479f8f3e5d720c7c18f07810e66b8d9699049609640a643478f3e0e641a3415982b2597a5a8c9c5127915760a085230202157499f816c969f14b40934b4b896a56ea099c133026e0cec0eb4b498fea5aca59fc4a72d752cde36584f713112cd636084ff13112cae18f83232d2d2c5e2b985c72d652be6bdf88ca95ef01bcc1f4af5804e4fba577c58320852abe2298bcc955b172cc084aa38a362702380c0270e0202a24ecd41d254e4afa48fc78512ce211448f8a0f2f3d1f9e17884ff2e451c067f2986c8b4f02cc5848e86884713c436089db13321c044f28935255a0bc450892d1017e0c34b9c842332ca169cbb087e72cc127362f689b7939a26dc30e49c1802a3ae2456c4531725225e95e93a10179220e95496588f83234c9e192bc8dfb0b9c95e951706151be649792d328b91a2e95e94552d3d11f60598b091d0510ae27997dd0a1510a60138e1487570b9ccbf948a871f10ac09f894284eb174c2eb916e811f11f42a64089811e0e5c859808882fb05f45628b2f0d1e2d5a0bec17d15721a2c561417d8d221a345964089acba023c0448af4824b00cc4568476822b04545a18d691681045608a8b5d10be2d5a08ac865214902261cb8cc7011102464238b5e811302240ea8af7011e0fec1fe83e707fe0e5c04880a115622b7c230843716ea1a4468e8ad0814310cc23040918112075457b808f07f60f9c1ff83c9072e04540508c5b1742317c61f8c190f1211849cc843518c62dcc3f4809112a2281c0928d1d186102862c780a0824b0e3c34887c6814302240ea8af7011e0fec1f383c9072e2e5c61e8c17071e1f940928c41108a02844a78a252eda166c2f1412583aa023c1f383fb182e0c5c57b8c3d0f5e02241e483971ac64bf49b88275186a2db42138091028a363208ac08903aa2bdc04783fb07ce0f241cb81150e36075457b808f07f60f9c1ff8ba118be30fc60c838f0d1a1e240928c63109a2ab450187c2824b02241cb9346822b163c5cb8c3d182e581c3f28a03129a0286048937116d9022657c80a10112163c3e08883011e210c0ea8af707f60f9c1e48b97188230f460b96070fbe1e142148a03140a4e4c4e088230e422012044c08f07fe075404483fb187d022604783fb07ce0ffc60c8883011e0fec1ff8c630f8202844418897011e115c4218089079210a43f48aad14061be44118a25129e57740d381b1035a1bf40928115075504963d487711bc636a419d8aee822b0e5c1bb817902fa023c19d8115024a220c44b845701121ea41cb89d915de2abc38b8fc68dfb023c22b839715451be657b808f07fe1bf437c8b2b162e324c6b08d6e9657022404783ff072e2cac6478bf704ba09fc04d82b696570c746b092a117552ab64a6939316551f060508897011e07541fd83ff1876163c62d40a1912e023c1fd83fd15ba0c741cb808f07fe0f9c1fe83fb15ee210c22b889711062b3456f8ae115c61e143f284290142280c9c98823263a1be45648d6115b5028656f8aad15624a8405087c10d16647a595c08f07fe0f2421487e901225774bb688230302166ccd28b771716358437c8b88962f023c1ff83970f122ab4bcf867b1ad62a8e5518178814302840be4af9872e331a57bcaf7112a52d257bc08f2af204a457ac3fb07fa0ffc5544aef89d2139c31e4ac1886e20f2557c4331bb657b2550c0d909c6034a54ec43710fa1182412cac11f7206e47c843b9ae920ee2044c1d501111dce3b9854e830700fc0c141d18d8e398a044c08f07f60ff41ff8397063a347441284e301122aa454e8b1708c1022604783fb07fa0ffc0448aa8812709f415b4089872e05f41cb808f07f60ff4abc8125104a138c54e8461112a024c57485c503a20f9cca18d1d09060cec04d8089019658ec551906509362a845688aaf31b62e3c0d39146955f45640d3912295433ea4903998f24390746412808f07fa55e409284e31a3a120c04983ff072e02642e28af5153a05f404d8089019617a40e888950d7e58ec551849b1f52481c90e998f20f12a7622b85e88ab32abc2ac8f48904b3474abc81250906023c19d882501260fec1fe83ff072e0c746638af701322a84a5a8af915de2a748104aef8132331c54e90250ff6315a550c09908ae225454e8aa11fe22bbc61c858f15b12bde1cb9579024a023c19d8cc71a3a120c412809307f60ff41ff831d15ee3f347f9966515522be422b8b17912a2a8257ccaf90bd12bde049808f2af20cec4128edf1a3a0e5c66383fb07fa0ffc57b8aa915f3148459585212f9d2bde04998ac95eb2ca4686858f1a452bc606780b295df30c461f846f18ad2ba644b8758904b0e5c4128178958306f40e190b0904b2b0468e8093011e0fec1fe83e707fe0e5c0928483198e2094574848315de) (q (ReplayFast.packedGroup 6 0x32b46b6816f17bd0d06421886710321ba4698417582d634dc1e497890422283445995cd1a1e0c14a39888b1a6105ae1e4838b10ba0f6c1ec83cf166632b4662816b150605bc5ef8395071e095c09683431a1e1d9cbce83c5141a2e0445981f282df0f241c581751a4a1ea41318349025a343cbce8a0d11660c04641816f170207ce09f82111bd905d61e497a11406240c0ba836306c20c04641816f17024c6c210813f042206040f980b705f105d6bd08a0d11664cfc1e4838b02de10e45c09425027e08443b3878682d70c741cb81211ca255741c7823d04c209446928bdf029a5e843438175141601d448e95f712ce34ac641843924cd04be6738399195a04bc619816b07920d6469b83db079e2ccc6628121276e0d043b38bdf060254646414359ab9e35b45998bdf079a3b1a0b5cc33073232b40978d1b02d6573c2048b332f4a162c687416b986634d41cc8cad19ce346c4348d37113a47dc203858d166504be61987c90c762f7c68d8ce71506087469a8399195a04bc50688b314162474434844704ee0c1c6418d3102d604fc5c0816f198a0f3c1ac8d3682df267c2188d3707b62cca0b5c38b146e05bc0b580291c4601dc18c8317063622bc49482c486b31ba41e4838b088e09dc641899f198a0c5c1e68b3301620b7c11e82631a4a1a1c1ac8e2302dd0d661ac813f054e2e0403a8d1c8f93346c6738a83043a34d41cc8cad025e283c9a488690716115420f841d1906331461983ef133e22748fb463b873232b431d825718651e1e6f683448c770e6465683951a36339c541821d1a6a04bc5079349141a22cc434838b0c760f24bc7889d233d18ee22a834d083e05bc64180751a4504be6738d1b10d20e2cb278d0f0f8a1f243c386691a4a4d745ef9769072a097408e812f0c754d761c587c50f0e34943e4979b1c0719ec6988b619a564a4499f43999a6a346c673886907325e220bdc09b02f50e6669a8ce71a36380c54183990f1621a41c58a05141e4ce49a4832b065a03e45b08b3306ae2e040a5823d064a5a645ef8307047e34c46928c330dca02d605a82da96c334d41c5878b0732281499c832d01f20cac11e8e0315060c944348b6117be0c1c11f8d311a4a30cc372934b81620b6a701c3990f1621a41c59789043a2814507933926920cb4ae8845501fa2e0420e8b33198a10c4619439990d20f241eb83d9079630cc5998d37198a267c3f78c832f12281499c8301060a2f7c69880b10dd20b7c11e96df01f20e645418e032606343a6f6c0f902d535b6204988e88630fd40c7438f84ae5c0a13bc3011866339c1fd845f18660c0467383fb07260c0c6988d6d1a36210c22d837104ee022454142778f5e0e342188433086a33146418b81062e09dc1c788f3140637b4af5464d879e107436882d532da4e5a11fccad047e34d434398951a6e4d2cb82884310d2219c68d8d310c9a0c046958c830e1630cc37485210ea94d2ec4a8d3707963314619899f267f0c04641533d87260fec22d4ec7860233144cf8c82998f052c663464d870e17b413c823f0f2a0cac49b893d139627144e3864d0c360c0436084f723c23b1c36e531d84f219f415352fdacc602aa97ad4e3093d4aa6a7c80c888bb02d422e4f7db18e41d222ec45d0a364bf42c8445d88ba146c760c0b501ad1176954870d0e1210dc440846107360d9496192f508020fa422e80c31efa20f42dc8e3b093e146c05a86eb0eb2036cc568ec101464cfc35484c5263a0084098933ca67f0e6c38d80a309421aa4262931d004204c49018fed219e5a748fd4e078f2a08fc703533dae923fb298ecf4905b53df6419820703360064010851b016a1bac06d875905b63df405152a991024aa297ec8810e1a4aa297ac88108bd4b5e09f96daa553146c3758754a5331e2c07e9295a6ee577a22ec39307f61172933c7bb05160dea92ec71105161c528e1c1b9037e3e3a891ce2b0045284e2798a130a1942ce39987fb0ba642ca887c73d0e2106ee22581bb25e93a4e1738e93221b1b1c002800125ad318e1e98aca98bf317c631510b85a21bd2881c229312d42cea0b8fcc882735546ab885d19e90ef63c083bd08254296b0597329ff31c2444e4fcd81524eb4b1941a9836a06a48844d5fa4ba3fa26aecd5d1abe217467d4fa590221d2437a410382060cb262fcc5f184a21146114c5f90a2212c62f4c6398c6309c42e8c609e930e4c1cd826e9d070b446ef44a5894a3a0a770c38516e110ae399842a8df31be4185496f8f4a0d1240ec0e10af214fca4a896912de4aac40e92e52c213b7e27684ab2b313ae61b78361057d183e30795909d071b1c8e14e638d3e499a728c1212e31388e3d782951286280c6f6c2a50f91378e20f935c8bdf1e343f085ef0ec502ee27980bb2b3e5eca6edc00128c526462e385731321363617995329b0f4afc4ed89e5255a21b49688001015122ae46688aa8b5f16bc170881f0e2935be03484c301451c8e25487229ad701d46b4c50101b1358e96997349aa312ac9c04d398a0202ca694c50109d202ca05ec98b255a02f2691c27f056d347606380d29a1b5164b194cff8e6e4692665c561093d2d7e6658b5f10ae2d0a665c85110d22d1a647c78d1ca1315e1738ff880e701cc32f849a98830ba46f64c3f895e27ca61ed67b295a5fba61cc7332da1140e2819734986f) (ReplayFast.packedGroup 6 0x52920a3c2f5028d0d663cc8358876310dc1d84b75834653fa5b8c3c932492d86c6a995c827713e409d4b558e3e55225a8c6c12d7d007e036801e96670d94c6f4b1588ca568256ac6bd22012a762629556828706e40a14a8380525fea2bec4fb0af928de2338f0e942706fc73c4a0d83360ee2505c3fd08bd24861b78920940f19c413c83cb1c0d273e1fa8a18911b02c444649678f321fb440a492d886663d2490c36308c1247621990510141240e7c989929167110c17f48af87464b1a444c39f153920761bf8b7486af0ba41ab47e780ae56123e4c1ed255d1f1e27c8e928f870e6c0504789a5b2538410994688f0f5284b34478585224ca2377c57920851b963948e148d1f1a3cbb243498f560d221bbc7bb06e60ddc3dc93f88c9b175450943df8e520f7a31dc53f2c7d06ae0d58037103918de3d0863687b7003c00592ab255a0f6a130c25104c2008a2c5d85132b512061b2938e888f01a4c7d4097812e0f2c1ec8b1488632b2cc918ace879b0f34a6e4423943239c220dc1352a0a04c21f7c62920250f6e0f09752879b0c8c07a96f0878b0174c104193833e536c0e0417b832605ea1ccd25d25fe1c421c8d00921ce5354903435991122e221a8d8d124050d0e1a1835118a22134626435785ce41f21a8c85310ca31821a1cc5918ba213c625434186de198c9b7432f8e56362215ec4fd0ae64ac2144c7210fce0bc400092f884fb17b44e7895d06a226f213bc7210846633a0bdce2d02f607147c5423f8fde206a0f9c42b20a90756496802130b105ee0bd8193837a470a0bdce2d1f6d01960329876825b0e449b5812c82eb053c0a585c282df0e742198b7706f6053c2e1416b898a12f4331412d8f121f1a081c27b332d03fe1958b51251d025607c832e811734d4673838b025a03fc04a8cad0116040c69b840d06822dc407c928c8207022c04a8cad01fe04b469a8ce71c3e08f40818cc507ea02c416b410390ba387c11e87e52a6e1b449a5408b9a6a025465680ff025a339c0458103047e1a347018d248207339c2068d3710ba4d541fa8cc5081a34dc673885d0f160e2c195832d047a03e432681031a1e153427382da82d31b1c37c41038f16339c1c5832d01f22f7c9be8a83013605da045c09501fe04b40978ce7020605a45ef80b10a424a3406d81d7011603b494282d682d334d411f867b0602349469592911905040e0b48d34812b03fc096812f19ce34d42038103012a05a669881f316a9025638d8669080e067c2e280b10a42036c8f6850f131a2334055809517be1a1c14e8d2504c63f2a04ac407072a0e3c12b82b9012a046413e410381fe101c096812f1a6a339c1c5810302d634dc3c2885d0f8647dc507934902d22f7c1ca838f04ae0464095827d05721d249454169880e05ac69b885d04ee320c058852102d22e047058d21150505a606380d6820703fc203812d19ce34c41448b5481ff04b40978d3519ce05bc69b8103195a21743c2838b0f8a2174599838b141e4d241ab8b8101fe2a0c0a581d50b1e343a07fc85d0716283c9a4835717022834459821701fe1154687841b083e10743d5954d1906331468883ef2f324c6c07c819306920d14130825106c6008c061937a820734d4673816f1a6e21743c28b33025a04bc1c581751a62040c3e18b71141e4d241ab8b8106862f7c1808c830a42031c76041039a6a04b4599816f1a6e05d46988ce710ba1e141c58669057a2e041cc8d25020605ec5ef834306b224845418075042e05a20bdc67b16c1040e081832b065a343c11e80f901fa05ec5414399864a34d4673885d0f0a0e2c11f8bdf2f12281499c834306590d661d08cc6868703e407e8a830742600215ec6691a6a04b4599816f1a6e05d4698832519ce21743c2838b1756258c9bf810306560cb4687823d01f203f4541817b1a4a08fc3368bdf1a560e84ba1417b8cd21e9c372817f0c7212042fa85f31a5619ec5ef83a1186905d6673885d0f0a0e2c0ba8b8117560c1c4b18bdf26fe281c195832d3312550411e80f901fa34943348673150634ac1d0817b050617cc3319621057905d642e87852f120e2c5029339065a03e407e8343150505be599812d1a6a339c0b78d3106b205d4687435983e6219c1c587890f86281499c8103195a0a266b6828883e719fc0f987a11a4905d66738d351a62219c096838b0f4605d465681f316e2550407c80fd141e2a0c9a4835717020d0ec0083a105130c1c5ef41f38cd21a3433f867317be3494695825b0dde4d3a0bac4092f4a2a0c10b916082df04bc4458c0e82d71024ae4412d99ce34d40968b3302d634dc1e68cc5133e320c1eb8cad1ada0c045ef412d9a6a339c097816b1a6e0f241c58341025a573c65683cb198a267c3f78c8302de349411f8bdf03e634c4cc48a0313965e8c9468d2b01f20a0c0ba41f391164d7a0bac3a10716662450293392dbe026c11e82b682df1bbc56a412d9a6a339c1e4812f02d634dc1a08a8302de33141e58cad02ea07cc5c0813f04224a3407c812d26b6343a0f9c16b1a6e2a0c0b78cc5079632b46b68bdf267e0d841b180c705f105d66b68bdf0f4a0c745418d352aba5e3c1a28d2504c2094408c97a10d0e008c50688b30602320c1448175170210fc0aa8b8324ce1aec7674175871607ca0b7c3c902d634dc1a0899f0fde585c6418b8102ea)))) (q (q (ReplayFast.packedGroup 6 0x18bcb70812313ae045c2a4854702e204a411a823704d6199c16e86b90d761d543db8893110a0ef41bd4e0da33a45540188dc58d821ccc2768fcd15de02a2391c4a90e460004aaf4aefa7de2bbc4654dc1895a35fe272919a998b20b42f04c3989da119cb9a8ee312524bc44c989db2c66160cc6744ad895a23cc61c9170986f00542809511286d28de9cf93250b0e556a044c37501125be24fcd915032d262616896b68c370cec06044ada2e223cc8cd84ad0066128caaf8737233259a4466898d119625d443684a32c9600cc27693af2abe1ce403084672fa6160471b861b1312190436786cd091e122c02f89a0895b00cc25184ed095923ce1a78fbe8fcf1cac951463b8bd216f21efc72907bd1376caa97c287bf0bc4ae0434f8fce13a41a784e722fe13741ef42ebad460bac9a089bc87bf1bdc4fc904f1b8a3704826905708ce13b425187330a1657144c6898b20924e7c969896b12ea0b3ca4a902d039e624c000848f257a4c94a9086c72ab6180430896bd0fee15d49f5434f89ce13a447989f907be0d3c714918722da4614178863b039a0bf4cc78d7f186e633c8a8858d12570b3c564463ba30e45b423282f1221215e459a88e1125655fa1a7c8f31c1a119c31d84db291623649568a3713160c5c286834f0ba633148bb827722f128dea4594272cce128c8bb463b91e6522c46c92ad13160d3c8bb8a3722f10f7e4798e0d13f2413c82c904d20ae18ec36084a307be073cc3a898d20924b4c4b582cf31260ba4002954e8c7738348279059209a40b439484a30c751f9e27484e7209645fc26ec7e722b61372825c9f9209e412c826905709da128c399850b183326349cf8c18a2bb14fc2c9515b894645c2858d49f13153c764c6898b25a64ab49648e2580164b4267fc73319fd370e39b84dc987b12a48cc44dd89da599ca4544d789ae13724fcc0cb13930e3479649c78af2556a4dbd4eb0b8522fe21b88792b7d1b9641683988ab7544495445078bda26dcb5e438da89245fc1c684e70a0e00ac27684ab0a024a4414d997b118222fc9d492f312d6263c39987290a1245dc059847508e65e9c82b450789da12ac233855b0dca00b4014917721621cccae1898d273e10ac3638c192ab64134283915d0af245ccb7d910892ab1b1caad9325257a5af42bb8575100217b49f546e58dca1f9e399919a8dcb1bdc02b84ed0956119c97989f91b120a844c6898b131e4e7c4b589752752580c04081410dca38948bb955b264a4af42bb857510023802372c9553045156e233850111e627e44c6899313164e7c96993d3255a156c372802d0fcd156e2ad88f38e661ca48d5455b8a0227e44c592ad0dca12ac27689f9131625d4b018057131e4ea4040814113264f4c4c6896b25a64e7c97982a11b12119c3f398232c025ee429b88f313964c8c4e399850ab51f9e8bb91790d8261fc78e82e905924c94884915d061a0ea43fa82cf039a6182372d14f22b602cc50b9048871b13941c644ad8dca46721c6d17f095a0e344e48dc2871b45fc36884e9095a4cfc02b84ab32f60e347e18c3d22e90e368bf86d1071a13b425592f92fa614248b887e7119659a47df47e78e7245fc4ba87e72fdd4be64c688cd283a3efa1c6d33f09560e34aaf8fb8895b13a499f917f095a354414d98791f8d12b699f86d1095a19a497c533f804e00b47dc52f980ae13b425592f9071a1ca47e38c3dacd2531cc8588cb295e592c3c98975052a30f297cd1790dca3ee26e1c02b09564a4414d997b117e4ea49798975131e1c6c39c97ef2fa646a432095592341272601584ed09564a4414d88bf27524bcc4ba898f0e725fbcbe985090fcf190430dd3d9233e20b488744ad8c3645e425691748c370e346e18729234d0e36276834f0fce13b4255834f25e6608cb008d891316263c3c9853f0bda25d49d4861b2c062f7c4e48141071a640a663c4ed09560d3cc1196011b12262c4c787930bda09e44ba93a90c3652b46c78bdf138605046634ef7838e3bda441c2f311064f32523c85b17b9140e174829b0a052776136826b046e1eac3c0431986320c6c452420d85061a7497f420b84160854108820d148d1e9e3d389dca59715e49c452afae5a194cb8b5299add6134cb1449498a6a5b82088c5571291042e088800302150a36143828d00454a4625592caa51f58ec97f867880cf019c1474ff99ff2228a8e1c4bd2d05312639584b5278d311e6248c470ce22e628c9c3d91ca1440639690849ac7358c4c650e7818e056a3e4c1bd0f9141563949212a0a302cc84a4fcb89da578cac7848e9bb7142c6ed96009f6f10049464f9384fe1c4a7c5cdbb29ae3f0c80481431f353cbe29f90ee9e530d94a264f0f82020e12767cf671d8f466c0b190ee9d833ca479798cd1e1539e68f693b11fbd0e0e1c192989ca31e4440e9653100938b68c991ec9c0f47b42578e069c4763b48714e0b880a117a703d1ed094647a21c0c3811c0d380e48586be9bdb026cb8e4d2baaca4c349c24d25842a5742691c4072d19347628098ac9a230e6c9a34d0f8fda1e64a44437386ce0dcc22d4cc7a64616da662c583128932b62c188ee870b1e2c1c24c35883a4e5a607c36506ea0afa1c2c3852cf25e22599c36d16650bee22082fa87b7068c1ed4bdf805a5a4a5d5c38326f92cde2338b36970700cc23a4b818086) (q (ReplayFast.packedGroup 6 0x61040ce4903869e02bc25584ed08ce140405983132c120fbc4c6899327a6240c8118f9b0e521b2cc4f95871fc65bec7d74903802a0d3c1899609131a405c48192d309da119c7538eed1b423e3c01f82b301820b446ee8e65066609b436582e92a2208a4ac382cd32963e22753c4ed08ce3f7cb7d833b01823a9c77749558baa166c11e84ed08ce015c76f898d1326263c9e993a9148625547fa8f911d5e3f6cb7d8fa71d4f1b2cac3494184522502255c34f187a139c25584ed1cda13b4368850101664824b8f898d25a6119c9098b551a5244840fe81cd1d4d34a60658f3c895730f4276834f1cda3b7c02b898f2752290c27386d10a0202cc86786d10a0202cc76f898f27522634969944f0baa12ac27384ed2f9234a41678e130a6a15ec8938e55ad8a2d442fd82291bbd34a62768467222e2d548ef4c3d9a5239524aad5e3131e4ea44c58975131a25ac251802d12aa5b0c23a853d18793f2e16d8c4a9e8f058c7cb4f0589ca3fd274cd04d2029395627384e92421374e47e92d3030d331e2f38e0d08be2dec66d809d041525560168cc725e5240e225872912050bae39787fb2e9e5c7a057c34f12aa0bac05785d509da39b47e98db71b663c126e6c1dd0eb9306661498a91859255617580af2029079e41682c50b860ea405dd50d033902be27381e7069e02bc8e78e55241d02be0f3834f0176255405749c798325c7a4aac527069d02be2ea84ed002a39b4b19898d138e02bc969873309da119c1169605062e25540658dd2945b032c82049c78baa13b4b1989d3138e032c189905e93a7119c27685d5330258ca4e3c98d25a613b47368501138e274c6e680cb145a417481790691d32650a6e6d1b90166418a516c03b0196373482e902f039a650cc6580ed2a720ea40fc949d2c0a242cc87837b23d608a451649c7931a13b423389c693a740fc059911083cf139c0f349a385f21c5a26ec98d132a513c043890f0b32042c1ec822683cf0d3c7a384dd1346484402e85d50946413c01c96092ac23f2ca6f898d1316079c4b592ad12ea11cc959961313a65e8a4d1d21109da5c7c4c592ad2e224acc4ba805d3102175423384a3209e00e47e58ebf2c26181418c87b304f616dc4d089a30aee274482c959ca0af175491184a306265584c6690fb03ba56bc8a644dd8baa46ec25183132ac263340ee84dc9e8f02ec78dc0cb21293c463a182c09e0b13b423387332c6625544c64e55b1b6413a05dc0bb0a0202dc06c44dda18656bc88a40bb869e02ec26e8f4687030c2c002800f0b0a0e040874e0f900650ca6e3c7b30f6a122a4aad2d3273e08b436392bd264a615caad96052b0e180c30987f705ca15d4a8044dd9b82371c76f898b12ea5fbc4c684dd0f664b4c9cf84ed08ce395439989549b9714d42bd44dd80ae12ac76f898f2752383c4c5846709ba119c83090c122265f246bd91cc9b8f37048e84b818b7e60dc2dd4b5185d2553a0f5c6cf128902ee1a784a309da17541899609131a262c4c7896b255a25d49d4905716a20174a6f98cd01764accb88961d2c2607740f5827b0f662e0478895af1e352e06233802d2b4e5b0c18c94e92d452d464b585010166128c27684671e0a419c6e58dc7205e015c01695a72d865fbc041847502ba14d429b829516a22e04ac3903ea0af58244c58975255a26344b585010166128c2768467209e00e4bef860508e6415c02e94df25665c44b0e9613063216dc3d9827b1342268c2bb89d1128a4166364864aa0af3704785504f8946582401c981c85d70bac274904d89ca3fb2825c53517013d1e2738f4c8bdf13948db42eb869e3d1c274944700ea58244ca890f13264f4c4c6896b23ce175418986f70946005428090131fa636dc6d98db91f2e1cf401c803d08ea11cc30b86050a6a14dc1758f8100c641341e485ef20963eb22f7c8fd289e175436884ed08ce069c2bc95870b2a1f842f788b911f22854402873908a6368c1889729053205b2826c5fb1fa63f7c0df844b2e020774a1b82e105ae0c24b3f86f4a09703b40e5802330d252749709513135650da7a3c34f09d258244c692d3202e5cd47e94ec3b0d20dec0b9950e9d5f1ca4c4f4e2989d2511a70ac5e908be336c706c44b1e8d30161818c049b8b1754280873908a65c7c4c9899527a6243c11181dd286e0b84c334d639ac6392a6e0cedf2b264a426bfc47508e61e4c29b8ec285d758244c58975255a128c02e94df01764accb0e82eb2c2530f625180572fde020c13c8729295928de257949693931cdc01984af1c290d3e1a7917e91e74aac004818c871b1b1c3f3434f871a0d3c04644ad8f761edc35d438d91e612b41c68d7f0e6627240178a37187a13b42339199232e6604b1c4c3d89da466425492fd033e3abcba849c989da30f470a438d9392018c256804111e60e341a784e5098a371415980a323361ccc6e0802f216e051c03184ed08ce275c0b88e0d232e6604b744e0d802a38e4a898c369b8b12b427288f3071a466c6e0803122a9370627684671f9a02a42e288cb2166171c8cf9197105a39c4ad29108946f1ccc2768467217212a4b4f92fd146e2632449c715018e16fa391d15702b10e361a7850101ae37044798733071a46743919198871b3704479838d069e12b479680630da200542808e0d233a371401790b7077b131402082b30146) (ReplayFast.packedGroup 6 0xfbe076819d3196286213ec27d0a021de213ec27d2c123fb213ec3ef0c361bdc245827d1ef5122e368850101663fb21f7c48d07de122c30dc4a31fd912367c38af11fe5122e4aa8f81138e186c28085e1131625d44c685d5047a13b4246800113a6190424587b51fda25ac23390111b66587c3678d7e93a70acc39e86b90d6e1c4c88788891432031c04e8e5d2626082c7d18aaa891b0acc0a3873d2b4613b400a8501091a123c2aa86410d6e1c4c887936f1432031cc0d837b1cba1f4466349559f0225544e3cfed06263e5a4c3ce0d1639255630d8995121e262c4ba898d25a623f403a85d5047a255400580010012017c4c38fdb2e0259340ee8fa71c7e645cca2498781f22654487898d12d6479c47e85d508e63f7c29e844b037e59341138fad2bf2510cca249558e7a13b4280848d091e15543208713221e031ca764951815e02f41ab944692832654487899327a61404baa940730e5109607681dd1356088c0cf985886af0d3c1ab85270849141e387889a899717542769632884b139c1a783570996128cca889410baa13b42339633131a1b1caad95870849132e1ab86f7069e132c283827d1283032c83c450789da566437b823d04fa3d3c399850689970d3c2769599131a0d5c37b846709961b1caad958704fa10964c6939f0e6639b499287fb0b0e28b4065907f20da1d0c16781cd15b909f623384ed2b322634aad85750aee1b1cac3898b12ea4b4c9cf85d50e6639b495e93250c22161475f800500025814163848f084a5e143d9827d12a1240e0ac981a8e3f13b4acc898b12ea26344b588fd289e175423381a728fe15e4ac3857b13a6165436186c50daa11d40008003091e1234b6487b303be2682265c3570e660d3c276959906ae1b444e38649069e175437b823d0a02141c79e82cf09963062324c5013369141e23384ed131a556c363939f257a4c944008585131625d44c6896b25a65fbcb6185068b4b01140e480ed2cd66164a9c83a923d65814114802286af139c274834f06ae169425192108b4b13b41ded0b12b310d5e61e84e92129042e2808648817b02bc1a7810b017a0d5c7c090170baa240a1abc34f06ae139c1de805d0baa65d448185d5243e16948a483132ac243dc0ee9312877b427438f907886af0d3c27383570baa0ef4481c9872da50ef61ab9213216258221abc3bd1ad213b42338b550e3e4104736906d059e073448182fd06ae40cc0dc8ac8920707243fcd5bd03e91c7e2ea96d3131a128c969939f0e3e13b42338b512ab64c9400285852c010ef6276907d0626582481d898d273e0ef478682b30e6639b483882cf06765bb495e43bdac12263c9d4898d12d60c4c81d84a309da5b0c29a8e6d1c2641c205ec10b015e0ef405e84e5202902f6057810b077a0d3c7c08e8f00ba13b47fa80bd2c110ef6273834f1ad60ef427492811d1e426a2d2d21f213a128c18998cd21ee07248a443bd869e13a41de85a524220acc7479609062613b481c872913264f4c4c692d308ce1b2c174989f2b0e47cc823966b12824fc22d2c5d51e163d44ab084a30626077476095af1e310ef682b909e821702bc2768467069e005408585a50baa34e43fc944912aa5b4c4c6898b1af6012c368850120363bec31784c500c60ef415996e1101e3e6429a815d1205255636885d50a02408c80f8f010c5e15cc26283bd2dc23e7c29a81b91a191fe636885d509da119c280895501663fbc2b987f92da534e61a785d5015e042c2d28d3908da36846dd84e52039368678290269a730d3c057810b0b4a140469c8ddd202e39542b985d51b42392a72acfef20363bec18996090e523e644c993d3313e186c8f74ddd8a0202bc08585a50ebd34e60598ff294870b447d245a5869e30f427386d10baa13b42338501148634e4b6980b3131635ec2ea96d3131a4b4c6ee81b905d2169269cc6d10a0202cc0658f5294871b4427684670a02015c76f898d1316263c96993a9148634e40598d7b1bbb17548688e6d23de0b3c72a4d399dbe263436884ed08ce34e43f1921a9b77392c2b98da1a97e2632503c50109d2192605992108957627c8f74381b162264a085c0af09da119c1a784ab021617541c090230e3e2d547d78e6d03fa3f8cb7d8f9b1b76654c77e8e3f05c2169638f96d3132627b4360870527a626349698087273e5b149168b51264a579c186830b2e7200140078585140e043a1c0c34f0baa042c05784ab09da119c1c0901716aa5b4c4c6899313da512400a834f0a02192438f862f0096036c262806305665b84051853502ba60a46d081fd1c7e170c17085a49b43240c7c446498da214041de8eef1cda5bec77943bd80c60ef21c0c5d50da213b4233850112aa1c7c36080b316aa5b4c7d389931cda07f44f68fdb2df620947c899531dea38fc17087050c925b4c4c993d3131a4b4c043939f0e3e5b14916932507022d424aac50101663fd2481c08725a62d44086c0050219042e05784ab1206255408584e52041042e025834f0baa08f400a85010c5e13948138eff098a018c15996e101460ef4725853502ba3e744c689950372513c043890f1b46089c2c98599021615dc8c94955815e12aca244903869e02bc25585d509da119c4aa89031fea3fcc7f88ef507de0acc3948e4b0d9626344c9958727a63e9cc4f81fd1fb638fc16881831cca))) (q (ReplayFast.packedGroup 6 0x183429e847085470a8c2288310943b171cc6e4a07803259d20c6c6cb2ff102be0578a07031907ae2bb81ea93f70c2c1708dcd0191191e689809f17c102be32380af0e6e281c05780bd13f626344b5947b2099191e50380bd202a02bc3958646940f02bcb1c898d119a1214b9e834e8c331cfcb5644a38886629a096c0bd1fd9042e465973c8203040409640af890a02bc08584ed09464ec424283bc852f587c6f0410b852e186408589d3ae66132e46989292e69042e265810b2425271e403889a89970a5c30c973311a624a4b9a82970c32042c2729277006213b47e687332e66232c46993c308ce132a30cc619236d271646692d3182d186650382968a0b200ccbc93ec85871eac2a74297831a042c14b80bd1872405a085c2c3021614144e98d511e9a018cb9988cd131a234497288d3125224542768485241e3a1c7458e891d0a1c7c90a8a2d24221864906882d17ae0d3c88782e12b3217540de953112a21284867803d13ae008c07595128c33042c1618505090a13b44e99733119a26345169211241e1c7c90a87431d0a3a2403188d125ca1d6c46588d3122a00c405e85c72dd25f4cbdf84a10d9e1b341a781bd1bb2271cbe6878f219e1fd401e89492b2217ec30c86f5138a0b5c50e998a93a7042c16191b70a0b281cb9988d32786232c6a8803109da12144e98505145a13949384a2d8e66286ebf1834e8a0b018c0209733119a263446892e50eb6234c494891500621394262834f14365f94935871f0baa06f4bf1927912921c6cac885fb2dc214d4bff82c109b6141250dc06300825ccc466898d11a24b943ad88d3122a00c42e796e7037a37644a4853532725b824e9c4ed08ce274c2728f66940f13b424284e5069e5f948e842c3858641d408582c320c200c4b9988d311964f0c27284ed08ce42544e9c73309963f324e3d73311965efc36688d125ca06f4be687e11bb21e3c3ad88d31252245443688cf26ae07a44a888fb060a5ec445b4951845a00c4162945d0fd6136c36696b30b261e3c29c895d1306286c4e288050c3264ba4a4c291060e5c4c051471f8e72602230dc2c5044e4b5c11144cb8d8e32b4992432f87525812161c2c3065e132c8db432f89ca0cbc8e884cba9425cca197c4ed1d250b0e2658297817a3a6213ec5fb1291063605e8fd28217121405740bd814a121413e818d017a042c2768485052e032c1a795990286262c956948b16a90a5e0c680bd09ce029424280872b6e032c14b418d817a139c16180a509da119c242834f010e12a4b4f872b031a26344b5861b2d3e263439584a90cd20cbc27680750a02119c2428e6d0e3e0b3c0e684c918311c7e694906c8997017436384ed0e664ac4cc7948b0b064e8a05ec4e7017a281c6b440bd89ce0b0c052848512a212a40c6832f090a0d3c265898d0a0219a4266872b0952042c27684671cda02f416781cd18311a2e2549270865f12a42154313906e1c52161c32f014a121413e429789d241ea0d6c28d02d5043615295b2817b1b4428080bd016604320c6c18d13a613a40d6831332fa139c8928f1f085628b20d6c4e913a658e44c993d3131a23f4a27818d32fa13b423384850af206b4ac39469248251fc213834f0baa63342bd81df0a72150414b955b1e350a5e3f587372ab61b341618d9906165ce447d82971179191e305868a877b17541a7418d93a6063408595b7077a58e44c6810b09da119c2bc84e92ab6032c81c418d8626042c0c684e7214d06364e99639131a513c08584ed08ce12142bc958709d20d3c2ea857b034e16543c79639131e4ea44c58975131a23f439b84ed08ce556c3668f191bf665ec1528d892c06000c04286470a4606340a0816707650ef6065902a862712141a78313077a1c7c4e34b5589d240e24e3c6d102161404059842b2055042e0528485021609f62548086821709f419789c716aa274c27384e90216032cb1c898d09da119c83d8dd51ba24b4c36395870b4a28b2085c4e92c72263439b84ed0a02119c24284cd15e235a40858e6d17aa073c1678c19a73e556c992858715a12f56b1c898d25a613b42338f3d32f6001436396052b0e0ea4b35911695e312141a7432f84fa271c5aa89d309d2139c19787372c7226349cf80cb20f6419495e432f8a02121426682bb02fe1cdc1a785d515e246ec79882a5065e2f645e986410eb222443374af18a02121414e8dc115e12d566e189d295e313347a8817f17a92b2624295b7010d271e4e984ed08ce12141a79599131a25ac4e383bc953b073c19d809b02690ef61de850109d241421dec4ed090a0ef41a749d3814a121404349c78e56186e3048471273e186a4a0d1b12ae1186e36398132ab50d5e39f845e84fb02942428669010d04367839953206102f686299531e79021e057834f017a0d5c4a8827d2026140406b862f098a5b8429a84e5056600fc031880f02ba250430d901512822634969808709da119c7cb86c7021a587c17582c7202240641708f1092ab139416e8a9c8c3718bc15984c52dc2018c407815d0a6a139431089d70a92151c094811702e209ac114861b05b925062ea84ed2c66405230dc5d5002a2634a2792d30af6186cca1985f07521e04b028dbc8c3700547d88da512821e04a8988291f6509f64a8834f015e02f41ab827d20251236b7d994503fa53da245c2d12ff9) (q (ReplayFast.packedGroup 6 0x53542fd80e1238e1f8c043802f2716232c95588cf11ce2344972853f22621e248c547e3a94614fc9c588d125ca021c24287e331ca37648c547e3a716234c4948087090a421c03181fd045a0324170945d058a136c1d49629033a1714a86994c81c3128429f873d12f20acc01f87e32b46459435c879f0cae36bc135826f02ba0e940108109251a038489880d71356065a5afc4530bae088a3aec1dd018e1d72564c08709d24012562cdab2b524422516c08721c51a3e0f6970089531394254808709d212b43c392028ba3114c2eb8cf4895313940439251010e421c36884a90ba2021c56445d18da212a42e89645010e480ca6491c68ba312142648ac5007e018cb228087145a480c56286d1095202940438485294627f4b34918b0bf6234c46881bd0c324f4c3ad91ed16be1a3c2e84a2d8bd2495c39a8a2d1a292d7e22580a503760c3434382e116be1c540ed8b2110fa2d5a5afcf0316bd17467818087090a174422585cb06120b8438982c10192448c46290e496bf1c4c16080c9118a448a587c1bd2e7a234c46893d30eb62bc622993da958b021c9288ac509ca5912562c08724a22b1436884a9010e1cfc38d92572316471c0188453053a416a562c4e515892b2689c8f5c958b1cfc0439257090a13242f48a2d18520b4470a918a945b175c8c54981814a036a4a0c1f703f6060c4d59863307924ce05b80d2923303b40e5813892034ef40eb487790ee56fa336d6250e2512a6254909509d219b247ac087210d23a66aa851d1a5919b67c084a98cda12a40439252803f08dc023801f2fe609bc1408119023a2502414c047026e520c4a0480f9e06591c023801f101e094419b82610502046407780eb023a25043c095130cba23a2407c26f101e38ac6e74821a67a116c1cf880f84de38ac59e466d89d219b2345cac3157e19fc562466d89c212b22cecfed09db14fc7cb44ad810e4012254c0cd20290d2e016942908e905b62709014817b0dbc97f936e815f06c47924087810e02f4a23401ba622006a043c0af010e13b42428a2c815f05b4254834b00ea021c057823d09da119c39486cb05d202ac46988cb119a4f4c4f6892911de26341859739061a42bc38395e71c964c7442b859d161e2462254c08709da3602175c01b2dfd05b60b682ea8697021c24284a885d70d2c17584e524ed0d2e17584e5010e02bc05e834b23e6459c256895500c64252256c087015e00fc05e84ed0a02121405588d311a223349e9875b131a58e484d8063069e56642ea971f094225242e8434b802a0bac27280af007e021c05e84ed0a0219b431784c505661884b7084ad06960cec9cd967d04de36bcc2f89d7046a05c406b933115d6544c41a80ab105230dc38a88cd1bae1c6c480434b898a02bc31796e10a6a0acc04384ed090a43bc0178821014e23344c6909500c60d2c38f880f24d649e4c148743058220b406385c28cdb0bac2728087090a1a2c254866c904306d41a7466d85d61394c29808709da4bf2323cb5f16390bae280848505d659cc33644a9837a0d3a175c0af05d618a425482b3010e208433684a10c8e524c0e381c311ea477a323c0af0fc6021c32391da91eb122c86b4821815e021c242866d069e484c25087e309420acc01f8501037a17547be91db00c6112cb9e80a311a20574a1d47e385661cf48b2862905a203047d294b48cdb12141a7808709da5f84acc44a9890a12a41a74647838e524a321c1c329250bae242834f05d612a490745d1ae02112c0ee9439061112a6a02808685d71cdc25480872fc259220b6c0b7017a0232043cac9017a3e04043850100ea02f406d412d8e7e1c42043c12d090a021c39b8af1095213b4acc899313da02f43229016825b1214043812d02da2bc425484ed2b32263405e84670ba105b6175812d09da12145788087095256644c589751b8e02f42339599131a264c9e9939f289e175480a816d0e6e4de429a8fdf0af65bec7d642eb825a2bc42428087095213b4acc898d017a119c77c82eb0ba340543f1901085d7121404384ed09522bc4acc898b12ea371c05e82eb0a6a56644c6944f0baa15ec39b899327a64b4c9cf90151b663e5c7d69379037207f4686913d1c7e136c2ba857710025b1417085fd061a0b243b1844927910bae27684a915e256644c589751b8e264c9e9898d017a119c0b6c7370b361bdc9cf85d5202a36cc0f5955b0d8e5b1499285750af2181c17585fd0546161445c88fb1f5a40645018a25105a1f144108e711a8e22446a4412d89ca02f47f6848515e2021c3348501099204b425484ed2b322654487898d12d602bc05e944700c650440b685010bc219a426485d50e6e345439f8e150fb60b4419d8d172df2174429a993f08e2198c33686870c8d17460fa90111f5a40640d385d082db02f4a23812d0da21214043873709522bc42769599131a25ac5aa80af008e262c4ba8dc7132a243c4c993d3131e175405e846702da1b34321416d83d603e4969944f1b6624cc7d681a70af615e42ca8537054623ec47c88f5089605b2499c06303fa03b4ca28e3f00460ea41708229058904b6272848515e2021c25480bd025a050c7cb46d9906624ca303c8010c0e1b6247cc763117223e450a8bd51009190e11986430bfe26020b6c22302da089a5eac4531b46088c0b6c13f02d91866168861896ab) (ReplayFast.packedGroup 6 0x7160e381c51f412f8668c88591a2d2ab6a6d86f4946f5a3cb7b8fce944b1ec429a9309115606740ee8a25143b26445098a1d044528962229670943b243c9e74a139f82535c8b949fb81da011cade8138934b60dca71849892a303b419b953929b6538c13386f4928f05ec0ed8114896312c425a91dc83cf13a40f348f982c6432a256c4ad2fa522ae50c977b28491fae39f8f0328691a5634a8bc88fc76114719865f0e16156a3d8c5c727b11d7633683750ad6089239dc4432b7d1a565f3884b17d1183e4318bca889f1ffc509844f03ba652c1f045ef8c9e1a52289c9cf03390b162bc903483cf079c06d405180a21f220f3cbd50196079c8e385130bde079c162973311a62454af292510066183a2f7c1e72009144e0f387e2858b1cec0f3cbd50196079c16295e5239e144c2f745f189de2722289c4af0e6e3f4c0f79154858b017c0f391c083df22acb0a41e797aa032c5ea81e703de17c43ae87b1006238ccaf280632e66232c46788cd132e25b44c68a370fd6144c89f80312e66233c4b68a3711a24b943ad88d312520184368801500c601d42ea8e4f0af21be4b54998324ea14f429b90ed1d9a1cfc5eb882d007a0b1438847eba27e30f493447b18be21d740f795e509ca483cb9988cd131a234c9e98d790e6e0a7417096e72b622874906475d97c217c401881ef2e66233c4b68a372bca46622f8d04d03de57944d2901283df305c01c875d00be2f540f381ef2e66233c4b68a3711a24b943ad88d312520d3c030801500c617542f886f92256394c96c857b0a7a14dc39e964700c601d43688ea121b648ec01e8bd7105a443c162d531045a008c07582c48df3175439c8b0e8be3017c91a42c5837a0b84a8982c5035e0b1c1be87eb0d9a23e20f7cbd5069e1d744a88c1683cf2f5402f89470df207bc0fe943705c2079caf285f100721754ad488d3119e24a44b68a37045a0b1c16284db0752660cca290ec8be31754722901283cf0b847fd973311a64f4c494986705c207f491d822d03cd07be37c894717aa27ec60c95e5007230d4030973311a6232c46888cd25ca26349348997037a175423280630dee13bc2b98b171bb25edc477871f0fc214f429b846f094251c424c86410aaa2ab42d581ef0f62208c51285f111f530d6af29012983300e42578a3712da263c39b93c693f72f544a386f90eba254602f80630baa06f4b9988cd131a2344972875b2466362cbdb96e71bb208b471184a108de4a9401e89488ebb017c7fd46f9928e2f5402f86d10eba07f4272943705c227ecaf286f91fe23a4474a97330baa06f411688d311a24f4c48a892925ca619c4a882c5328e434a37cc737053a1be418584d5195927ee27286d11fd639fc73d85d5037a5cf41168d7911a623449e9891512524b94c338951058a651c865475d928e2f543688063182e579427289fb1fe230647488e9500625ccc27785cf0ae606f446988cb11a24634bf18dc5122a24a44cb92e509421c6ca38875d2a6250dc61c82e112a2434a4fdc1810da21cdc14e89fb00625ccc46988d103764f4c49492e5062256c42ea81bd2fc6134c26a96b30b2608b43c78c35059527ee14e87371fde175427785732dd2264c4c593d3132e27ec39f95b11fed305e02f84e523f5251e5ea834f2bca13944a381fd286e0b8460b9199134b12bc4d24c17a2ea35e47dc4947869e57946868c17128e4662686d1751f7245cc39b97572e65183e14e860e998f16e438c4cada8325c7a61ec4ef0b9e5edcad684a12aa930e601e93bc986f16fc50c97b49833139490b4c1780723f047e184af305a28da5f0c4e522e12f5627480d6930f084451f45e788be179c4c34ac9ac863ea48fe4a2d844a0dea50ecbd7242927c69e9948692f31ce45a04947895e53221a9c4f306a524f698f88f59ec20ae41b2856a914b171c2b994592dd11cee02f92268c4f13bc2799082895b2634a278a1c89530f646974489a3d603cc01143b385a260f216bc031005e42fa123c82b1131017e274805f095909064328b2280bf017c4c040e59d7a6562070d4a10151017e25480e100be039404388f509ca524c3c381c70c4e46d48f682b30915039602f973311964ab4043948b210d017e2728087240612a4070805f00c61cf404380332cd2234c46889290eb6471c8c586290566122c8f680e50e2a03240ee97011426162c416925681cb122c8f6803d00c60b840d780c7226203b4011822932960b1202fc03d00c613940439203047a1cf4043918b00be1c4c064953103ba008c06e80ed2dea44c202fc1bd010e5ccc75d806111a24b944698929045a08f405280f90e7a19a436886f705c20bd416283a900be44c407699450046493c8ab97cd0fea1bd4ca182d680bf5ccc469892928ba1b3c36684db045a0b140de891527a6233c4658031010e06bc123861700be0904184830b06fe114c7f3873b13e224f202fc22d0062119c149829900be229407380e50765017e4b6800900be0ecc29b894709125b02123d73311a24b9446989150062049495282470a7a14dc14c965b2e55150e366990c8a7714ec2a188fa81c3038456489790c86021c27290cc92f32b243c380e08fc7139490140e181c2139404392028c4f18a431391b481c303845648a2d2be6528a070c08709ca480c5648a2d2716233c473802f0386029425480872946)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc06d84e50b9a0e3c1ca809f068a51c43d5870918be47dc0e28ad915a62b7c568846f0d0a48822e6c1210fc61e7c1e9873f01b601a40f3803f09ca028c42e88d70b9a05ec2c8870d03e117362e6817b03e1235e39f85e890bb12848fb88d7038a2ad438484930bd219d42dd8dd687ab21746618c9907aa32aa3f1c1e701b60f4c39f8aa30242117c0bd80d715da2ea4157809f28e21c2c38487e30b2217941e0809723da47dc2e9992695db035c55180690d1a079c5d482af013e0aa44d5999328e12b96432886b1a0d25e669988651a5d0f4e1e986f501b601a40f3803f09ca04840bd81db01ae25e43cf82570d16028c25088d70bd2251a4bcc50908be079c01f806927c61a345768b07012e17a48f691f70ba625e2284c43f30850f4e09081db15ca079c37a80db007e01a49f1868d09ca04840bd80d71e523c0c22d9863267a0e7c0518aed0d16128457d8b070fd620b41e987b124a10f4e5a28b01161a0f4c2844ae581b6048457f4ab395662c84561830115e52ace559830506062ada559cab3060e2b92583ca192ef64c6a284d1ed23de13bc284898d119a02ac73c8fda95ff1bd403481e7007e05ec06b8aff0f3e095c4518afb01452bfe781884303ce1bd401f806927c61a3411e86d115da4c6c04b91ed15fe2bec3f5882d0f622d1458e8b01161a1f948c94aff80d236bcb418d9d25092bee2f08beb105a031c60b4aed9482286438a8711018e065c50380f1315529060cc819b03ee618c50341f183e2649a209c4131482356c4338cf89483218442f885919ed254643588531a15247e423885f19f5235e87c92212946409242ecb3116160f4c57f4097812e2bec58383cf15f912c68f684b115722c641838b2c8f3b313c626885d1839191e7bb8bf517c9173603485cc8bcf2af45a28b43168e19d448f8aec8b9b1c24977849e87df44ec5fb900e86ef66840f8c1f133462d720b2c0710bbd048606d8069024205940eb80d703f707ecc5341658242059439f879d1a8e27d421d88d71f46110c1bb984501ad0dde2f4845f1bae173432385e7188a2c32090c1e702ca2a8c06d80690d1a1cfc3ce89f5066e117c023837703ae04640908c392f5a0984126837b01461b9c2f480d713560fbc2df981b1bae124c4a889659aba3d2c6ad884b19ed254622f89511c1a30724a8cc4723510dde06d80690d1a05943ce81e7066e1394551837701ae1644a8980eb17d11a363de8dfc86ef079c55184e506ee3e8c39f83371546035c4a882a90d192546063833700d22a8c4a8802101d623141bd87e3051d25462f480c7066e01a455180472f5a09842ad8dd715ad0dde19b804701da5eb41bb837b1bfe61a23cec79d1a8e1e744b2895103ad25963ce80db02ca2ea40f380470e7e25447d1843b0886139422f86d101ae027c04d98452d06359c09a85e52fe2008413886e90b9a025c4b28bb115fa087452045cd8b9a47b25d4c1e7138f1bac135495183f6035a3cec1e7008e0ddc06d806909ca05945518d3903ae03b461c97ad146e1e7498494251cb91e760b28aa303ce036c02383771a72075c07697ad0dd609ac157868d813e26921bbce3306ed1a0e4e3949b1135059606d816500d210fc689418f831e47c493a8739089a33d20c7c5d324e9059606d806903ce2544b23818f063a0cdc08c8d791186011c0eb80d702ca06720c7c1e7008e036c03484e512a2067cb2381d701da30e4cb797ad146e14d45d4818f0d1a5fc43ce931909321f6413584a1073e035c06386f303fa34344528683175a2ed41e58c75179e0c0c6814bb5994a2edc1808c6a975b334c5e18c708d072eb41e983cf19422ebc3418ca2975b2eb41ec8cbd17721a0c65f4bad992e2eb41808c6497632ec46588ccc97632ec41ec83d319752ec664d83cf193d2ea60eb80ed09ca4c24455819c8d1b25440eb81e7008e063c06d996f2c8e03b4bd68069187228dc29a84e5033e035c06381f7328a26acc31941104d612843798d0d114a1a346598ba90d0e2fec5d983d3177d2ea665b8d7107a63342346c68d06062ea433f8bbd17e20f4c5d84ba997fe2f041e98bb48d1b31a433f868d175131a66348c6f07a6324a452d1ed23de1cdc4524d7984c21bd26b5d25d05f30be438a4d51914620aca4d495192a2352621f8d47b086035a4c8cd470d66264490b4d479322406a686cd0d2012592c9034d0d932249a24a8c0d703ce343418e80db066e591c4a8802101d60deca8998630cbe019a4a8c1e71a1a0cdc18e964709ca538c023802304c25eb45f4824d0dea254406394cb2a223e8c5f5975b0d1664dc656c58b15ad303e6078cad057d343668681e72c8e036c69cc4e51a520aa41579907220e0546034804702a134a6023987104de008411a813130b25392686c43f06c20dbc1b881e71a1a01a4689d8a701ad10fe221843f0e29343602382bf04de0084cb54cada5423e4a582c7a3265d259604b8b0515fa2c1c4b28afa82a303ac76e817102a2056a08ac8a3022a318e80790e929aa482a61ecc19240530d6a6b8471200e55147de4c19a9ae4012258cc19096212bc79e4ae195c2318c5664c1989623d125a6cde5262e35544288cf48d171a2c5a6868d2d412d365ab8683169917368f791f70b9a191a4abd64700421bb4c4d8956982f1c4424985c297d3011cbd6837b29c63b7424c981b09a1) (q (ReplayFast.packedGroup 6 0x1534c9681d30b7e5ac499541218bc2079c318817d092e1f643718121125a111401f806927c61bb427485fb0d1a13942308899031e20ac010823504aa5bc41bd85652c4214cc25085350a9a0544c0d819f03ba09743d88c350b1645ba12eca1d186a45bc902894b28f907168c590e32406551c927417d8dc6048449684e903ce18c424b8069007e139403a808f05a2017c1b2837d055e5cec199839f08b20e742f28dd7014612840be942b217a5a3c103819f0a6a38849848ac106860e441ab8b86832335540e28d5682fb12846eb85e50dda1b8c27485fb047a153446b817d074e355469d8a891e1e32ba0bec54d02fa1cd46aa8be3151232bc33d855d1aa6124c6a6417d9a7a34fa090c5e103ce18c40be808f092e1f6401f806927c61bb437184e90d1a0b44451812104ba0aa412f84110832064499b81d30e2a03aca8997968243079c318817d011e125c3ec86e30dda228c6eb8413007e01a49f184e90bf61a3427282d118960484246833b02e25be4208837b266e5dea246c5fb02f2053cb1084a1074d048624b806903ce00fc272808f05a2028c06b84a10a120e9c19d942b2dfe0484b4743a7891a318a0bec5e103ce125c04786ed05a20ccc20882af06c20d8c1b2803f00d24f8c37184e90d1a139411e817d113e0f4c3f880a3078e1284c1a942b11ae035c845854d0e1e0e9c33b8c5b0b1230ea33bc54d0cee0c1c52a8901172d19de33b8b63175e295c5e3813f04262db233bc677183d0e9e62587df060e2e620bec1e7092e023c16886ed0666104415786e309d217ec27283c9047a1b4499b8dd72582104c1d38173013a05f2480c21d325245c246bc5fb1f16483a3efcbc90cee33ca0becc6302fa49d4257921482fb05f409787df1a3120d6b2386f510262fba417c43f106e170a3f1c39b07650816c1a82048b9b27d4985826a8b53409435992208abf217c57244959eee212442d8c00891b1cdc8d49221028643e220dc41b048309045ab886916410906435824088372d0c5a0886716390fbe4fa939104d509a65a6826915ad0e461c883cd87de482a1c8c73713210d5e6a68d591aaa2a2465785a90abd09a624a8fb3035242b20d5c43b3085063e415882f2de2538c01180f30a6228b20beccdb1a32329cbf58e50824735646ab884b19e904869938410811f13a40474115909e5c3a047c11506ae045449691050246079c090863126b2036c034803f0c6617ecb2b817b03b6117c794845b01ae1bc41af82af073e09a405184a1011e05f498d89570bc2081c845818f10f21c44249859f0356493c808920d1426091e39b81ee831f076c0bd8ae111321c3c5a98f8b23b905f60f380d700d21a343f183cd15f6091a08ac1210dc6079c09181db02f604840be879f04c618cc2fd848d0bd21bb44a3811524ea1cdc56e417d82421b8c09180db03ce048431886330bf605ec0ed80d71cee142420d831f0c7e026c0be8391091a17a40c7448d8dda217220dc0d70a12079c09181db02f6036c090809f08364b042f486f10dda0f044a38b7123ed106e09086ed0246036c090808f013e035c28481e71cee076c0bd803f0c62595c378826915f6630c56b967112ae1ec48f6431f80d21a3401f80a30932093c0ac98628247048c0f3831f06ae0cdc496845a863f048c1ab812301b601a434681e7024218c431985fb125a441418f819f08be116c0eb80d706c650441cf8c3901da2bec41484a104a61bb444c8535105a17345128c3c863f00fc20d412382421b8c09141d58232008a091c12103ce036c0348123007e09549de8b070dda0cdc18e868d04ce03bc07596f131361fcc98388351459048e09086e303ce036c18f96f903aa067c034868d007e0484318863303ae035c61c8e770a12093c51b86ed0a6a048c71093090146123445584a12ce2173218fc1d501b601a40f3803f0242094c48041d582421b8c09080db03ce18cc37896f903aa235c18f8015134b0f448f648d783ce0544034868d1a920dea42ec8a3198a226a283c11907830064c2441f19d720e6c60741c5908a35620b2c0731349048609081e702ca141c06d809b038a1ba4135839712dd07160b281c50242141c06d8069013a4ba42f494710e121c2c03981e701361a340ed817b01ae164442e83c108be2a9c0f891f7229662748d4485d954660cc1cb89c68a0f059406d809b03ce141c01f987100d2027424c814f00e6591c06b850906f60e5c1c74507838a04840b280db013a17a404d92e92c76251c93a41c582ca04840f3873f0a0e0714406951b01b6026c1c741c58e7e591c0f380db007e01a4a29809d28e201cc24c814f038a0f4a3f1c73f03ce595c06d803f0fc5141e8828f0301ad0f4e44f88a3105e50820e2c14f0e7e3824c7b850717d5059609081db038a1b9c1e9812110ba036c06b8069013e1264a3881e7055e0aa473b8509254260dc0bd856702a605946eb928515ad22965908b1107962c0a42ec3d3038a079cb2b880d100e036c034809f28e2126406b82af2c8e39dc28487810aca4a823f1d45300d517368f688a513210f4e0e286e70242079c06d84e500d200fc05184a1038a0f4c0e087e30f3e17323f1c1e7071e07122e6c68b035744fc87691f10356483a1e9c6f31cca2ab21c7c6f304d501aeb23880d100e22ac03541c58242076c1e9873f08be04843f1879f07a6) (ReplayFast.packedGroup 6 0x1324090455da51a05ec34583c19ffe47f4a5190dc84a3281c3d683c08243079c0e281ab0112048439f8f0300c6017c03882d305a213941e69647007e0944125825730c655cc032928d02f64c6c04b4251824206ac39f885d038a018c0f3803f01460224168855d04a20a043cf455d838a018c0f3803f01465d140d5873f04ea591c0448f0300be01c416982d109ca0f34503826f224608d451b812d0aca4a3450c83d487835fcca8e42758de20222090c1e7024202220e2c1e701120b4c06d4151ac7648d2044c1ab0e7e01c40f3805f0dea13942fd84e9093e591c05e882b2de2125c2448089038a21f422d836307264bfc1e081510e261684063855d1cba61620e2c1e703561cfc37a964700e202f424f882b2de2125c24485a882a35be40e2408983ce06ac39f86f52c8e01c405e849f10565bc424b848909d217ec272805f0b9a21f422c8275099200fcb1e815101124a3a0a8d22b1ffe48f40a891fc891300fc157824f0912618a2e6c0710b53139426481e7092e00fc0d5873f0dea13a406b8063014621740f386310c7d15760bd81db16a61572246c9f509924c2c9748dae83df1cd439c922a835713a40f381ab05a2117c27281ab1bae017c03881e705a2124c1f385e50e6a07bc22686eb19e907be8ec91ed1fba14c40f7915e86830d04503848c8683281c6b341ab892e035c03181ab03ce0d0422f87e30142118421a80c88683017c03881ab09ca035c24b84b11bae17940f380630dea0d0438680c9088620f43b383ef0f390d062588dd70bca314460e884b189d06ae37885cd266e079c31886330c4617ec24b803f00e2017c0d580d700c617946eb84b10dc60d04209846125860abcc3244b1a462492425887370b5116462648590838b4bfc0e24591807e58f40518393145509d60388590838b1b8c33641ab93ea1f545c481c504ea14c40d545cd80e2127a2d4d231200648040f791888b23017c2b2cac91f5247e2298ce0723b1081629882048abb3ffc8fe94d521b912c69189201095e492224fc6e30731124e9189003240249242f89242891b06540e044198ba648aa1f3cfff247a47f4a3b91e8879b47a48f68fdd23de17c48ec43a7a3d247b47ee96a71e7d0e460f384e901aa13943db807106ae1c4492e87150cc64eec06382f7003e281c0ce81d903820f54258435789ca156218fc12f04ba3d2cb8742758666104212ecd1b1a32211468b41ab882259c40d5420582b215c20e2c9f5171259c20d5d1ed1fba47bc8ec8151806660ba038c1e700e205444e08655221e1fb439e936f2c8e18a4b2b81ab166620b45b486b7296a1e64b3e8ccb0f0106ae39e865526de443cb238629296e595cadf8877179a21e4a068d5105622da42b292f482a32704038873d03ce18a432a910f26de591c27495e52cae0544599882d10662da435b94b52cfa127c2b087cf028e03520a8c0710e7a079c31496b70caa443c9b7964709d25794b2b81511056035432a806f028e127c98392850d6e1f443e5837b0aca1e020a8c65526de20f43bb87670eba19549b7806f028e127c60a930706ca4a1451e412185a6035a047c09f28e101c60f3808f092e048430c81510bd201c43f18461086e10d42df407183ce01c4157803f05a2397c0c180690d1a06ac04f837b0ace1262038c1e7007e0b4472f81830766399427480690d1a035cc22951106f601c42b38a2e82a3079c047812102a213a43f186191bae179424b80750142071412e84350b2107163f1861905a208f4135848b1cca27d49b483e707fa13a437a819b27320ee42f34151811e048424b81c502a206ae04f947103561b9c2848bd48357079c16886f50e16079c01f82d11cbe01a434684e901ae16444a081ab08225dbc20a415183ce023c16881c50242399424582050c32375c2f2849700d21a3401f84e504ea126424f84a10a9a054213ac1e7007e122c1b0837100d254a4034849309d2545406b41c5811e048424b81c504bb079c01f82d11cbe01a43469863055e595c04f9471093205942b288350e1613a42c841c583ce023c16884970242060c034868d007e397c1d9837b038a053c51741c583ce125c2728121011e122c01f82d11cbe15340c180690d1a0ecc1bd8e65040a18646eb85e50146128412e849f02a307140a8880b0a665b320a8c4e90dea054438d919f21e6549c80c425d8242079c047848b05a209ac10286191bae179424b803f1cbe01a4346965702ae159441a96cd101613a42c8870d18be1fcc93a83f1077e0ee433a420583ce023c16881210c3217320a8c6f50e122592090c1e70c62125c034868d007e1b8c37693e3024205445f585e9105a497410287d910ba24b40b7831f182e54449bd42058242125c0a881e7011e1b8c376803f00d24f8c2f4882d05a20d941b0833308b221741d2831f182e2bec1024151892e04840a881e7007e01a49f1868d0dc613a40f380d7112620ccb788561044a54442de415183ce023c24b8121007e01a49f186ed0dc613a431885fb0d1a1394168965706c60d84157973b06660f040a88459073a028c25080d702fa224c41983c712ae105c29a819f04ba09d490a94d7203109d62e98c1904e9097637184e9189609742d487370799097627485fb0e6a1ce460c9206831f1cd439c925082fb07f44fc4151882210640a88a3703964c9a0a8c4190822))) (q (ReplayFast.packedGroup 6 0x1cf4b2381e7092e0acc06086290bc200fc090880d100e18644558f03028e13a4096871511421f44350963d24ce2ddcc9881710292546c0ed819332425a542cf87b124510306090806717aa01c402f81e709d2125c6eb81d90bca0e9c0608e0d0de63072060c2b30e7a13a431482d11016122c0bd80c108160fcc13441ab90ce345a090c1e700ce18845ea807100be022439e964709ca051c27486292d6e26242208f03092e018c159885d0bc21f443e5889f31860dec415878101e609840d58daf09421a8438980c71cba0d046948097024106aec988171035511060f380670e7a26242208a1900e2017c6eb85e52476104ca5a8bb123c91106033873d03ce2624038805f2476375c2ef81d91c1a33e467a884719f506b602081ac88331c9432243e789ce255218fc669251d0816395831e8033006410243d590be25421e7c861123d0f363dc8b048783166c2c543998f7a1e9a1c8c79717550d6601b87888267011c09940e9863603a21abc7b5134103fe3ca80fe863f12bca7a42af80ce3aa2081c66b02050aa63df999e84eb2e3c8ac41f1b1b64fda0d5c79f0a9a281c299417b8c521cf4168812f131105460799508825f52d496382b104d5019e2728bd5025e017c038808900ce054443c88110e7e079c78183990e2238ac0bd803f1e92116a0bdc071025e017c044806702a221e439f925d0e22198c0f3839909d2591c781835906ae13340f882a9003e0f020a8c4e503ce2f5402f80710112125c097873f2c8e019c40881ab02a2201c4558f0309d20c7c2648565246a30ac12b82750242076c0bd82ae863f054402f80710112019c097880d253d0abe59488a50cfe2cba0a8c1ab055e2f540a884e503ce04bc39f805f00e20224033881109d2201c4069235007e58ec59e84a11c5609b4407855c82a3139402f8071025e1cfc0d582af099a0542157c1ab00be01c40448067025e204439f81e70f6e21cc157803f063e3c0c92e87111c56198c137801f0f3d0c7e0f381ab055e00fc02f80710112019c09788730e7e2034bad87d904de0d8c1b08e2b13450abe02f80710112019c09788730f6e079c39f81ab09d2204406a8f0324ba1c44331801f0f3e0e3a097c1e700be01c40448067025e1bb437381c5925a0712154c1f12c7504be27484e5025e06ac02f80710112019c0f380db007e035c031831f09620f3c1c886e705520abc03196a5063e00fcb2398632a22156c04f81a51c561c3c0ac85c287231b9c59e8e2b0de609b218fc9f526660e3a161c86519c504be27484e5025d07be91384ad246504be02f80710112019c16193330356079c09782d10dd2124c0f785e5063d07be24983e7079a4ccc06a81ef089a33f46808685013e3382097c5e501ae04bc161805f00e2022403384931bae0e9c02f80710112019c999809f0aca0e4218fcdd7074e2d32097c05f00e20224033849305864ccc2ef831e822b04bc08a83919a2e336c428812e8587017c038808900ce1b9c161431f86ae13346148c2f10d2306a161c1ab00be01c4044806703ce13a427282c3063e0e441d3925d0e22198c3b48775102d0e9eadf8443088250da1c8c4e905a2202c245826b0962179420583f30772106a18fc1e709d2017c038808900ce27d49b98a072cfa0d84adf8711224600fc06d42c389d2139416181ab00e2079c02f80d5063e0b4424983cd0aca0e440f7844d19fa34043438bca872348ac91e91fd1ffe189cc82431f807e39947bf8183224619b2161c05f00e20224bc380668357017c03880890dda019a044c0151d39019e03881e700be022403381ab0e7e2f5c4169647125a0b841cc925d0e2213a430c86f51c56198c27287751ad650948b5933d003e09bc0ed803f099e15941ea83a68357125c033808903ce06ac5ea80632d4a071622f87e308c106ae27281e7092e019c0448071093e1bc43dc883710665bc42448461073a1642033c08900e2079c033873f105a226c1cc925d0e225d6c30c866309ca1da43ba84c90c7e4a7c4558daf0721019e0f38497038a0aa4157808917aa17a403196a50356019c274807100be1394a0982c30e1a156a161c5e9099212c42b2848d063d07160448bd5092e17a403196a503ce06ac033803f00e2017c27286eb28261324246818304d6028c0e283970ab509d615791eb2ae50706503811d058506ae0f3806709d2125c01f808900e2017cb2386f509ca0b4413a80632d4a06ac125825730c655cc03281db02f6027c58380970a6207020d5c07100ce125c27284c903550f3e7ff9183083207bc58741ab83ce1bd416884e500e2017c0d5427580be01c40f3806709d2139437a8089092e591c1688275106e2864264803f0356092cc31815500ca0564c0d8565038106ae2b2848d2c7606aa13ac07124ba1c446b5866306e220bc3bd943e80cf01c40f3863309921b8c0448bd5092e018cb5281e70c6600fc038805f2c8e0e64274883309621bc4b788489014609d41ba8363046a5be417a8067167605e213ad2c10bd24a3c20c841283b30d3c8be41c183b204840e08b0b16620f3c58c41c5a6021c343378c5f249106ae92491e903de1ffc69741219fba4764a5190c6811301c40f3805f03561cfc04482d305a2071401f827509ca0484496916b104216849158fff247a47f425098c08b43079c168933d220a36ba090c4e500e2) (q (ReplayFast.packedGroup 6 0x5ba47e6898d000e556a1e9c0e501620f4c1a787330a6313bcbf143d381ae036c25e80e50162470c2aa972d0c821ccc27785c70ae65f8cb748fcd131a264c4c58007119a587c9e9899707a65cdc36285ab3022132421782e1272a208a291c0871ff50a3625e806900820a32267c60b2f8e4b72264d68325b6422a258c031053a565a255c52d2c41125eb9e847d11a214d43ad96e11292097c1298b9881cb03949294493a60e3c8409c43ef85ce05a21e0c1c707810a3624c93fb260e0a341f7852d05ae5b821f7d26511e90f06b798ef685af1dacb174105981a0c0461040e589ce036c80280e505ae041407280b1092617841e084bd00d2312c06b91c307de4c7c296930700e63d84942893c8927041425e80690082039405884830bf64fec24c84930bc26474114848b0782312c12991c68927463c198c7c12e79041606d80b10926041216bc72d24a104162f080e508da02c408283c1092e401416b823d01f2312c69d82dd07920cecb7b8caf0ade1e5c1988d4d127e148c4ce8544892f02c41e085e1092e40243968fca892f02c41e085e105b6312c16bc72d231e48ac24b973c820b17841e0900505ae15cc02084ab24a21cb408296e11a9e027c5f186870ce235546a9975b04c738ac13741058bf61b1c6258a390db655a413189e509ea32bc43690d9020a02a216bd22705ae125c05444ab88fa076485a938b092f1b1c57c447d8ae606f42e596a88883103c4d240e589ce03921e9c4fb132e26642d693c52e15039607280da855b009cb5a40e589ce039424b80b081cb110407287213169039680280b10956131402080e50882026c7898063055a11f435e83d313ae544ca1b8713087e4cb21e9c4c500823c4c156847d0d7a0b5c0bc8363073a1784058925723160f4c2c58573037a2d22156c375029a455ca9886b881cb110405884ab08fa3c4c24984c50082018c05182b5055a120c30f862b041a591c8ab936f0e22008c1bd80f301ca20ac92b44ad801e4a92255c49f210d12a636397be893f13f474944418162110424bc4c50c5e5b84249c535231640142c585732d5512361ba823a888302c41e085e11f950f061e0918a884b485c30591b8816349ac212924f016211049068493212110962738424816302c49344425a4d6123492780b1084a49a461f920c884b406c7f78425092712bc215448d81b6493c058848c87df12f402091c307de5cb2246c77900821ccc0439269202242449198063238612f4a389307323a08a424591cd0bc21ec4625928504a63d84b7097452c823452245c29d2b711226a3094570aa110967f780b31f0502c6935848b01b2465c92784250916123424480b084ef0bc4a0540b1abca17843d8926d01624734b69899327a61ccc62582cf095502c63998a392c6a312c0588b412fda185483b8e8d0b0e09da246c34f010e48fc2939082891702cc906848989ce1096935842501ae1106059920c884b036c06b924f008210942629431255d1096399834f010e3ff41de81bd2e7a5f8c46988cd09a613549e1898d2c6e5aa2144c7210d820bc427f8d8705124b445088a172aa65ce438282792db20164217835c8817184429b86c51c010fce148932087df5c34c8e43cf8c160a743968031122d0ece1e78c4319f10e9e02f9272871f0ba44e29450868355b49a89686862702b4cc288ca84d36614cb142619c663aca0f7c9c513d105ee17486cb02f65cd20f3c05f212d07164e2898c82f75c24383412f8f3204bc1f7417198b2214461041499bca2d340a4886910ae35ca0a4cb4d1bca34144278d00825b1e641f741219a2a336c42a8d1a8183338469688511a6102266eb85df169901c66968d31108a34ba035cce1095232a2033cce110c634ba02fc0670e7a2f540608121105a04b4449888f025a079c033862117aa1cf4038805f0112030409086f302e218a430c88c303b213a441682c101b6031c44982b31cba221c8b2806b013a3e8c5678987153d04b602f807100ce079c314873d01122f54060812103b213a430c882d025a0b040b8964709ca051c3f58149220a3ca444a8d6122d6459425080c70b864e1c414922723f6050c86d4149905a051c49c889b06f61a8c350817501b600fcb1e412181822f54038805f09d204840ec845f1c1a17a40a4817b032707f461b417b83ae3e8c3798ace8293019c39e81e70c522f54038805f0112591c2f4812103b2383422f84e9018205c40a380db112648ec1598149281a251c8b2855b013a45a20a4c2b3112605c4b2381470c4252d40a4809d074a1ae494b855a8293224c50c82b31b5e1a8438980c7186e39747d1820b15490486033873d17aa03040b8807100be0224b2381e7028e188431482d1106a0524090417185ee0c4a0a4c2010ac618ea090c62906f62da41d940c180ce1cf40f38629018224b409086190292116c1cd8393071d052603381e700e2017c0448bd509d218a409086190e7a030449684452c8e051cb5b845b03b23ca48b5933d073e59f42f087eb1432503406480db040e29040cf8fb70292242421287b1078248a20a4c8cd01563fea090c0670e7a03040f386290389030609086f300ce2f54038805f01121cf4b2381e702421fd431480c10c32188424b806305660524687940d019254b48b284a1101a201c3c08e650a6614d40f7414980ce2f54038805f0112) (ReplayFast.packedGroup 6 0x57457b81310cb600849888dde852f073c25a82a5028e035415d84cf131a264c4c7802b273e4f4c9d4808502c2059c0ae85d50a4a393472480d50e661b1c992830b2b620c4417282e3237a296c10b88e3157a28cc513887f052e5dfc56344cf98920352015c98f2752263448882a50056133a266d685278d006e16793f1039e0cec11b801b04d510a627381470a4a483a022c0450a02035436881470a4a1d4c043873309ce47f42ac84cd23fe0a945a58503131a264c4c5898f27a64ea40ec810d010a47640ae8163219650ac214911e808b35a428080d50da2051c29287530e66139c2688ec92d065cb43208503008a5d3440b98eb05c2422c2da93ff1a29140e15d861e885313c406a86c10af2561ccb2800725bd051e0a394468673203460541699bae312a0a3cd690a4a021c27391fb028e05a4292850101aa1b4427386ed0dee1ccc214898d273e381490a416982d208f4292814709ce5b8c334808701aa1ccc3d89633131a264c9cf92d313da1e3440b416989ce05a20a3c147288d05a606a8733102e140c41741479ad219b40378e33002a139c39f8655141261147a18b3302d2051c5b4837b0672149406a873322e2476c2ea8e6d0d5306fc4fb43398c42158416793df06721aa440741698e7e20d414d80d50cda01bc7a186550e6605a41708cc7211520d6273882e8e7f139c3368835102e13c411e86690a4a021c06a87330e7e26344c9939f25a627b43c6483580de149406a8733102e20bc14d873f106a264c4f8994e906b149414d80d509e21b04399873f13264f4c18582e1211607748b89287224120be29291b68f1b4af4992878d16a242bc118882e8fbf372c88f466d8fbe149433647df89ce1f7c291482f939a5b5a214c50108521bb4b7e84a11bae143a214d6e924350356043842901aa3d5a214c0d50ac613a427280d50a4a021c2808feb00be47fc39484f12cde10a2411c72909e631044418f1d0c82013ca37967a81ab38a406a8f66901b542c60e41ef83de2032374c2e70dd1035606a85df89ce511a044c0b11086177c04495bf08252086616807d14d5202e40590f0901f1e0441993f281ab149490884e90a020354292880f242120362788729101a3602407c50100be14944079212902f1494909480f901e13c429288171b023fb240bc4f109425cb47f68641004e609a407c50100be149482a4649a33663348a045259c5219221efd2d31445000617882050e52021c27884652cf60f7ca9798eb1326000402d89ed3046580450886110c025b5c29298c4901b12846c24381870259ea405c1632339201ec25821e8fff112cc5047f18a02017c27490168fd7017c8ce47e380be48e23efc0a5288d1f56c1593f48f9f6614a0747bd905a1d0c388475988ca1d64c0a47ad875e3c8a3d3d8171ef1050e043834f0286437a3cfc16321811e7631191708f13466c75a90ee893b1ef424e4497892e49aa3b9c07d17c51d763b4934c8e5f140438d872f01611ce6280871b0e7202c23acd4c113151d5e043805f246d1cfe278971f22e11cf602f92128e0f072c3fc42eb8676073c54e82ea8e0b0b3c01d81cf0676377c1358021013604c237ac54d039256f2378c7211cfa0bc44f2893521111bb64218743016114160e380ab11a623449e192e50a091bae40188d311a24f0c9729979214114160e38fe132c21412144c289271506c62bc81b12c4e57fa374c2e921391b9e011877b04751b8e14480a88d434c347f0468788de562a112c225260e5eb2342c75900be1d5a144c8d30512232a33bc29d2b2919d677880aa8cdf5ae49b1466d810e47ea322c7370e66491231dc4af212518cec6a995e8a8b00e42a24631807e16b2317c60929ad18ae90985cd85e213fc36589c513fe23642e64627aaee02aa256c4ad2de912763dd849c8c47058c867461f9eb22f62144d3d313da4ab41444619b31e41d22f8d1712c3244822f3ce331d01173ec2c98d28b8f158caf292768b5b0acc6b745458c2a6214ab242bd8d8234aa146d3132a7261a410440e5912e276c005987c81630394146921101660a3407280b1057a16b458f85452fa516b6059828d212a02c415e85c7051a158c2d695e50986466c2e78e4b24ed16b62f085c709de62b48cd81ed24e21cdc25785ad0c9a551c6ed809d2282412c87745cfaf76262a2e6c00125a116b639b84af1a290af6929828d851a0af22d4d98f20e5168606595e520f90af607292030166421c058846509fa15cc36382e72806002c15e459f9d5a26b4a4a45918c124d8a2aec8d9017d0f4e70793e51fc10a3605887332dd226342e384ef0ae61572028c4fd00a1039614683d301ca158e0439236851b139c146454593164ab48cd8f672fa2425224bc5cf23350a3606d828d2bca50c407283d30162125c7ec90270b8e358a24bd5e5286261bcaf284ef0b8e5ba4852898d138a475a146c3d3202a039406d84bd00d2010405885c70a8a33fc24c81bd27f61784983991d092e0a322a2c5c7097a13bcb74899313164f4c4cb80d7099215141464051804e01422a8c7650ee50f4e27380e507a61544291455daab6178451c455181ae036c2a884bd00824abc146455181b6039405880d70b8e12f439984ef2dd2264c4c593d3132e13242a2c2e1097a5cb48e1804106160a447b085e1263e312c9e08253323914ce27785c70ae6)))) (q (q (ReplayFast.packedGroup 6 0x264c4f68277233900061a780d5000246720a3c02b071a051c0658007010e1ccc0158feb2bca130c7fa972d09e25b4c3209854828f00ac1c680070e66023428180690986126c320998f0b4213c40a3410d8a02127405981f30baa0434cc7863a821b1404059810d0e6613320f9c3d303e61ccc255842b01a9140e04380070b51127624e802b019604c224ec38d093913362ea84abb09a143a24ec0070c310f4e2579198871b001c9ff4205800e41d2000c2f1040a00ac1c686410f6651c425084c31c7a00021c6c27713d227bc96988e11c4a2d42172c00722e10a7e043800723f509f668e813083b3404cc0b8fd282633fb4003c501000e017c0ec827d071a1ce42988501000e017c0ec813124d50766098850100560054003805f04fa076425e80692bca01cc24c849d27f6159c32d83d3071a175414f96a506f6618c17294111ec205742ac91f30f12077484586f90e1e0a8c93c43d3800e076401593fb0cb601a425e84990ace127403995e504fa04c4280801500be0a7cb52837b05ca0e341e9873723a20a7437c81bb24f247cc41682a287a709f41c681bd0baa00ac0ec80072bca140400a8069097a12642b3849d00e60a7cb52837b05ca4fec32d813100be01048e7973311a6234437c93d30eb64a0c41682a323e6112ca0f87ff03ba25243fe908a854715844048459113a226c2da82a2871b1404003805f0262466a13ec00702621404015805f053e032c80a41d98a0604c6280800700be04c413e872f03b214cc8cb427d82620a7c015852500d212f424e8007093201ccaf280152d4a159c1bd83d30e6607648cc838d22aa504485b81c3253209f491743d38056149400395e5002a01a425e84990ace1274039829f2d4a0dec172856102624fec32d80410b8a17542e987330a0a467c8b0880908b23fe21c6c7332b1a1354852432d9ff21a12172c4bd0082578426641318056149414f80cb00d212f424c93fb00824ff409882e5131a262c96989972022647427782290d8e519c26442e585ca00ac14f80cb02621cccb73901085cb00ac14f818581963efa098c02b0a4a0a7c06593fd02621ccc00393fb0cb601a425e849d093201ccaf280152d4a159c7df901330c60dec7b0941102ba0e947cb81b9030a26344ca939f121e4af411085fb03ba58ec151d5f1211506160158525053e032c003813100d212f424c85670a02005424e80732d4a0deca088fbf1f2e06e4c318f61074a0e740ae95e520264ff439993fb0cb64f1cb8f84d3030a278495e85fb0fba0b94b1d8aa70b6a57c444641858eb64b941108da30b2a077480c87f5211620b4385889a826300ac292829f0196001caf29013026226349cf838d00560a7c0658fd2826304c4280802b0a4a0a7c065818518aa1ccc00393fb0cb61904af2805f2dce5c7c7ea84d309aa0a7430583d30fce600c4ef89e113ca02c4489899b0eb64b9449a95f104861a4c151908b2f121e2c0ee8a0526720cb40dc97f50b2504c60158525053e032c0c28c55000e57947e18fb51f82182c09841858056001c29295e5053e032c9fe90131fa6182cb62852500560a7c06585011f7e001caf290131fa60a7430598032032005403484bd0932159c24e80732d4a0dec02f93fd09561ccc9fd865b0c82135435487e71fbe277c4f2880908b2266c49a869306161efc17081851ff112ae25e82d709565b82292c52503b20d3a292c02b0a46032c04385252101161e0fe89b7329915660de844b28825cda292c0b7053d140e2808757000d0ef6b1e915702990b9617283bc899b0e947b044b59ba62422003c087000e12d20ecc73303b1001e0438007099a1ca4268c4f11435133614f8007252600aa25ad239000f1394003919b000e139493b84cd0969133e6ef980b2dfd133627887292fc512d6272802b09ce4ff49fd8641000e409c27887290853615472543bd80d212f49d941d9ae7a23344c685d50a1a134c26a81d885cb12f403484990ac2127402096e113ba09ac0948462853f140427380d6852f210c0584147b0aa5b4a003c00708da4f44003814709e213542698733233a076601580412e7a06f4b184147800e13c42739016800f139c28080d70056139c9fd86410e66001c0a381ef2fc646720a3c6c70e66051c85789e9273e48b42c186dc828f17547e340078d8e00ac27393fb0c821cccb19898d132623349cf89ed0dba42bc80b8fcd0156001c2c389448057177c292802b1e99039617380e5257904c627796c481ab175482940458d8e50f2015d4470a4a051c043804509ce47f415285010ab2035439981d9077a3124266898d131e00ac0ae8163289e4e7c9d491b321964de48ec8e1328561f7a022c501008a0362086c42b21250116022842909ce04c414b852501aa12d415286f7010e1ccc267898d1326263c9cf93d311624ea408695b105460c2c0428e6b1cce0b9417181610d8e4af44a1856d0c0e17f414f41318262139c14bc52522e104c609884e7085212d429282a5008a1bdc04380d50e660a5c4c68993131e4e7c9e988b1275202140b0816302ce37ac6f385d50d8e4af4a0d95b10616181c2fe844905c6250c2b6829f940627543e285ee852f133c214413189ce149421480d502620a5c14f914e8263073c02184e7085212d429282a5008a051c06a87330da21404167833b2dca263c9d480851c26) (q (ReplayFast.packedGroup 6 0x13a41d344f385e64b3c9e644f18ad60dd43309480887b31f45d2830718e502ee21e80ba857b1c8415e44ef89be45c226ecf2d09b745fc253917086a33be47f684a71ff500ae01585bc800300041a8444180021102268c0011c59133600086648993000448344c38002384225cc0011d8912de00091ec8963000480544af800244c2255c0011f7912760008faa892f000475e4471800238c2223c0010bb510e60009260885700048e544298002496a1e9c00123210e9e0009252871b000425c4381800212da1a9c001200d0d3e000925e85d7000492742e5800245ba166c00124050a7e0008f9484fb000485a42778002438a130c00124a9091e0009134844f000492b420580023ada0f7c0011d7507ae00090a883cf000489b41d9800249420e7c00124b10716000918e837700048df418d8002489a0c2c001238d051e0008f5c828700048e441318002454a06bc0011fa103560009008811b00046d840878002421a015c8b30b7500560009004800f462c000c5010056035c0c280d5011a000402f81470baa021c1308007006604c4261972d2d0619642aa81bb037a585446588cd132e263400a85e124da13bc2b98b172dd2132438f85ab0fea1c6c93d881f1132227c3518433028500560c28007028e023401580d700c604c426181bb13ae5cb432c86532d060354280800100be021c13085d5002a159c2b095112af6422cc15843908661be4ca2927b22861d24341818d1ca506ee04681310056130c06b972d0cb20614003814701aa17542808063014a000402f81bd2bfa234c468892925ca43c429f8d8b33064b6494c859924da136c8a198ef0e361fd4ca782e130825ed44c4992a831b1f2c3fa8d64800f001c280800100be035490941478a0203540a3418581aa073a098c0d5037504363148a4281ab043409881ef01a904c639484d1021b00ac06a80cb005603549fe84f1011a1ca4286899313da148c2618d8481ab09f40e285d509e202340158729010e392c840899300d2130c4f698a4811b023413b808d01aa043409884af048d04c6280814681ab023409885010002017c06a901682631404046827d03ce0002086c10d011b04c40438501000e023414f84f11b0204c2046c08d026304c4232802b09e2001c0c281d9040a032c752967b131a06340f582270e0e1b2c4a285791f59089e01580cb1fbd07ae3948380831b13c43948131030a081401580cb1d4a4ff4b3d898d289e264c4f693d312d64b4c23284ed202658fcb0084711b3e366c00285ff0c1a1b2c174818d313e1d640f5857b059a15d44a995dc840b0004274822683b300ac0ec8131000213a410241d981960764098420584fa1e9c7c24185805606140e2c27d20a504c609881c5040a04c40438729000e1404b67829f83de1592098c27d000e04c406a9074844f09f47c0420584fa081206bc501044e035a13ec001016e14045ea42778a020e9c000422789d200020e7c7f1000106ee04385010fc600020a3c7eb0001050e01584c300d2005401e89d729ca35ba086c0070a021cf4000c501000204340599095028e050c2e6829e828f13cc0a18001021a272493841438002140408680b3212a09dc0a3814304fa0b94113802b007e140408680b30376579417e83530676073c249844685cb0b9411382cf000e00ac0dd84c3088e51c42b38561069e1c14175862d0a950d3e01585010002089c0dd810d0166579417e803f0b5a0acc003829f1e5e15340bc82f1190e1a5c9ef422785ca00048f9834f0baa112c279802b007e14344ca890f071a16b40ae81bf044d0e3600080870d1e48fa1a7c34f000200ac00a81bb03f219348a043538a0204340008007092e1784797854d053e0bc4642434f800247cc279802b007e043479781bb0b5a057487785d5037e1374b8f42e58e520a7e00085c7005509f628098ad0219050e0a3827704fa0004c2981430002043414f82e48287050c39c800123e6112c27984970a1a46044c941438056050c000801506a607e4c29834e86a7043400098a30c9107e6034868d007e0724ad780ed2a7207e42e7434f80020434172cf2f21de13cc000810d314658fa0a1c001021a021cc6b864500020434279850b132a243c8f980870baa050c3269701298a44b214fc00700560b3c38293b905d509de13b8501021a02cc000909484ef00040dd810d005647441a992712bca208c93b41bb8002158a0a3c001233504360008007242100062808001014a62b4015800104ee001c102810d07a60a7caf29212821b000413b8205021a0b9400380870bce00ac03180150e660d3c14f81bb071a433c909973d119a2634287814709425c920ddc02b00c6001c04385e705ca0a7c01f80150e664f2c0da88d311a223349e193d30eb62634b73920d241e484cb52838d0a1e143457884a109aa4854b41972d2daa01cc36d882d0ace0dec34498630376028c8ed83a505450f4e0f7829e821b001c015829f021a5794909834f853e000413b81ef040909de05b8001011b029404641f385e2554c10a830c828f001c906920f0e565b9a086c001000e46dc258920e81ab032c01540018a0204340a380b30056000439985d501aa01a4af284c309361904293909709e210a206ac0870a4e4202000c501021a051c059802b069e57940009053069e00ac261806909361904af284f32c66) (ReplayFast.packedGroup 6 0xeacca141bb827600ec3c381bb23b6200c8ed813b007614340de805d01da140c0e8973d03ba234c468983b12b61d6c1d4844f07c2485422285ce8377632c0ee81d080bb14340dd805d03db13848cd405d837604ec02e91fb246e07b4919405d8a1a11dc01984e100b911de270921080bb017427c87c924d506ee09d81bb093e465a0ddc13b0f8e14348fd9233037639a4a2241d1837a189a085d5630215066e2819014827704ec286850309c6405209dc5df1ff613e47f684651f7e168409d8fad03c215e4263413b9ff6017427c8fed0a1a00ec0e882e7284e522c95890190752236446e813b328660ec969896b0eb661ac1a88fdf03ba553cb80819b000a160423b45a18bbe16840b6850c8b4316842efc50d016e034455045a1a02216ac7df450d859a0634286878700291436003818d00ba13e402f83a7059a11942d0850d095d168601d805d00be0e9cad781dd2cd60ea42d0450d8d8e14320ddc1bb32c5164e21f85928b5f1fecc07945e8b2720b49d289228377265c95681ba8ad74e0c4f3829b225d15160e588a889af1eb426b401b803612da276c72d2049131e36382e7285a500c46c8a00894b323cbe641ed8b9607b42b985df2c2900ee281803a836f12cc253924481831e1c91b403b818200ec27181b6891344240e8914487570ea451142cf8bae15aa123c4b31c8106de03a8932818300ec05b8b12807700ec7a6803b018206dc3c38f56836f06dc271803b1df106de0a3803b80764844060803b036e1f1c8fd41b78caa0b3201dc0c1007606dc3c390da837713f40f685cb0ae616bcac041b7807603040db878722fd06de060803b036e06ec91b93cb11a24b9446788e711964ab40da80330a7e528ca6a8d8b1cd2661c2508609246648ec8e092350af600fc159804f001219920ddc787007506de01d80c10f0e063201dc03b018203447cb8ffb202a13b40db986b18ae404a0dbcfbf00ba54d4808819b26c6527c4b4419b898e1d146da85fb0c2a3f4c15986b90d7e195c0cd85dd28d620b43e8843f306e16fa0cdc1d1203100ee00a83a7007609da07ac44b10060f8201dc0c1007603d42a281ba81eb00ec1d581848077001c0c6803b01ea12dc0db844b00ba13e4363948b13c623641488803273e4b4c8f386df2aa20f942fd88fe81eb017427c803700760b3c07a84a52562066c2bc824683370acc173948b11b24b4c4b5954f045209b42fd936281eb00ec0e682cf284e0ea429f81b90336164c01080f5091118662bc81e1327918361149550818318347a6860d1ece030430c860d1e2a446479a460d8182183490895e5241e46dc14e872d07dd183606086190c9a57948e88fd70c1a49c2326d5e50182636c30c864d21821834876464dabca0304c6d94d50c33030432686191e9a030432686191ece030432686191e2a030432686191e6a151629f85448c3303447f680d1202a034430c80d11f2d186601b95e531b6404c7e9829d0c310306060866d0d070294499466d8c9a030433699132bca483c86792110e5a00bc05488d327864f4c49486830ace1304034803f2aa24af4b9082290bf60a44051957904dd1a0e24f920c8cdb0304af2866d233649c487793cb036a234c9e9853f0d663b9434086892e4119b6034868d0c9a644c26095e501821214b3488d32786197c2b3866d2a4243b2336d669119e239c46592ad006600fc29f81c329aa182476591991cd2638c2bd843f0012618c332d52b0211197eb3488d327863a4ca9084fd24d119360608649814a1de2060c6490182138c77c40c18caa1934af280d120263e5c27680c08cab03447f6464d81a24052324c1472bca0e9c0ec8277059a0004060c609006e11dc4b893c32a41022e04580c110aa213467146458ed6638231dc6c727dd18b6a0492e71ded187e3d093448c3308b4ac897d92aa104ee3a3813a8c1b0a749da460babca034a2f7d1a52cd23a4c36388d3119613f49e18929255a4684a1e95512352002c2bd45df8bbe232a2f3cc1b185a0c1460345d3841628ec2e98aa48bbf13f428592ad132e16bc05f45db91ce53822eac74f1c05174e0ae821d0b51173e3a3882d0bba51ac2df848702ae4f5a2e3d707322601a4260996f0f76197c2b3941106f610fe41b851b0a3210fc2df45ad963a14845904425b1b610922d5c2e703da13f42b980bf285a23622d0c2e72aea288a246c0ed039622a4a4e803d2e0e644c3dd865f1dba54e41bd428d925e0c2a142d531055e0a142d041c9839201a461c9313051a54e4c9f86f5091a08222d4ca5316f6085c55545a5824e170a2d0d37b2f2e06722c9c1cd059e2b4a2bdc5dd105a248cc5d85be8ad7114c3fd91328acb278497299408ac76004b1e45598e8e20b42ee889e8a974d4c0554543a5ce5cf2299c74b056618c48b2814f31ed0b962388e2f09fe0f4c39084e705ca11946be81310a6644242bc84d72ad212dc2fd87048a67072429987f9096d14ce73e89db25e21692298c52106ed0f7e1ef88d88a5f112c33a4527834e06f424e452589fe0bcc88698c88a472a2c2908a908a1f5cfc8fb450dab0e2364acd44318d826062128d87104a10a8e3dd82a283f365dc0fc43dd87ba10c220cc4f70831142e3a0805e889f06fc22745058d8e150a190c321146d007e3b8801e86b314fc1ac41c18a5e0702279c4ff09e5140e270805e8a03))) (q (ReplayFast.packedGroup 6 0x23ac49493cc801b112c0df81f9006a0c9c27f93cd124e24a448688df07ca4b44004800d021e1614771405b80b212dc1d381f90de2001a02cc50103f213fc39081bb03de081462084f31b1a05ec07283ef29ce5b6402d8059085e0a641ae41bb84ee001c0dd81b900ba02dc17e81f905e2061449581cd095d06ee0fc86c105e213fc0f0827d002306ec006801125a907860fc86c109fe001c30c800d32d102fe17395af2cd607741d483df017d0746253847483770784ac3855c81c302ac953960e8037006c34140b9ab5601a69a88b5e8077200c0dd85970a6e11bc29e86df28be1b1436189bb088d006e01d846d003601a4a92826080d3138405c803b08da006c2e69277006602a446588d3125211b400d806901c248e2034c069233a554411483db1872450a05cc03b006602e40e890ef1be637bc3714271a2ea114c91041d180ba43c201dc64909be00ec31541c989be484205cc0a51266192405c82890392192417c81d104e2137c97b91b684e34f2c467896d11ce21b446584650cd206d40e482710c92644c2aa8075090a5e54a5194d5071a25f44bf83e10912474472c8b350c02184422744898a7e119427f95650c0a185c769844f11de1b2447d80e30a55113e2ba85771305074617c84ff0392192413897070c82113c0e894d5294600bc3409826889f192417c81c9089e56d4243c4df241d113e26f91b68833137c90942f98c920a2401795a9119e25b40e491d309be484c29f956509c249da0e4c2710c9201a434684c1322603e401f81c90832137c31895e505f2053c1449453242649dc0bc8361074a535473485fb0baa49ea20cc64901720f840e486490512137c9e588cf12da484c939859124ed0f8627086488393192427081c885f31304299991283931924a9284df03910b465b28bd3042a2f12144d19d0a4a466c272952522e109c6321917f04e2192414484df23f50a260da9492850b12ccc8c427185ce4f2c46592ad256611b400d9525247107e602e8260839300ec90881c92425074697b91ce83933a2474282888377071c5f941af8e420c34bc091e0833702ac0af88d2831b23c40afc2e90e424f0c9e98929257e0c2c96485fb22050016152815f000a17620afc2e90e4a0a9418585d91262002c9d5400385d2239400181ae8277012c043408f8e4239f4a8b989e8097023c02580150166139c16640c18e4239f4225951e811f012c27480148097023c36880b3059a030402582610e421b0400381bd2e7a4fb446988cf096e4f0c9e989ed1252239c95f85fb0276018c1748b51061608a4148802303825b8426284bd03b210640c6413b800e1b4405982cd00961c840a382e916a20c2c0078229052209bc192833b150609da083c4c5300d023e04784e5074d004e01384fb0ae6530c0548013114d030613089d30309023e1d382610182274c0c28981007e098400382cd006602a44698929259208a400795e70752234497288cf11ce232c955886d014a06f4047800104ee049408783590bf60c94257827103fa0b44bda408f807e018c13092c904524ef425794fb0af212dc59b82d12dfe133c047818c8183001c1668033074e098417584fb018206144c08063020e076439289c505d202a4c13892f0616233c338867d12da2e0a083c03f09f600cc232820503de18a415986cb0152234c46588cf125215f46c188e72bce4b24257800f045208cc1188c3904de09b413b832505a206d40878107096e14ec0af40c193a6098202ec0b90c92017205cc4df0075017601d84df0076139c00a405182c6114ccc8403b8a06006c05b8051017248447f680d3003645c401d9121037617c201dc01b0076017416695e5241e1cb48b8848d23b606f4734844b242a58b433a4051803645c490680b91fda03040288f4c8183006c8b880b91fda4834166805d0982644c2aa89b88173006c27182cc803702e4341801b0086138400d8043018202e4019919b037a56a446588d1255a4aac3ad813b22820784b158b5f001215ec93c413b8172006c8cd80332b52234c48a803b00ba010c06095e524e201a461c8229258a171c8e840c181721a0c00d804309c2017400d80433226155426080b9233626e493540b98036010c2718933008603440cd404380be0e9a00dc0430d06006a021c05d0086130403980b70036029405c860b006602a44698929119604ec0e480c10e8e20b421f82f88183030424441c9806602a446993c30da254842f7413b80ba01a401d803d003600cc05488d3125218349de40b98036029402e80b70c16197a021c01b006600ec00380a911a6232c49492ad05ce288caa883a900160f6c05c9971095d006e00d84e31266006c0688fbf00ba5794809872d0c12548462b80e50dfa276c4f084fd0d224ab497889b320225544438800b0af6406200dc0b7002a0364003805d0076579402184af03b21cb430486d105ce35f437e9503030a0a4400d404380ba5794034803b008602dc07693bd039207e4142405d8a1a04ec02e81d10757138491b41d18f0e11da02ec05d02761f1c8fd917f22565a1c0ddc8d3119624a4060c3db2aa1017609d850300ba0304908405d827601743e3917e80bb00ec286805d01da140c09d81bb23f6585446988d11252256c3ad81d123ca113c91d87470bba20b4a3585bf02ae50fc0ff876b0eee206ca17848683a3) (q (ReplayFast.packedGroup 6 0x629c3a186a70e1a17a496185bf0032375c5b78c51189a3074428834e81af021c03180c905c2032c02f82d701ae1c6c385870d0b4a499407885e116dd03c60e7835325f6050a06bc08700c60324c53805f2c8e544c1ce83a5011203c4a774089816202244218dd681ab021c03180c905ea629c02f809b1612010404f84831db2035415a839b05ae035c08080b11086063c2f281688203021c03180c929de0104241809b01e3017c16b808700c6049c38785f31126548c42e85e881af021c03180c901361c2c386972d01ae049ca7740d78ae217840d440d586f60ae4355964681370004043804106ea03c409d81570402026c04f84830e4653ba04dc00102b6021c0ab80cb0276017c078820105b6026c1ba8365027a010403a8f6102aa035434d915700ca240c0d081d311ee2ac456d8adf147e2b2c569867b02010356000808701e204ec0aa84c501363d840ad81570196017c10082db06f20d94584837106ea156c170804100c653bc0a98159224608a406a80d703d602ac38d88d3167a24a4aa7843881af021c0658201033e61a40cb81a081ab0354258993301ad07ae05588d327a624a4aa7843910de10aa0adc001010e04ec0ab820101e20dd41b2804102b6055426287d90ed208ec0ac94ee82b70104931809f0905026e04e809b02a9055e000813b00be021c003804302ae032c37680151cd2089a0abc001010e03c41b283750572010409d80cb0bc2001c2c581d900860bac00a8185053a122c2b981bd0c5a2af41148b99096e019414f415586f20dd41b88365161201041de848281e3000409d808701e20804a7780f1010e2c24100815506f20d941b883750ab60b840658151020e1394020806302a605642b397f30452198c0ab809f08f6056c0f5819730d2068455a81d883d70de40f58e5d277e0a7cb6641eb86f20dc4a1283f52d99056e1ba8663010e08040658365106662e42df871b0d0a222c2e287f3075207ac0ad98690676067c25b81f907a614bc25841f9a9e207e4255415b87521d9c1a283bf07e2056a0f5c3a92dee09ac16e83bf07ea056e0d08ab5087253c406a4157829e054c1bc837106ca0104241825f2c790556083836500821f643ed87690c6a20b424185bf097a2244c5c40f1820e010407881550c7e027431a848282ab03c42728087020e0dd41b2804100c65d6c3ec87db0ed61da431a8843090602c425e816b10f615a438c90e7013e281a078c4e7010e010403185e101e2008c0aa806501d612bc0d081d3000e162ccb382ea81e3178407884e509ce041c1ba8041004208dc0f58483097a05ac04e8157013e056a0abc371010e018c0ab856901921ddc38682971079056e043806302b6001c0ec81f70a4e2ad4126c13303a507ae04385e101e2041c1ba83650082018c23d8255049e5bdc05181d93002053c06491c30e1a0c7a078c4e5010e139c083804103d607dc03280f1277e065c12696f703b64a741f5889d1bae1a1420980b0849b0dc41f8824d284a076c6908f610eee15a4c0d41eb89ca139c083837106ca07ac22d82dd09924c6c0eb844104c661a4342896f113907ae27381eb308e06840e98cad000d0a26715826c84c7106c05841eb89ce0de41ba837106ca021c5848041053e3b0c14481a10812098c23d81ea84c7041c020848303b212f404f826315690a7e0e984072ded0a26273810709ca0de41ba8371010e2c2402080631d8606841bb80b10d0a22741fd82890906027c50381d9097a448c55a428986f20dc41b284eb03d7094c12d814d2c7906a65b782ea8097012c04341a1834212ac0d4827c834307ac24e81a1053d07ae0d481a303d50a16396867683f306fc07a895b121a26bc4f09378810f000404341f3802a078623e82ea80b307f45104029805201620eac00100be04ea0e6ca93108a2a420ddc001212106de000909482f7000484c410f80021bdc09d40e58e9e1f4435f40d99e2e4c3423940b790c6346a02ec1b72439016e7f884a71ffd01660b18108801b137c7a640018002138c006401b80360b6c02393288037104420a812b03a9003600d8fbf001a404402c85ab20290036000801b001a004626f8fec801b02dc00d805900ba405c80a80111fa6119427f86c105e651b4116800c802302dc29a801b00b63e5c7df805900ba405c27f90150d820bcc37880111fbe07d47d640b78036016c7cb846d1f7e016402e901709fe405436080b705e21bc415e80111fbe3f4c7d680bf83960cec4fd80d280b7119400d8fbf00b2017480b84ff202a1b040dc853f00b62cd4477893511c225a44d493630b2e457436b81f280b7006c02c805d202e405439085770aea006c02d901308da03e42a684651f7e016402e9017202a1b0427f86190a7e06e46d98db7000202fc80c87fb0cde184430088fb140a550c4d789bf10e25f1416740bf8aee15d429f80f90bba1d3c69d8b390b06076c3378d4507920fe43088601080a33244ae8ceb083a64ea02dc00100363efc02c805d202e13fc80a860926c625c44b4897313da25d446483c5050a3fec77c84c128e21904b0d405989c200063bc81f9000213fc02c80bf0a01016628081f90d820bc427f8059002212ba02cc1f90da2000405b82e501b100362c294028003016c0fc805d016e0bc4006818505a60bf4272854d00023022006c059096e001c0fc8277001a) (ReplayFast.packedGroup 6 0x6a2094c04b010e018cb52805f01660b34020816b079204a40d4c45b220a0e6c23c80a28253021c025805f02d608f41e481a910321e8c981882b047e118c73880cb09a20b7c0eb8ad7159e04a41e841a9810e017c0b583c9034206b406583c909a208f416f81d7035106b6211994483530f745678ad7025304a410e8a3e834305ac11e83c9069206840ed82df07b906860658086806f00dc2bc95fd2712065eb1488cf0426176a0c7d7f300461e04114832f3135060e398863a82d7021c00c81698096017c05982cc82b702ac46989292a9e08a49e192bd09b217ec1f94001800264020acc0012089055e000903c82ab00048164153800242020a1c0011b9104ee0009060824f000481741078002414a080c0011f0103de000903a81df000481b40bd8002428a058c001212d027e000906e813b000483a409b8002424a04cc001213902360009068811300048244073800241aa00fc0011e11006604380cb003e006408381d8803f0054020801f0bf6120c25e804b0032041c272809b010e2c2403984b705ba071c04680890eca1dbc25c847106e6206c401844b1849023603198a705ee110c38c809f051102260c1986306f609ac136975b066e38ac0ed8ab480e7001c043809b0032041c025801f0bf601042418089092e01ca044c4bd0082018c1b798a703f60bdc221809f0e3238ac891816b04de1dec19d80f680e7010400f85fb090612f40258019020e139404d80871612618c03983a7011a010400c80871612026cc3181bd090612f4025810709ca018c73480ab11a64f0c49480892642008411b823506f60ccc1358401081a0fd40ce81fd016217842b786852d5e026443d87cd1ac90266128882b11390226c31808700c60224011826f04da5434bad840907f6161c55a868b0bc20cb2046c1d330c606f405588d311964f0c49492ab0112021c031802304de0374199951301920774b1584ae81131cb411482351c560dec55a8333073e1b1c99294d1059501ce19d826f046a0c8200fc4e5074e005400f871b00e65d44077407380321394025801f0e36023404381070d0a0224039809b1612010403181fb30c602742f0856f08f602f443d870910ea20ac62980992ece094205ec47b30c6041c27280bd140e3994bad82dd08120fec44e40bdad5e618c08384e50082008cbf981ad046a0dec05e975b110a1f343c087f308f60efc13940bdafe6139423d8c5305ba1164bb9409d810e018c0fd98630d0a20b4ca781fd0b0e39c404e9513287e54344488ae90eee0674ab79424803f022403980870096006408384e501362c2402080630202210c05896a5105a591c05e98b90e224974c31877b2fe6666400f858701ed040604484e50bd204040588dd70e6a11ec6a74101810e02242f4804b28260064584809b00c65a94c3184e5008211ec08082373116197413796cb04d904060438b090032012c044847b0bd2504c04d80632d4a618c0398107317220cc080876b287e53bc2c38127035a031c38941278ed6281c19f80f68203041c27280410fa6205459e8099035a38ac99082dd1cc902f642186e501610226020848300e6021c0258019020e139404d8b0900c6022438d8685017a023408080c9055e1c642b784a31056081cb57937482030064272804b010e026c08380730082120c044871b011a018c584951328220e9c00a814301df1f04055408d897211c4198808c817b021c00c81070d0a0104241862500962c2403187bb041a448c9b395f10e12028c06e950d06de6444064815d296603b446281dd26ea16ec2e2888b0fe60ea405e85270a96088425a849c817b12acb7a91088113018c093862516120104b2398b9017a618c0518679063e4a5c8919911019203bc462883326e901ce043804b0032041c272809b1612010403191c327f612f471980730cb6120c09381010a12618c1bd80a328224a6c1cb80890ac24dd441988930bd2217415187ef05ba076c22041018cb601cc04380630e361a14af88709019204042da85e08203021c71980630276618c1bd80a328224a6c44e87f5074e1b844f2886d02a612ac0a1810082a75cf400a41438386133209dc08700c6080c21a843b304a4c1cc8e87f504be099c1298441033e0ce409d81010956172c1a9413b87a6172c2144101a7d21b8206bc82d0dd9006600080d70032021c020813b0202120c0a180c729e5050e27380f0824f0104af0879b0c7e028a06bc0d70203131404380cb01e3000409d8043030a00541e781d881af0004043813b00be006422180410196120c16d85fb018e035c0788291030a4ed400a40f18002021c2f080410276017c03180a301e2210c05888810672162c00340f19bae4b0c19c40d78002021c00c804102761ee458480c700be032c16d84830886026c03181fd0b7220cc41693612386035405192c301ae4934a59817903a60e5c22040d780be021c03182af0be64bfc715863932221ea4089844081ab242c10682ae8033000409d809b0082021c031805f0192032c16d82f50032120c26284bd01ae53bc2f080f101aa02c2078c2e10e361c345b780f081af5434373943e8033021c065805f05b6018c06482f522ae11ec00c40d59086063c0b44019810e018c020802301aa0324c53805f01362c2405180d70976006435e9513073a0e94a8694ef0111006604380630192))))) (q (q (q (ReplayFast.packedGroup 6 0x137c7a6966911a24b9446788e711964aac4698929278606f4334826d04ce0a3430a81cd0e42038473e82371e6a077c1ac8f15008e0cec0af41cd9e5a028c12a80d30bba1d3c0e68f68851b0a1c79680a30512137c7a6966911a64f0c12a80d30bba1d3c0e6826d257e3da2118c0ab11a624a44f693d3313e077c964823103110a2613682891e590a1e143825f84be3d32144ce691ed50a1e1368f65309e59a213cc8d31252077e1c782392932579c964845108925e14118891b054d06261c7844908a20ba436590af0e06134c05588d3119624a4955977725925db40078a270312077c4714273908a2a32137c5dd039909b61338f6681330264474426789c2051a131c1bd0a86165211bcf67046e3d02128c2551df108de12a8ef9038e200c0a3801f0d8e097c11b825084bf137c0a34255803e03340a34251815a4f8446988cb11a21cc4390892925564b947b58f6909ae3c940f58f2d2f9a3d8a11cc2e90471093e270804a8473271414642378066009c7a6423588ca233c4b688cb004e13dcc5f9422844f00b42538d8f09220f0c4ac847308ea09e4bed42218d8e62320f3c7991029010e11380430e62010c00a87fb03cd08262599214840312ccc5b41ffabfa3f947f4415b82b6218c42b8c0283f31b1c2b2943c83e705f479441eb83fa42320f3d3e9264907865ac8d032e82316a0e7d73d25ce5f320e6c82d112507067138e971d3639a46d641ad8ff61cc4013863a832f1c843608027032d06a62b99042832f2bbca0e418f80ea05da0c2d77d078e10ec0644173839a2a520b5cbfd17f221145fd416994e6336c1098b7882cb129c0a1415b97a221245e74005896600120abc57908ea0d2c4798968821f138c0874035806a0a6c0b1956b005105566af92888287015c1a5412781a2021a07bd3092fe20e6435f40998a3e148468b4089839604d2032c60925121cb4350403f8ff6175c39885d1168210146ab400180ca04a400095fd11a64f0c363803f29aa1b7c3fd92bf02ae023407b403f80ca0224000803f0d8e04a400095fd11a64f0ca1e817a807f04a430485fb09c6034c01f851b011a0bf405f80990dd21c840ad8af2817f138c069803f0a32504c28a82b3017e61c409385bf0b7a20c4bd5963c824f07fc2b1408d8a36164a044c4e309be146c09480012bfa234c01984e105b60594039853f300901ce271812909be01cc30a811680e7138c06981290a2a14640a18127011239a4396872129aa01cc8e7808d0bf620b421f87bd0cae2e0405fc2b501c9019609480012bfa234c494851909c6072c2a298cb01da650ca9c83a901a600f4a4e8065282647ac05f93bc80cb00f4a9c820900ca02fe1149604800304a401984df09c606f40e181552ea20004ca183a90152234c4949605045a02fc0444165b106049a094c4df013904765248b2d00fa2b0a08bc101013a535407740cb93623762051c1470146032c025805f2e7a234497288d3125205ac08b8535074e37640b5855108c6560c043806303f6017c05982cd0082169c17581fd0b0e653c296839905c240342a781850f56035208bc16b0a6a09dc257938b0af24b2c01781968197051c065808681ab1b1c164954f075208a49df986304dd028e0a380870146032e06580148147021c0b480a30b8a051c0438063007a4f8c0b58535025212dc025858b0086125c0de973d1cd25bec46988cb11a2089c257892925564b9441685790b2e1fd406a81850b7e0774b15818b001e0ea4245989b03b24e6c078c6510f79035604396fb095e018c0b5804b092e010c2a48547007a4f8c0c780dd1d565bd2051c04b028e021c0b58535025212dc0d496fb01aa028c0b5808700be02cc166854900c600f49f185470a6a0354b5281bd2e7a5aac46988d10af224a497281e70b3211fc3fa818f01d6618c0e040d5898615e4b5540a38352051c0b5808700be02cc1668547014a018c01e93e3025212dc06a939b106611e4078836302e606b405195e1022e031c38c86d90e2a470c1518684822f0d942e191950b7e2d3c15185e881e3021c01e806327c603c417a80c72a2608ec48140f182d6021c02f80b3059a018c01e93e3273611e441996a5286e1c642ad81650cae4c3c1438117014503560a3816b010e017c05982cd0a92018c01e93e3025212dc0d496fb2d4a02943ba80f10046047408d80eb03c2073ca8895130cba4fec2fc80d5051d073e09484b7028e021c031803d014a017c0b580b3059a15240d496fb0eea03c4011811d02365a9416d83c7039e11020f0ce3f2efa544c16d840f039f105c22c881481e31dd40a3816b010e017c05982cd0a9206a405285f50bee08e49fd81cf1c7e078407884c50f7a17a43eb85bf10761ad2078c0a501e107860b58365270e53ba0e7c08700c600f49f1951101e206b626289d68353051c0b5853503c104a60a38129030a021c0d080cb002a021c03183c907ce07540df973d03520e9c39681d8835305ac29a86eb074d06860b480868253051c0948087019605ac29a81f28253021c065804b025217a4416808700be02cc166804100c605ac11e83c905be06a40d087a311164c0c11f8463328a1c440eb953107a2047401141a180be08f404383c905be06fc03196a501660b3402081a1035a075c2258ace835b018c9de9945329e50943ba95668353018cb5280410792) (q (ReplayFast.packedGroup 6 0x33c0f58043013e012427180b102ee07f428c994d03260104a86817c8163003476792ed1cd23d1a056cb6b18360844532409f8002027c28a972c813f000438785191ce101260008019019e012426f84dc8093000400c81fd0092026e28c8a20809300042818049014a010c04d950d329200640ed81fd033a0fd406780ad05ea07ac04f8e7105f614540bb8a65185a3b3c398919e813f16cc2888517186630b46188847233d026e00080190a326532024c01909c63efa021c00103fa032400e99490032033471d908b03d6033c28184df0a32146c28a8715032628844e783eb02ee179c024804306a1012600683510092188c5358a61060a298a024d2b71cd259b2021d1713252026a020ca691496085453140198002140c05982cd09ce005400085870a0607f4a0a8b2b014a50dc17082f70086036c00080b3059a01d40208019014614b41e981c50d8e1cb4ac693ed026212dcc6584630a9e09f49ba833d27164ad406a40438002140c0fe94370b0e02cc1669415165612eca869949033e0124021800105ee02cc16680d70e861f44a89817501b6010426287110d4658f2024c00103fa50dc2c3850301660b3425d950d3292067405682f505ee5054595809f1ce217a43a1889b02de27e422d839303e6076c9c38049026d02b61fc94a8813f00042c3850301660b3425d950d3292067c4168042813700040fe8007019e00340f680010b365074b25812511a6128425984a727864f4c4f6919922fe01bc24d96fd2116467432082e11cfa1c740c3960e80770004884859b004e5d442bc80ad11a6232c46788d127864aac4b692e5299a466c71a8e371c724a248cc809b0942129c2d7803b22fe467c8b0806f093612642ee874f0cb2194c2b085670c66027622b93dc8137009cba880ad119e25b48cd92892752234c9e180a5292a531c35992e3216e17ec29a9155013645fc3808bdf006e0a440ae833b05ba52ac2838132813700048cc806f097e5d8c8ce871d2c1e1c848cf85890bba1d3c68a40938002033c006408f819e0002046d1992676466a043c07505b605fc15d8f5904ea2e6a039c0cd000100de38088ed17bd000601b8087048a041c12a8033037a02b400088d3278606dca90809a800300040de8033015a23449728087036e027c734808f2d8e05ec04680b08003021c0de8033015a01cc000803d1196234c0db8e690d8e620c0bd813b0676057c05895e502a65efc046c08d037501ce467896d2752234c48a8033014a000400680930c1606dc0a9975f30da2f7c0e8942302760a440ae85fb0a6a6222017c5d3041616a410c821b14990006083808709be01cc006808701a2000404e81170c1200ba05ec503049d0006000809a80e7000404d808701de091c094403789c2021a000c001005f08bc0434001810e137c08380ef024e04040178087154208c403a866904a2095429f80010e361d143a780bd2bfa00dc07096dd04f10006128817b024e040407782550a7e53542fd938b11a24b9446592ab020e233c47383590a9a056404382370da2049c0808001017e0b7c0398c3a84ab04a40434251820e049c7348100824f049c5504231810e070c1184237837603bc11b809d010e041c235824589c6040211bc4df010d08c60688100845f13840db422d903a0cac3ca86de839b0c045ec40e98ada15e42bb857501d208bc3b141af9002184c36f41878e421b04b9c830d01a61c0c4af95d281a7272c9c980d2828f0bb414a830a82570c04087c451117a039e0b0972681a71c8436081af061a0c2c27b98b2815f009c45c88fb12be270c30e82a5291e421403f82ef05da0e24c488454815725ec1c0409381a6043c058401f8966009cad481bd1209003600f823701ce09440a3800d01263cb40de80ab1196234c144826704aa07d40e582db146a02bc2e581cf15ae148456e86d30dae04ac3b08f3b006208c2095c251028e00340498f2d037a02ac465828903ea02bc0e780e704aa099c16d81cb0b962b5c2908add0da65efc36b872d0a3a234c0958031303d04ae8e796fd1e6502be1288f2d037a02ac46981cd015e3cda073c251028e00340498f2d037a02ac468875b11a624a448a88cb0512073413382551b2e36647b7826d0b96073c3c7823703ea072c16d8f3915ae00c4a4c822d0a3a14847ba8ad115ba64d47b984df2dfa3d347ad853708de5efc12287e10d9a0c0c18382990526186c3b14093846e024c14640af839a099c7b782510062620c12f40939e5a3c941e481cd1c3a0944057800d028e099c12a85cb03ca0a5c16d973d08fa098c46988cb11a25bd43fa878f12524aac3ad80dd001e0c6c07381872ada088c1d483b7088a104420a83350256024c14e954f058e366440286cd2f950a7622282e1060a0c0419c852117390a5e7968f2504a20034144804706760a1e2e5973d11962344955875b16e908c69e192bf1eaa3cea006c147001a094413382311e3214fc14342319e2a094429f938b119e239cc0688d125ca234c9e194a30942070c14b81cd1e5a362caa198e7039a364433482512dfa5cb47b886410e4208c4b0742979e2a09440e68f2d2796234c46893c325ca54846c58f6c846f099c11b428f87760652146c1cd1ec50a260e68f631e5a094429a847c850f3cb4136c1cd04ce11f47b741df8e623c9a0e6c2551df20a1c79680a30512) (ReplayFast.packedGroup 6 0x3dc80895070ace177431940758e423caa026c075009909de03a82be84e701d415b403d80ea0aea006c03d0019018e031800c8313068c0c44227a94e089a00fc1bd003d03dec9f80f684df5fa456a40918a6202420e7c1bd039d06ce0d984d681a70db4069426190e6259a123c50f096d08160ba893a83df05dc0cc41e3838a3ac20abc9c109be3a1a0a1c1ef09be3a22094c49709be3a2a076c1c51d45037610284df1d09023e20c826080cb00547df808f001a04a47cb81b9002a3efc49789092ec6405c390824e804301cc7d681a71fbe075c22584e1000b3f7c7d682dd271a0ebc9a18acc8003137c0398fed011e003400d8267048e09bc7cb8005004203740768fad00023f7c032816c8003069c2bc82471f2e0a940168db31b6e0f2413985fb028611d41a581571ff625c44b4897327a64aac46496c91fd2078c000816704265a4439a872d2c1a5a2450a853d2ca909ce741933b2029001626f80731fda023c006826704de006c1238f9704e600140cf81bf2eea359a002c4df00e63fb4047800d04ce09bc00d82471f2e09cc13b942b1fbe019480a80050a06405a13bc2471f2e00b47d68579026614d42398ccf2c1a25a44b9800925562324b6482131fd109ce047800d00360a9426f80731fda099c0ae8085118225ac944816c84df137c0398fed011e00347e98e4302d909b6763812913e61e72133c4b30035007ead588d125ca232c00f84a52f7d03360e580cc82fb12fc0be4263aca23fa212ac1a104aa01cc7fd425584aa097e006808f034109560d084df23f60684ba58615075502ce27380b28343068427381f3802a056e00380a3014a1d7a059c0b30599026e04d84ed2051046e0f985c08227056c34a40c38186044a011c11b0045094605d90ea80030c3c0004185830a00020c9c1930001016602c8000849f201c00041fb83f60002122c893000108dec2180008467128c000423195e20002117ce71000108b6954800084332cac000420bb29a0002012c0250001080eb96800083fb5c5c00041f7adf600020f9d511000107aeb41800083b3544c00040b3816600020e2ce33000106ee4d58000836f38ec000419da11600020c3d82b000105f6b7e80008193032400040c5818a0002036c06d000105ee17a800080c7018c000417783fa00020bac2030001030e0618000818f031c000406f80de00020b7cfbf233a004c8cb409f813e05bc54d886314f905be424885714f5056654782730a45054e8d38721234904ee5cd8b9f0cfe2e72098c16308fa43aa094cf471f7d03be4b280ef10b6213c4348d0a81df03bc42b88631aed03be68388491a11034ea9f80ee819b0004063828b051d00c68c184b322d9006e0ec9199019a404c00d9269006243b42358486806300c48cc80cd202604ec938973d11a21d6c46592ab003649a423e85350b9615cc1e091f103ea011c19d8b75227d00c60669013239e00c48cc813b24e25cf446981d901a6607a067c0cf0001006e00081d9026249d400d80cf8e8e09ba00dc001019a404c0ec80cf001a49cc09d927113b2006c069c4df03e1006e00080cd20260764067800d004e49cc09d92710e425b748f89199037a038440087f513b21b0409495ab119e239c469892913da4f4c9e1859b047a08e417495e716a20e3c14882a101a60ea400782290466111449b89c3045a18745418235017648d4037801a827713840ec41298002033480981d9019e00342fd89d9025104c60ec80cd20264664734812989c249c2066c001019a0762093d177094e4612048c2a9223a02445ab41258b963efa038c071024a34dc4268d32824b211c42c8d348247104c2af812310c6216c68041238abe340c4348d70823b009c06541178766048a083c1e70fda1c52080c057092103be000836506e207dc95440db800226ac9544089866a022206bd8db3336109413a81cf22ea06f47f840d58b92465a068d025235260c491040bf804e5aca05dc2770a2a000413b80cd1f2e033c00690b72b56233c9d48df11bea034406a80d7219e61b486d806f00825cb424c80bf0506159c05d85dd09c243bc304861521da43041588b692a2260ac2df40bb800209dc0668f97216e43cc73480ba81ab09dc26f80d481af137c13b40d58002034413b80cd1f2e42dc0de90cf0a9a01040e980bf157611bc55c40d1800209dc0668f97019e003485b95ab11a24b940de817705220a948768041215613840e9857921de423c879874f04de047439090f0817f00040198ac5119e25b403983b929ae5354250808f001a074425990db21da5bf487889d90177138487740b185b62ac204fca8f151a212c53b409b860e5f5c7234049800200642a680cf02ee00342ce851b09c20122020c001019e05dc006801909be1384271854d0a3601042ce8049a02e3efc80a87211e8e2a1a020c00100321464738851503fa0104037908b0faa5cb2021ca51150a085453a40418a32010400080cf09be137427184e102ee003400c81fd329a5434ca4819d03b60fd428d851514ca30b440587211d9d010600080cf09c6137c0bb81fd00861774ca6950d329206740ed83eb07ea1454056800d02ee010403e81630c461c0486d4043800200640fe85191ce202ecca64019800200640fe809b0032012428c80010032010c04f81fd1ce26534a8685133291012600085030032))) (q (ReplayFast.packedGroup 6 0xac445191a8827b0a4409e417f89be01cc04984e10a2a0a4403582e10a36146406380950186218407f813da35a3f148bb88a30e020494101918481ff024c26f86d70e5a1c8406c941d13fa233c8ba80fda2f24ea40be83c322d90366049807309be3ee47e18fc702ca05f47dd40c3a67e0c24672892f119a25aca0e8fc51f721b5c23a409585c20a4468a8ce116fe108410a80951a5e4cfc185892f119a25aca0e91631f71025699f82e10522030c616830b133e35b44978931198232a446693a9062e0f2c1bf941d010611546d388da80d7146428a851b09c2024c03984df012a3454670806b185a0b6c11e825b1a3e036410d81cd165903666168d6d19520dfc18a80c30fea31f420f8291267e03f469687af01b203fca0e88cf2752020cb488a032f1503fe7e48fc51f723f1c16086091f825c142cf838481b34cfc07f8fc51f72036429f838481ff507446988cf27864ea44b6960f010602148bb8053292a4d6cb2540fd98fa0a4409282610e26080c6938d310dfe461c7e3870122f1030e43488571a5a0984698406b99c231f420f8d1501fa34b40928d270f6609ec61682db1a5e019c670823d04ae092c654806b062a0dfc40e89372672250c4b0813d069a0584692821b15022dfc59680c32d3103f66978d1519c21efc61680fd050605fc01e825b034a03fa0bfcc2d05560b6a07ec7bf1a5e338407e866901fe09cc6f68395031903fe11e82571c3e32a207ec03d04ee095c1d0818c812b146428a851b09c2024c03984df012a336c07f8ce310ca03f44518ce51836040c36b8cdd04b60b6a081d225315e40a207ec515012a306c04a851509be01cc04984e10a32336c07f8ce318e621940818cdf02fe337433f82831ada327416e83c9081a5c147708b19047a03f46f68a7282ff1a7430f41038df609ec3398c1b1ada3274aa08a0313965e8c3258cdd0bd6096caea40ff98e6049466f86fb183603fc672826119ce214c08197a319ba096c357817e82072744514842d0fd20b741fb8cb881ff049460d8cdf05b608f412b825b193a33743ca86d70205025628c85150a361384039830518ee025463d8c07037e0b6c603886b047a095c12d8c6718f20dfc3ca866b03b603fc19586d70e4224dc99c8c8113964e4c4b08261137a320c1aa95d30b96209a0edc3c907960f646368c810f3208fa0dfcc0718f61c4c63b886b18fe19cc0df823d04ae096c63386b52e0a112c0a941bf85b6301a04ac5150a320c1463b886b09c2024c03984df0506049463f8095180e06fc01e82731bda0b7c334839514e20f24633821d1dc23f24a51917a837f301c11e825704b6319c63c867f1c3e5c1464083c91031025618285150126049463f838b0506146463b886b0a36138403988a31142301c6b68c670f1606fc1068c790cfe6624502933903f22b9c206928b03b608f404a41f987ae5c141c1823d1bda29c20e6c40d05b906fe3f680930a2a07ac0ce85b9108205f401e8259049664720d5c86b035504963518124831b01ac6708c7d150234bc696821d1bc505b621e816d039a33820b6c303060a2f12033c06710d6217c672412585060e8c13b40d394f601f45e740c19796218c5fd40758ee62a22032ca7700fa2f22024c51f0a3a052201cca6b14c60c1c52a40218d76147c35b400f873a63fa000c01501a640547df800f1fbe06fc00090170e421b0473e93e713c2404448680f507520084002c1772f69000600a8fbf000205f47fd800f1fbe112c0df80d3202a1b1cafd90110032075c002400f802a3efc26f8fed02da00b401c8fd301a64054232800f1c823e5c023833b00923fec02b8075118202040ae942b1f5a15e403286c709ee0632032c0151f7e00e47e9816d09be3fb40078e411f2e01247fd8057005a01d446080d3202a02040ae942b1f5a07e480c901700ca00547df80391fa605b426f8fed001e39047cb802d00923fec02b8075118202040ae942b1f5a069c069901501061b1c4bb84651b6613d409294bb2f7e552c24788bb0aae25a429e83b71c0211d203ac0491ff600e47e9816d002a3efc26f8fed001e39047cb833b008e00b4069901508ca25ac239853512323eb4363857903f2561ca5f901909ea405c032c0cf2021012601c8fd302da00547df84df1fda003c7208f970676011c000802d01a64054037817d00ca405c96986c105d22d440af80c10016231ca5c400f802a3efc000816d00723f4c069901509be3fb46da84a1094e3fec037817d040607ac03290170cb2194c9cf88fd25a601d45a885670092158438e800f1f5a4064b64874f0bba077431980fb01910306969896b11a900e600a809304f2034c80a801509be3fb430a80391b6e36cc14d81651f7e3fec0be9017257e1c8453382bd0182277c4f2800b04564ea448989350492090c18583110722107c99c812a84f3034c80a801509be3fb401c8285003505b6049801481a7138400a404989be07dc0244075802a12fc0be8fbf03d6405c26f8fed1b72404403a8fad01a652140fa87cf1f2d01d600a817d202e13ec03786cb00ea01940b640758afe005426f8fed08ca2512032c01502fa405c39084df01263efc03a8f47031e019422990190e9e16742a68a8680eb00547df89e9125e12fc10186530cb219040be90170e4207ac26f8db505d201d4baa830b088a4064148874f2e16) (q (ReplayFast.packedGroup 6 0x175c028420f83aa026a0fcc1f9022e218c42b8d748403215c5e541f9822e34144248d0283db3074505826a83b7212466d41cd915a021a0e0c083010a015c47c41bfa5da2f7c91d41ab8ca6080a0d2c66704de18f435c41a3834663c4ab6418b8346062a0bcc17922ed063626f920c830745fc0be919c83030de41b398fe82f3060c8bd416d8a3e1d7a0a5c14b31fd05a626f90ce82cb024c025415790b22a2a0a9c481123a6694064414f82c609420a2c735210904f6006822d0e320dbc3314121a34a451c1a0902081ff09443b090f081fb01cc000403b8a3200ea079c29102ba588a020c5fb2ced00ee000803b00b2010201dc4e1007500962538127230e1c748c4400d81fa03cc1af809306da63fc039800d033e137c6f483230002138401380a7119e25b40ab8ee52846009476886150432093472b40fd81e601cc006819f09420004359815681e70d7c049836d31fe01cc006819f09be37a418e832301e604dc02380ff01fa12fc0ab8e570002080400d40fd89be01cc04980ff06be0dac079836d31fe0c8c6f4831d026e011c139877d0eda07ac270877f0c7a0484067815701fa11bc0008ed513b23b42090c09300e62a8c3b6836906be137c3eb846103821afc081c267004503fe079835f06da63fc1918de9063a04dc02381571cae3a7ca53800081fb055c7688ed5310e395a079ce1b02ad0036191831d06da0d7c26f8de9001a01cc0498df106be0db4191831d1bd200340bc81571c36000471a81b5136a2912006c135027263fc00640eb81360002059c0730341026e03980b2812b00cc25383c32dde0742035d02702fa4082017c3fd086657a406440238a32145428d8073005e05b406380eb012a008c04d8b79183601ac4cf8b19197206646a1409b860e2e545b2806b133e2ae40cc8d43177502565e9830719b5008e270851501d6024c04d851b0a32019c017816d018a031c03980f305420c1c14d8c1b19ca0254011858d1631008e5bc89cf1972397421383c9080e32743c8832b126e22d44a68a1f2f0a5ea42c4818119ba335c16d81d304a6099401140f38a2a138403984df17ba03fc7e298af22ed03ae28a851b005e024c0b680c70a3213840398d1519c22f645bf8387053630b40758d2f00ce163459680fd01e6349207ec3c905b903ce4b1937f103a348c65440eb985a2dfc035899f165a06646a18cc0813700bc28c85150a36026c68a8ce1042a03465bf80c702d9026e01785190a2a146c270809300e6137c04d80d102da03cc063806705a203ac1508307052a0a6c66d8b791836339410781031632228c4e78e5d080e036465c83c9193a336418b84270f220cac3da81452575034601785190a2a146c03980d1113e03ce0b680c705a20c1c66d8b791836083c0358b1881a3146c28a851901a2026c2709278813700bc28c85150a36024c039809a81b3053c1d298fe818705f400d409b8e6205b406382d101d60a84183829b19b62de460d820f163201ac6728095139e397465c83c9080e109c64e8791065624dc4a697850b1206049ce8cd6812b2de466d85bf19ce227c2d1926e80d7267c2068e5c805f146428a851b09c2024c03984df052201ac0638095013600bc092826104061c4400080f30e4205fa017c02f09be01cc04984e10a36145428c806b018e025414888a10186048406c8fb922ee507439080fd119d036626f80730126138428d8515052201ac28c80c7012a00bc45080c3024219a48cd8721027a531c06c413d8e4222842fd86b50e1e4672090c121027a3f0c0a991750e1e1c041019182827b1cb44c287250e1e46aa090c1210e5a466a090cfc313fa45d2061c06b0a32031c1488515012601cc061808511822334a0e800081d7030c0b48a4f042a29fa061c15d02d208741088b7c805f026c26f80730126138428d85150a3201ac06380950522206406180eb024200bc0ae80851182233409e9225205200b4ad4413d83560b0c66d4121818607b2075c8af01350346229812110a6339a061c29109be01cc04984e10a36145428c806b018e0254056809b103200bc049815d010a230446680730e62507480c40ad812601cc26f87310e5a1c848bd8fc923521c040d2402f805e1034056409b89be01cc04984e10a36145428c806b018e0254061806701d60e8c1d088a3005e05a40cf80ad24f21cb416d82b101a2026c36b8c1281d70a4428c85150a361384049807301d6228c09e812504064054079c0272f820f0c91b40eb812601ac13f82770cd209cc11e851b0a2a146403380c309be01cc27080c7012a0b8414880eb244a3b9c8148ee9005a56a40de88d3119e535c359892927521e4c29b808300161414163406780ce5faa075c09304fe09dc13980c505c20a4428a851b00e6137c0c6964702fa03cc7fb8dbf200639040ec81651f421b5c075928518610636390927a827b01ac148813c82ff507446793a9078648e209ec09305c201cc00080f3a83a009c0df40c389be01cc04984e10a36145428c806b018e031404a827f05c20a44061817f1a3230c4435813d0e5a1c8416d8259250a4f8c0c68277039a36a47e48fc71146227c41581d90c421f2c0798780839b024c035851b0a32137c03984e10a2a031c04a829105c2030c0bf8d1910d604f499f941d037f234c4678929275255f404141a5a35e05f48c4418d8746) (ReplayFast.packedGroup 6 0xc45f3885917c903f60ab8a8c81ab00c408980d510ca217c5ff807d152d0356018811304b2216c5fc807d152101d603a8d14816f14540d040998a360682034c1a109c201a2044c0fd034101a606a844504be0684018808901fa009c05488d3278601a402291a280d3009c05488d10eb6234c9e986f709be175c73480b7332206f490c8167027e01a491f806f02fa08c439a927c80d339a42eb80270152233c4b693a9119625d425380572272089ca11806925720262044c1a100e6000403d80d504be068404481ad23350226222825f2b5623443ad88d327a61724cc8815d023a14d40de8051004e068c73484df011204f408b8dfb1bf2435409090de827b44b470c8e17224a0486ad588cf12da04740138537294e007c0e841179086632c22f408980e6137c421845f00de08dc0be823108c2512c39a8121011243d206ac843124a068403984df08be00c406a87310e4e49fc8d59223204e0d040de8285229a072c04840d5908624940d0807304be00c408b852102da09244218481001e035412e807d02b1045e42189250062178c06a819081b301f40b9407b84be01ec069c5190341030605b80b99fe6129c80040b7837a02e203dc84326e20e7401880b7018201f403d80d901a6044e4bc885f10b634b203dc84326e20e74060807d018e117c03d8d19191a044c0b68219189d044e1818d5680f7210c9b8839d018201f406381131916313403d83030131044e42c884326e20e74060807d01b23454625851500f5036628d805e818303045468a8b108a21645348a8f08ba2a22060c0c1152e21944278a931536117453740c190be212442d8a911532117453640b790864dc41ce8031016e297c52c885b14b902de0188249016e0304069c0b30a2a1d7a060c03117b6291c5e940b7908610d4240845f00be137c03980b702ee249499b85030a36650c06a8ec70e622f8a05bc4a103ba081c2dc81eb0002136cba880b880bf083c3af40318062012c018805f013f026c0f9407b90861d7c10c845e80cf0e7c9b8405b84de07e2018c0931086034c08b813d0a3600c43cd805b2fce095c22985e30a0609e202dc03101a604f428d811700f6016c04985fb00e6137c421845300024b040be86ad09c2019c09387c12839016e04982a500e633d402d81db0ba2172401d91a080b701cc049800d0f6e1a6435684e100ce01f46108a790e260b6c1328253074a05340ec403181a604f402d851b022e140c28c803119ea027c13c80d4813f045c09e851b0a321742018c515012601ec15284df1086019c1808453013e1c3c10186b904e2129c018409f9912218c648407b81822f8a02dc13d022e034c049884303c21484285851f0e8a044c05b82a500f601f404f80d916e607ac10d805b2bae096a02dc4df00e6024c02d84530bae66420f0c13d022e14640fc413d81a6210c1cf8889049a4dc40508237073e1edc496874517121da409e411781a6210c38d8117039324b4126411780ca034a034c0930bae114c02b87350e6259a4a538701037a531c03486b33322234c46588cf05420a541818793027e14dc4948975275225b4a5694fd2d76089c4d384d50f6a4b5c164406589c2145428c80230e621cd403281c90126137c093845300e6129c80085d704f90196049817d03d6469406c85d708a60192069c4e10a36145428c828903da045c06981e100e6024c26f87310e4e46ac911902708a609f603499912e622f220f0c4e10a2a0a2c28c807309be210c48e839f11124dc4ba0976b0b7e032400e80170e621c9c09c828481a7045c421885310be034c48e8889192a0c0c60140d390be21ac28a84e10126137c01180d301b207ac39885d7024d045e28c851b022e2f8c13e8bfb1112183a08bc4e10a36145428c828903da024c42181e11aae345403e8a8916e634ec08b97410b1e2d0208bc843022e33d440f830108a609e4bc141e189c2146c28a8519051207b4049884303c21114431802304b201ec06c8b7303d63514229825a83c301cc27082dd0a36210c14681e11a06067c1cf937107d206645c58d4319a50a3603984e105ba146c049884310920a34011807d14f22dcc2c48cea851b0e7c44493712e820fa45c6819916b6350c66a41ed851a07b462d8c4b10c62124610888918b907b604982a505160a3c10188430e621c9c183928123561a642eb81ed15510a3e04984df0e621c9c8d592232496129c2eb8c28851701cc04984df0a6a5fc40f587310e4e488c9258e61204d0a2627085190a2a146c039809310860b6c146828b16e6208414d8288851b2e645ce885f17410a2e03982db01260a6c1448c5b1876162462542898e621c9c8eb4285a1f646ac93f922308d6409a13ecbfd17f621245f1427b812601cc26f87350e4e473c90f9023294e491a13cc0730126137c4218001267e00ecaec817884df1c6c1ea811684b7024c039800109be210c0bc8687024d076e26f85d722e902de05b8ce503b6339a05bc0b71a32215c69b40b7909602da12cca931a5e01f45fd4257a8b629e403e8bca849b0e7c230424b9b2a09aa034c1bd00d257f2124c4950c8d090e04d82dc81ab175c06a423f908638342269160845b137c01d91708457137c01d91788437086c1158d41109634fa115c85710c6352a10dccef19da2124674421985aa026a10ac19f141905c6775817080a3)))) (q (q (ReplayFast.packedGroup 6 0x210c3d088150fda005c03884df0c6e146428d8515005e1a643888044802f02f4421800f002a10141ff840307da068400b801d00421e8428c851b033216fc1a1805d260a3d7c0a94021abd209ac3e180c8803b003c20183ff017a005442187ed1a22092a00bc1a1001e100c1ff80bd108600549b88067073609ac3d088150fda00ba00ac0150a06007400a81a1002e01cc12f800f00421d1416d8039080a017456e8ae30f32213456f403980961464388812500ca00fa010c8430342137c0079315002e01cc12f803d1eb201b4010840d157e2adc22982748043003c0d08073002e097c01e8f5900da137c0e6401d802a068400b807309be097c0078843003a5dc43878075262a098416d827908a600e401e8f590162382c01040398e1e1c3442186b5281a14742eb87c31839007600a85030072005c0d08073002a097c007884304c2013c3a2801d1a2201a4adf80870a32106a043c3f9036e074a00ec0150342013c3a2800f0072005c12f801d080a100c45f818f0b3609e40a78a3e809f005c0d0807304be003c01e8f59009e0074036c4050161013e12f8f59007a068426f80730a420b6c04385d7173100e60d0851b001e210c03a86450342003403883cd0fda20543d280390f06098407c801704be0f2400e803d0cd2013c20681cb00da09cc1b0837d2b7e09e42298c11252a308a036c07304be01b41ba836f01920284103404f801e106c09a811f1bda01b40644039801e210c2028437258604d200ecab3081a013c0488104802f005428180b5033e005400e8017015a140c00a81a10a3600bc039825f001e210c0388815020e1fbc01180c502f61c44207823b024a0d1c1408038815b005c00a800f10861fb4281881481230c1c602404f973a2e441828b92802f00740cf81a100e6005400788430ece1e8c3d287991026103c00b804f00324cda027c07309be097c02585210e8a00f47ac8aaf010d012e0b88c2718c2219c62e4017833e0ee400b8184803b067c0d08073002a003c1ff804b077201d402e87a3026a0e740278017803a005c09c40758a06005202ec843001e20543f6851b039200ba025c843001e0fb40cf804b00ce0662025c00f03420fb40cf81ef117e00be28c851b068500560b2804b09c2145442180ad0ea201c426f800f262a191400a802f012201d4b1d805d09e207aa02ec8430ea2137c007931500e61fd413d8f5917da2f6406b805c80eb210c3a88071001e1e649b98b8906c60e9428c8661040609ec7ac8bfd040201d2056c0711086137c0078015005e01cc28d8515317a02b4011800f108662f499a803985b600e403e8b93174621545ce40ad9242019c12681a508660672048c05f0a320244017822f00be01cc050c22d0bae003c3fa80011cd20ab42bc91408123138402f404f9086013a038c00f10861d72031c453051e3082027d37101420322017c00f10861fb402f802f0ed2138440a402f80be01cc01784e105b500be421800f05fe0dbc9b6818700de199c02f83b1002a1384010c4df001e210c98a826104f2114c5c980211eb100560078843002a4db417f818706de0d841398062802b097c02f84e1002a00bc1d1825f007a013c34f85190291013e42184df001e4c54024851b0d6900be12f8015001e09cc141805f00e600bc27085190a361454022c203051e00fe6258c2110ae3172017c6f305b50056421839b124209cc12f400f801e00541cd88431242117c230825f00b609cc01784e913121d2c3af402f805e210c00a800f073611149b8825f0f860674148809b0ebe0c4426f892f12620324466939f2752013c022803f2802020c0168ff2807f049cad580b8805f210c00a892108be003c1cd937104be09cc230805b0f86067468882910e361cc4393898901361d7c26f803f0e2e1a8c352820d00e201440488401005d00fe92590270e02488a00ac03f02b600fc107803f002902663fe80c8812f04942a9820280b70dbc1b08276807f024c28a800f0a32146c09181250406137c039802309c200fc02887310ba21fec000933f0c75014609381bd017100fe0498515001e146428d8123024a080c421930509c2008c03984df00b60a4403d8453007e030405c81dd004e029c46993d30ba21c9c2eb805119e2025c91187fd0e25025e253846f28f206c4c65912c807f024c28a800f0a32146c091812504060a4401184e100f600fc02d407b812601cc26f88430002049ca0e80ad11a613649e182e10e26009438e917880b7068403d805b00e63e8c0eb800f108608fc58e8b2510b6217c5919793164101ee11f85210a3a016c0398fa303ae137c0078843164a2c8442c884716462c9c1d193051b2652d48948b1b012e476a034c36f06c209ca02dc0d300b60684039819280b7068402d800f1086024c039807b001a4cdc3dc83a3024a01a4358809903765ed204cc36f04fe1c4c41f406987464e4413b876706de20f202dc00f108603bcbc9805a80634cdc41c883d032a0074119400f84be017c007803100d201ee28d812280d3210c28c85e8801f01a403d80d50342003c28e85be801f035404c825f108612040188071001e03f406c816a81fb00c407e807d022621644238c00822700c4cb940fd81fa2a6c4268a9681fb21644238a9881ab02640d0825f0062210c21b92c3016e146406a807501fa044c03e8be08227) (q (ReplayFast.packedGroup 6 0x6f429f846b006a47bc08691cc802312fc0d581fc8013137c23b8093005600bc3a78011004e02a4025800902fa12fc101865903d6232c26f8073104a11140c7808f01c21c843fa8a31002e00563b0920c8013005400880070126009c05488cf2752012c26f8073104a1144225844911ce00bc334803f00920024040829b0072432c06f8a8300520e043cb977912f900e600a835b0022001c04980270152233c9d4804b09be01cc412845108961124473802f0cd200fc0248301060e0a6c46588d313da00ac01c816903d2013a00ac4df219e050c0498011000e009c05488cf2752234402584df00e62094228844b0892239c0178669007e01240048081052a00f418083070536234c4f688cb005622f401c8015009f0634067808e802b4b9408e85cb2f7e00542a080310d8623ea01ec4df0079002614a829b007e002402b805300f2432c73f89432a762a0c49b85410655012607381c1009201fa025c09309be188c003404980ae015401ece7f128602aa008c073002100be03980010126006c003802f09be009c01e95a9119e4ea44ac91fa807b024c013801b054a001c01784df2b52234c4678929275200f4311921100fe002c96480458a06023a01ec00709be024c0178073104a009cad488cf11ce00fc0a1803c807f5e446f3403d805e006c049872d27aa0b840ce81dd054a009c00395a9119e4ea426f803d0c4601fa01ec027000e56a446793a911a624a49e184490896002c00480552dea04ac4a793252f0a581201cc00f00ae03844ec904309ee20043fb8575086217b405740318fee6422017c01b00e6001c049802b089600c47a380390e9a12cc0168fe9118225ac720826308ea3e3c7c685fb005d00e62598f4702aa39047ce4031812612cc039800709be00c40de826d03fd00c60038093089600b40158031042e5f047f440318e9a12cca6481ff29ae17ec0b1879f219200be408910a805702240498023000e00ac224844b08a209440079615119e239c9d481bd00665e4429f94d502c600d401482d90012037c3ca807f06560a5449b8edb128500ae011800709c2003c232846b2c2a43f446988cb0ec24f0c87f802b25d65efc87c817d21c100ae00786c721f9008e0078022804b003c90a402389be485200ac5730a72038c0884007800e005404440178e9e00342ee856716c1005626f91710126005401180a50076005c0b7817d004a466c8bf810d294e4552012c00f0a0646b200bc0a50076005c8cb86c72cd2232cbdf8182802f1bdc05280168047024c2228102802b00540034021801e467a00bc03b02dd005600a84e109de45840398001283a234c9e18017004239f48ce4021802e01cc00091610076119426f933f235652448d1401780e600048b081c7002e099c8cd801d8c5e006a00bc6f700e60004a0e88cf12da458401d88d125ca232c4ba88d312b6137c99f817d232e45fcbdf870103a213d459f919b038e200c1f1840b2f7900560498006801f003c4218015103213840078843002a075440c4015802e02f400a823d0792003c421801d0812103404f80930042079c01180250056114c57e8b23028a27aa015c0250046003c05e801d013e103400b802b0bae114c39885ac80570094011800f108602f401088150f421e8c00e809f09be103410c80171fe6114c2eb8b1b0a3a2c72012c023001e210c05e8021102a1e8c00e8219002a009401581a703723ec40fa8f9c805702f400a801d0432003c20483f71086008440a87a300461e8420687f50e624c944f2893503be0a445038b85042900960de8023801e210c05e802103ce007404f809309be086400b87f5000209e4a0e88d125ca009438d87350e621c9c01191a5234646ac024817d23c601440454025803a02f404f809304320004a0e88d125ca137c99f8279001e1fd401291e30442468a012c0bd002a007404f84df0432024c99f8001001e210c01088150f461fd4ba881c303ea18ec85d4023803a02f404f80930432000400787f51086137c99f817904f200840f3840d002e1cec01891092ea209047294021817a007404f8093001e0fdc2068219002e1fb401285190a3600840008279004600ac0b7800f1086041c06381992ea100ae5908b5b10ae2d02011c7312335008622980bd003a027c00b800f0046146c28c809309be103410c85d70ba22c7439a87310e4e06f40358050803b005c05e800f108600843d288150fda007404f80930a3600e200ec0bd002a003c42180210f4a20543f6801d025e005c05e884300961d54012c5190a360522010c015003a57a40078843004a008401e936c804302dc01080bd0342024c00a801d04d6005c42185190a3600bc04b81250e22018a012c1a1002a00741358025001a003c42185190a3600bc12285bf005604b41d18175055660da012c021017a068400b800f04c2146428d845318465a6c60e4021834214540d0809300e6000405e800f0fea210c26f933f02f209e401080bd0342024c00a801d04d60a4400b800f108600fc3f787ed081e009428d8023033e025c092807a807f005400e95e9017a003c42181e7004a20e401ec2332b7d00960d08093017a01cc000941d11a64f0c26f8015003a09ac00b80711086012c29087451cc6045410180248043068404980730002003c3fa80bd1086137c99f808d02f100760d080bd001e) (ReplayFast.packedGroup 6 0xf9202dc00719c101660038c2480ab00343c04053801245c2028c00923f5013e004920c804b0024012404d800e087a025c00f24f501260049120808f00341bd4045800e0c32021c007062101060079188806700248b6402f801e4712014c00f23a900763a781a0802b12fc0d040138bba0682001c0bd001e068400380eb0006005425380572962119401387012cd20a4414a82a11196233c4ba8319275225b45ef8227284607440ae8ec70aaa1ed40a0919b24f2474429a85fb2cee04840de8325067649ac2db91f30bba269c2d8820b0ada0eb48a04003a46e068400e80c3001e00740f180eb002a00a42508267040607ac93b92790cb2000c00b801324d5005e0d0800d0ace027400b400381d60054b3488d31252466c05291f3000609a4af3914124d60ea4002402980520684003824324ee006c25f82e90406306c603865901f500a600380eb002a5074a63964b11a617ec79793d3125249dc8cd81bd29324b2417491d104520c240238784803b001c0f180eb003a49dc3929084803b003c93c80eb002a12cca64801d22ce2bac8e8964b0a6a07d4797401d8012001c0758027002a029c46993d3054a12cca6b85fb014a07fc136802906120b8403780990d6614d40ae81a1000e011c3a382a50cd201bc05282c1003a0894017805b03f62adcb3b8119026500be0068047118a04cc09b833701b50076052892d118a0074a158132805300543348fd6803b029422d836307360e7c1c9813b10520b6a00ac0092421003600681a08013137c0d04007800e002402f80a280231cb400d400bacd2233c4b693a900550026007809300e60004013801d001203e426f800708a2112c22480150016476c0a180dd236e06f4ad580470676234c46793c32752004404787470a064844363802900360a9489c872d2fee181c07393d50bfa0b8c45b856d2672275450783290c9e1f145d98cb5024a32da014c00b09be002400e809300e60004003844b23b600548db81bd008e0cec008808f0a06484436395ab11a21d6c46592ab00825efc067920c80230ba40cd948f2422043400d400b812601cc0008027002259a446989ed00160a941838295003600cc003844b001247940be84bf23ea080c320800f037a39cc7378313031247bc12380592235002e0398001000e024c22580112cd2233c4b693a911a624a42248027005239bc8f28e73037a00bc133801b0d66020c04294d716aa17fc29b800b00aa087408788fb0aee1b3c05f87e5059500be039800102fa47d411c872109c247ca014c0730002001c00480930896005426f8029002259a446793a909c200bc0198267003602144f98211042e1acc29a81f5058a4502019c09300e6000400a800709be0024225802900221384017966911a21d6c46592ab11a6009c0198041803a002404980730002009c003817d007e033c919403f8676011c2e580cb0a6a07d45ba912a8067002419d8047125200cc91b815f247100ce004833b008e00740038445097e005c0f58203092664740e58229259249b48a180cb0a6a0a1a017c027003a001c22291c123a206f499d801b02fa005c8e9831323990046039800101261c0404984a700e6000400e8007088a0a441528307003659a43a788cf27522f7c10e82110022147406840299bee03b472d81291cea060425381bd0e020ceca6b82910081005603980010126005407694a702510056049829b00e600049da802f09be007404980730002009c14d80070896476cad588d3125200cc90888cf2752039c9e993c3119606f406e8143047a1124228800901f211140f886130c0600fc04780e10e421fdc0a38029021e47ec47d801708d2005201fc09300e6000426f95ab119605f48fd80cf241a00f60e786d52f7d00ceb9a8044805f024c0398001000e112c00494a72cd2234c494802f23ca09541088033246e5cd428192388067529c12a815d2cd2234c48a829b0c2a15ac25681cb225500be0398001012659a4467896d28ea006c469802702fa1384017988324ed00be039802f0001005e25f82030cb207ac0d5800d0ac2202400b402f899659a200ec00f09be01cc00e9019242a4754b3488d3119e24a44b68093294e51d491d801b02fa5cd493d401d89c2003c00480071c1a01cc00e81f703ea49bc29a847d0001007600480071c1a0cec039801d0002008e011800f006656a4467923b275225b40158092803b024c00480071c1a0cec0238073003a000401788d3001e49e40af927a803b003c003807309be05f400d82a5041200f446080852032485493c8217003900f600788cd203200be0138ac48057009c38081d117be03cca11402988ce015c18c86c12086051c0d780e8802300440148307018e2e1a014c0c716cd00460088307060a2e9a008cc8906022f8a004c073012600ac26f8007088a15340c780110b36177405d814f000206d40048043148a05dc0e940098012004429f80ba8023001c04984df0a9a0024015802f0e9e01cc000801100523cbc01ac02d0152233c9d4803917be232c232853f006a03fa01cc02d0152232c2328163029e37cc6f780ff024200d60be90da8053001c098818f150e00b40039615037a032c46782512752239c08483072ad50046004802f00e6024c01584df000e01842258029219237cc128810d0242013400890da805359a446788e72752))) (q (ReplayFast.packedGroup 5 0xca0e88cb0022005604780510352013a008c003283a233c4b6846525c6592ca6385370036004400a81bd2339006e0028003283a232c91c87612465005602b8b15002246749368ed7003d0046001941d11a64f0c36082352c1d001e00280030b3602cc009801104160054000941d2ea2232c016801b052a0a8401980072c96531c30080210f6a000ca0e88cb0066234497288cf27524aac02b8bdf162a05842948357134e1fdc2bb80310ada03841099143076a062a019c0050006012404786ef00a100b601d8052802b001403f85bd03ba00040028003283a06f446988d127a61d6c026807d00861c84c74808e802300142cd80030aaa0044016801500025074047805111a61c840cb93d300d201f4021402d8aaa00140018007094e0004010c06d2471001e00280031c8639040008251283a06f4b25800711a6233c4fe85350a7a14dc4ad93a90bf6006c010858901c248e48e98037064a0cec02e91f48043000ca0e88d125ca232c4ba85ed0f6606f4016846500d200c403b8319130638044e88d8f2db1006e0028003283a234c9e9817f0e42010a003c003283a232c4ba806d000d00560008005283a023cc7980508023001403f803b0106000401998f32839001e002808f2472129c080400580061b44002801700e2026c000919d000e0082002c003000a2424466941d0da203aa002c017002a080c32c81eb00e200140e280b3011250740de88d327a6018c021804500de0a4403e82e102ba06740ee805f0b96053c008801d000e2cb4616805b00ea474c200987b086a0e4c41440118006507446993c300960044012401780061b4403980ea8023592c2c4960e800b000c3968721000a06f400d80710166405a002c0b30002004400a81eb040601c40018721283a2344972808f000a49b498385cb08fa5b1c02f803523ea07740f2819d019a450a002c0030e4201c4025941d11964aac469895b12520054101865903d602cc0e2801723ea03d41d480050366450a008c011000501ce0018081003501960438000800f000c3608721002a080c32c81eb003a50744ec8af511a617ec3fa93d30086011414882e100e606740a58065088610d4003889e80db1c84036408780061b4404d40858ab20682011c023034100d601a81a0807300e40d040078342001c12b408384560682040c0072201002600491da801f003c0df407f8012136a01dc03b03410036006811a80f700345c04079819e068203ac00d001203da039c0e5034101c60be81a080df001c127406d800e0e3a035c0091c4101a6003999080cf00340ec4065801a60da031c0072e5d0186006880880bf001c111405d800e) (q (ReplayFast.packedGroup 4 0x233c004800727520004007400980020092003c001000e002400186d10002523440c824300b10026000845f0002001e19d8007004a0014032800100160102003c00100ca0cec00280228003005c00186d1013600040088009000e000ca0e88cf12da4ea4013800d00264b345ef81d1007200548e6833b00550056001941d007a232a009c00d000a000ca0e88d10eb6232c95588d3004e48cc08e9883006a00fc8e0400d800a000ca0e88d125ca1b44121800d094e48ccb6391e4801b06f40028003283a234497288cb13ce27f400681cf2d8e1b54bdf91e4801b0014001941d119e25b49d488d312b648cc8f791cd012a200c192805c800f01e4003400980061b44003809b000200440de8005283a234497288cb2556234c494801d025201442338015009e006441680490af2042c0d98f2300120ea4009800d0cae05ec38b4013802620b400d80f1003a1fd403085970a6a08140a8807b00ce636200dc01d0fa254f2006c82d002603c400e80851132626c22b84590f960034023806b02a2015200ac00500a2119c00186d10136000427a85730215004600280030da2026c000941d119600b400880510952013a008c005000650744658465232e45fc27a85732ac5001e0038087000a000c0088001283a232c00a8465094e006a008c001000a) (ReplayFast.packedGroup 1 0x97c0008025000a000c032941d11a6009c00380010012620c01740098002019400394a70051001e0028065283a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41113 : (runProg 6 (evenMask 217) (s41113,get4 s41113 0) p41113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h38 h44 h46 h72 h80 h85 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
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
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s41113 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u46 Z3175 46),Z7006,(R u1 Z3 1)⟩,⟨Z768,Z3854,Z7740,Z768⟩,⟨Z1540,Z5416,Z1540,Z1540⟩,⟨Z2547,Z6237,Z2547,Z2547⟩⟩,⟨⟨(R Z163 u8 8),Z3299,(R (R Z7138 u44 44) u108 108),(R Z163 u8 8)⟩,⟨(R u91 Z970 91),Z5017,Z7849,(R u91 Z970 91)⟩,⟨Z1758,Z5549,Z1758,Z1758⟩,⟨Z2659,Z6536,Z2659,Z2659⟩⟩,⟨⟨Z475,Z3447,(R Z7296 u80 80),Z475⟩,⟨(R u24 Z1206 24),Z5120,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2011,Z5747,Z2011,Z2011⟩,⟨Z2827,Z6729,Z2827,Z2827⟩⟩,⟨⟨Z618,Z3661,(R Z7456 u80 80),Z618⟩,⟨(R u27 Z1396 27),Z5276,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 Z2330 46),(R Z5970 u80 80),(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨(R u121 Z2945 121),(R (R Z6894 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3232,Z7031,(R u65 Z31 65)⟩,⟨(R Z799 u8 8),Z3880,Z7765,(R Z799 u8 8)⟩,⟨(R u27 Z1559 27),(R Z5460 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2571,(R Z6305 u80 80),Z2571,Z2571⟩⟩,⟨⟨Z187,Z3315,Z7171,Z187⟩,⟨(R u24 Z1006 24),Z5059,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1818,Z5602,Z1818,Z1818⟩,⟨Z2681,(R (R Z6575 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨Z497,Z3517,(R (R Z7355 u44 44) u108 108),Z497⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5144,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u72 Z2057 72),Z5776,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u24 Z2863 24),Z6770,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z672,Z3718,(R Z7479 u80 80),Z672⟩,⟨(R u91 Z1428 91),(R Z5325 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2389,Z6036,Z2389,Z2389⟩,⟨(R u121 Z2977 121),Z6916,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3263,Z7058,(R u65 Z65 65)⟩,⟨(R Z904 u22 22),Z4908,Z7789,(R Z904 u22 22)⟩,⟨(R u91 Z1597 91),(R Z5480 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,(R Z6341 u80 80),Z2594,Z2594⟩⟩,⟨⟨(R Z326 u5 5),Z3352,(R (R Z7208 u44 44) u108 108),(R Z326 u5 5)⟩,⟨(R Z1041 u88 88),Z5083,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1851,Z5668,Z1851,Z1851⟩,⟨(R u37 Z2703 37),Z6613,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3570,(R (R Z7380 u44 44) u108 108),(R u27 Z522 27)⟩,⟨Z1354,Z5174,Z1354,Z1354⟩,⟨(R u46 Z2136 46),Z5801,(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨Z2888,(R (R Z6832 u44 44) u108 108),Z2888,Z2888⟩⟩,⟨⟨Z688,Z3773,(R (R Z7532 u44 44) u108 108),Z688⟩,⟨(R Z1494 u85 85),Z5360,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2433 u103 103),(R Z6109 u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3073 u44 44),(R Z6941 u80 80),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩⟩,⟨⟨⟨Z113,Z3279,(R (R Z7088 u44 44) u108 108),Z113⟩,⟨Z926,(R Z4952 u22 22),Z7812,Z926⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5507 u22 22),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2642,Z6386,Z2642,Z2642⟩⟩,⟨⟨(R u1 Z411 1),Z3390,Z7264,(R u1 Z411 1)⟩,⟨Z1148,(R Z5100 u22 22),Z1148,Z1148⟩,⟨(R u102 (R u101 Z1934 101) 102),Z5713,(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6676,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z570,Z3615,(R (R (R Z7437 u44 44) u80 80) u108 108),Z570⟩,⟨(R u91 Z1379 91),Z5192,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2207,Z5853,Z2207,Z2207⟩,⟨(R u57 Z2928 57),Z6859,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z726,Z3814,Z7696,Z726⟩,⟨(R Z1524 u22 22),Z5398,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u110 110),(R Z6173 u80 80),(R (R (R Z2483 u80 80) u108 108) u110 110),(R (R (R Z2483 u80 80) u108 108) u110 110)⟩,⟨(R u57 Z3110 57),Z6987,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3188,Z7012,(R u1 Z9 1)⟩,⟨(R Z775 u80 80),Z3861,Z7746,(R Z775 u80 80)⟩,⟨Z1544,(R Z5422 u22 22),Z1544,Z1544⟩,⟨Z2553,Z6254,Z2553,Z2553⟩⟩,⟨⟨(R u72 Z172 72),Z3303,Z7147,(R u72 Z172 72)⟩,⟨(R u91 Z979 91),Z5038,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1774,Z5568,Z1774,Z1774⟩,⟨Z2663,(R (R Z6543 u44 44) u108 108),Z2663,Z2663⟩⟩,⟨⟨Z481,Z3470,(R (R (R Z7300 u44 44) u80 80) u108 108),Z481⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z5127,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5751,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2837,(R (R Z6741 u44 44) u108 108),Z2837,Z2837⟩⟩,⟨⟨(R Z640 u5 5),Z3670,(R Z7460 u80 80),(R Z640 u5 5)⟩,⟨(R u27 Z1400 27),Z5305,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u46 Z2341 46),Z5990,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u57 Z2949 57),Z6901,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3237,Z7035,(R u1 Z37 1)⟩,⟨Z830,Z3884,Z7771,Z830⟩,⟨(R u27 Z1566 27),(R Z5466 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2580,(R Z6313 u80 80),Z2580,Z2580⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3319,Z7180,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1018,Z5065,Z1018,Z1018⟩,⟨Z1824,Z5613,Z1824,Z1824⟩,⟨Z2685,Z6586,Z2685,Z2685⟩⟩,⟨⟨Z501,Z3524,Z7362,Z501⟩,⟨Z1328,Z5151,Z1328,Z1328⟩,⟨(R u57 Z2076 57),Z5780,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u24 Z2869 24),Z6776,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨Z676,Z3742,(R Z7485 u80 80),Z676⟩,⟨Z1447,Z5334,Z1447,Z1447⟩,⟨Z2401,(R Z6044 u80 80),Z2401,Z2401⟩,⟨(R u121 Z2981 121),Z6923,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3267,(R Z7068 u80 80),(R u65 Z70 65)⟩,⟨(R Z909 u22 22),Z4917,Z7793,(R Z909 u22 22)⟩,⟨(R u24 Z1614 24),(R Z5489 u22 22),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2613,Z6361,Z2613,Z2613⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3359,(R (R Z7241 u44 44) u108 108),(R (R Z352 u69 69) u103 103)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z5088 u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R Z1865 u108 108),Z5676,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u37 Z2714 37),Z6625,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3577,Z7393,(R u91 Z541 91)⟩,⟨Z1358,Z5178,Z1358,Z1358⟩,⟨Z2163,Z5815,Z2163,Z2163⟩,⟨Z2896,Z6839,Z2896,Z2896⟩⟩,⟨⟨Z702,Z3783,Z7541,Z702⟩,⟨Z1500,Z5366,Z1500,Z1500⟩,⟨(R u46 Z2438 46),Z6114,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨(R Z3077 u44 44),(R Z6945 u80 80),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3283,Z7093,(R u65 Z118 65)⟩,⟨Z930,(R Z4959 u22 22),(R (R Z7823 u44 44) u108 108),Z930⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5518,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2647,Z6494,Z2647,Z2647⟩⟩,⟨⟨Z429,Z3417,Z7271,Z429⟩,⟨(R u24 (R u21 Z1152 21) 24),Z5106,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u102 (R u101 Z1941 101) 102),Z5718,(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,⟨Z2794,Z6707,Z2794,Z2794⟩⟩,⟨⟨Z586,Z3632,(R Z7442 u80 80),Z586⟩,⟨(R u91 Z1383 91),(R Z5211 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2217 u108 108),Z5863,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2932 121),(R (R Z6867 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z731,Z3820,Z7701,Z731⟩,⟨Z1528,Z5402,Z1528,Z1528⟩,⟨(R (R (R Z2487 u80 80) u108 108) u110 110),Z6194,(R (R (R Z2487 u80 80) u108 108) u110 110),(R (R (R Z2487 u80 80) u108 108) u110 110)⟩,⟨(R u57 Z3118 57),Z6991,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3199,(R (R Z7017 u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z783,Z3866,(R (R Z7751 u44 44) u108 108),Z783⟩,⟨Z1548,(R Z5432 u22 22),Z1548,Z1548⟩,⟨Z2558,Z6264,Z2558,Z2558⟩⟩,⟨⟨Z176,Z3307,(R (R Z7153 u44 44) u108 108),Z176⟩,⟨Z989,Z5051,Z989,Z989⟩,⟨Z1789,Z5582,Z1789,Z1789⟩,⟨Z2667,Z6553,Z2667,Z2667⟩⟩,⟨⟨Z485,Z3489,Z7310,Z485⟩,⟨(R u24 (R (R Z1227 u8 8) u22 22) 24),Z5134,(R u24 (R (R Z1227 u8 8) u22 22) 24),(R u24 (R (R Z1227 u8 8) u22 22) 24)⟩,⟨(R u102 Z2048 102),Z5767,(R u102 Z2048 102),(R u102 Z2048 102)⟩,⟨(R (R Z2853 u103 103) u117 117),Z6750,(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨Z650,Z3692,(R Z7465 u80 80),Z650⟩,⟨(R u27 Z1404 27),(R Z5313 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6011,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R u57 Z2953 57),Z6907,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3247,Z7042,(R u1 Z41 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4107,Z7775,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1580 91),(R Z5471 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2585,(R Z6320 u80 80),Z2585,Z2585⟩⟩,⟨⟨(R u72 Z287 72),Z3326,(R Z7192 u80 80),(R u72 Z287 72)⟩,⟨Z1030,(R Z5073 u22 22),Z1030,Z1030⟩,⟨Z1831,Z5636,Z1831,Z1831⟩,⟨Z2691,Z6592,Z2691,Z2691⟩⟩,⟨⟨Z506,Z3547,(R (R Z7370 u44 44) u108 108),Z506⟩,⟨Z1332,Z5155,Z1332,Z1332⟩,⟨(R u121 Z2106 121),Z5785,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u24 Z2874 24),Z6796,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u46 Z680 46),Z3749,(R (R Z7515 u44 44) u108 108),(R u46 Z680 46)⟩,⟨Z1457,Z5346,Z1457,Z1457⟩,⟨Z2408,Z6072,Z2408,Z2408⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6929,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3271,(R Z7074 u80 80),(R u1 Z89 1)⟩,⟨Z914,Z4928,(R (R Z7799 u44 44) u108 108),Z914⟩,⟨(R u24 Z1623 24),(R Z5493 u22 22),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2621,Z6366,Z2621,Z2621⟩⟩,⟨⟨(R u72 Z392 72),Z3376,Z7252,(R u72 Z392 72)⟩,⟨Z1139,(R Z5092 u22 22),Z1139,Z1139⟩,⟨(R Z1870 u108 108),Z5702,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2753,(R (R Z6642 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z550 91),Z3593,(R Z7402 u80 80),(R u91 Z550 91)⟩,⟨(R u27 Z1368 27),Z5182,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2168 u110 110),Z5841,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R Z2907 u88 88),Z6845,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z718 u80 80),Z3789,(R (R Z7549 u44 44) u108 108),(R Z718 u80 80)⟩,⟨Z1506,Z5372,Z1506,Z1506⟩,⟨Z2445,Z6130,Z2445,Z2445⟩,⟨Z3096,Z6951,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3290,Z7126,(R u65 Z129 65)⟩,⟨Z934,Z4969,(R (R Z7827 u44 44) u108 108),Z934⟩,⟨(R Z1733 u38 38),Z5530,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2651,(R (R Z6506 u44 44) u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z443 65),Z3430,(R (R Z7276 u44 44) u108 108),(R u65 Z443 65)⟩,⟨(R u24 Z1158 24),Z5110,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u37 Z1961 37),Z5732,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u102 Z2798 102),(R Z6716 u80 80),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z593,Z3639,(R (R (R Z7446 u44 44) u80 80) u108 108),Z593⟩,⟨(R u91 Z1388 91),(R Z5215 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2222,Z5869,Z2222,Z2222⟩,⟨(R u121 Z2936 121),Z6876,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z739,Z3829,(R (R Z7714 u44 44) u108 108),Z739⟩,⟨Z1532,Z5406,Z1532,Z1532⟩,⟨Z2511,(R (R Z6206 u44 44) u108 108),Z2511,Z2511⟩,⟨(R u121 Z3144 121),Z6997,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3208 u110 110),(R (R Z7021 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z790,Z3875,Z7760,Z790⟩,⟨Z1552,(R Z5452 u22 22),Z1552,Z1552⟩,⟨Z2562,Z6283,Z2562,Z2562⟩⟩,⟨⟨Z181,Z3311,(R (R Z7157 u44 44) u108 108),Z181⟩,⟨(R u24 Z1000 24),Z5055,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5588,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2675,Z6562,Z2675,Z2675⟩⟩,⟨⟨Z491,Z3508,Z7344,Z491⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5138,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u102 (R u72 Z2052 72) 102),Z5772,(R u102 (R u72 Z2052 72) 102),(R u102 (R u72 Z2052 72) 102)⟩,⟨(R (R Z2858 u103 103) u117 117),Z6761,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z3703,(R (R (R Z7470 u44 44) u80 80) u108 108),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1424 91),(R Z5320 u22 22),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6019,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R u121 Z2973 121),Z6912,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3258,Z7050,(R u1 Z45 1)⟩,⟨(R u65 Z872 65),Z4659,(R (R Z7780 u44 44) u108 108),(R u65 Z872 65)⟩,⟨(R u91 Z1590 91),(R Z5475 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2589,(R (R (R Z6324 u44 44) u80 80) u108 108),Z2589,Z2589⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3341,(R Z7198 u80 80),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1037 u88 88),Z5078,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1843 u44 44),Z5653,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2696,(R (R Z6602 u44 44) u108 108),Z2696,Z2696⟩⟩,⟨⟨Z510,Z3564,Z7375,Z510⟩,⟨Z1348,Z5161,Z1348,Z1348⟩,⟨(R u46 Z2124 46),Z5796,(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨(R u24 Z2879 24),Z6803,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R u46 Z684 46),Z3757,Z7526,(R u46 Z684 46)⟩,⟨Z1470,Z5352,Z1470,Z1470⟩,⟨Z2427,(R (R Z6076 u44 44) u108 108),Z2427,Z2427⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6936 u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3275,(R Z7080 u80 80),(R u1 Z99 1)⟩,⟨Z921,Z4945,Z7808,Z921⟩,⟨Z1645,(R Z5503 u22 22),Z1645,Z1645⟩,⟨Z2630,(R (R Z6375 u44 44) u108 108),Z2630,Z2630⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3384,Z7257,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z5096 u22 22),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u37 Z1883 37),Z5709,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2774 u38 38),(R (R Z6650 u44 44) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u91 Z558 91),Z3602,(R Z7408 u80 80),(R u91 Z558 91)⟩,⟨(R u27 Z1374 27),Z5188,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2188,Z5849,Z2188,Z2188⟩,⟨(R Z2911 u88 88),Z6852,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z722 u110 110),Z3799,Z7688,(R Z722 u110 110)⟩,⟨Z1513,Z5378,Z1513,Z1513⟩,⟨Z2455,(R (R Z6141 u44 44) u108 108),Z2455,Z2455⟩,⟨(R Z3102 u108 108),Z6956,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨Z151,Z3294,Z7133,Z151⟩,⟨(R u27 Z945 27),Z5008,(R (R Z7831 u44 44) u108 108),(R u27 Z945 27)⟩,⟨(R u102 Z1749 102),Z5545,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2655,Z6525,Z2655,Z2655⟩⟩,⟨⟨Z459,Z3439,Z7289,Z459⟩,⟨(R (R Z1195 u85 85) u88 88),Z5114,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z1971 37),Z5736,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2811,(R (R Z6724 u44 44) u108 108),Z2811,Z2811⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3645,(R Z7451 u80 80),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1392 91),Z5258,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z5943,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u121 Z2941 121),Z6887,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z763,Z3837,Z7733,Z763⟩,⟨Z1536,Z5412,Z1536,Z1536⟩,⟨(R (R Z2537 u97 97) u117 117),Z6221,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3167,Z7001,Z3167,Z3167⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u46 Z3178 46),Z7008,(R u1 Z5 1)⟩,⟨Z770,Z3858,(R (R Z7741 u44 44) u108 108),Z770⟩,⟨Z1541,Z5417,Z1541,Z1541⟩,⟨Z2548,Z6238,Z2548,Z2548⟩⟩,⟨⟨(R Z164 u8 8),Z3300,Z7140,(R Z164 u8 8)⟩,⟨(R u91 Z971 91),Z5020,Z7850,(R u91 Z971 91)⟩,⟨(R Z1762 u97 97),Z5550,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2660,Z6538,Z2660,Z2660⟩⟩,⟨⟨Z478,Z3460,(R Z7297 u80 80),Z478⟩,⟨(R u24 Z1208 24),Z5123,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2017,Z5748,Z2017,Z2017⟩,⟨Z2828,(R Z6733 u80 80),Z2828,Z2828⟩⟩,⟨⟨Z621,Z3663,(R Z7457 u80 80),Z621⟩,⟨(R u27 Z1397 27),Z5278,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 Z2332 46),Z5973,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨Z2946,Z6896,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3233,Z7032,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R Z801 u8 8),Z3881,Z7766,(R Z801 u8 8)⟩,⟨(R u27 Z1560 27),(R Z5461 u22 22),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2574,(R Z6306 u80 80),Z2574,Z2574⟩⟩,⟨⟨Z191,Z3316,Z7172,Z191⟩,⟨(R u24 Z1007 24),Z5061,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1819,Z5604,Z1819,Z1819⟩,⟨Z2682,(R (R Z6576 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨Z498,Z3519,Z7358,Z498⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5145,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u57 Z2067 57),Z5777,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2865,Z6771,Z2865,Z2865⟩⟩,⟨⟨Z673,Z3721,(R Z7480 u80 80),Z673⟩,⟨(R u91 Z1429 91),(R Z5326 u22 22),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2392,Z6038,Z2392,Z2392⟩,⟨(R u121 Z2978 121),(R Z6917 u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3264,Z7060,(R u65 Z66 65)⟩,⟨(R Z905 u22 22),Z4910,Z7790,(R Z905 u22 22)⟩,⟨(R u91 Z1598 91),(R Z5481 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2597,(R Z6343 u80 80),Z2597,Z2597⟩⟩,⟨⟨(R u72 Z331 72),Z3353,Z7212,(R u72 Z331 72)⟩,⟨(R u21 Z1057 21),Z5084,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1854,Z5670,Z1854,Z1854⟩,⟨(R u37 Z2706 37),Z6614,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u27 Z528 27),Z3572,(R (R Z7381 u44 44) u108 108),(R u27 Z528 27)⟩,⟨Z1355,Z5175,Z1355,Z1355⟩,⟨Z2137,Z5805,Z2137,Z2137⟩,⟨Z2890,Z6834,Z2890,Z2890⟩⟩,⟨⟨(R u46 Z689 46),Z3775,Z7536,(R u46 Z689 46)⟩,⟨(R Z1495 u85 85),Z5361,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2434 u103 103) u109 109),(R Z6110 u80 80),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨Z3074,(R Z6942 u80 80),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3280,Z7090,(R u65 Z115 65)⟩,⟨Z927,(R Z4955 u22 22),Z7815,Z927⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5508 u22 22),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2644,Z6390,Z2644,Z2644⟩⟩,⟨⟨(R u1 Z415 1),Z3403,(R (R Z7265 u44 44) u108 108),(R u1 Z415 1)⟩,⟨(R u24 (R u21 Z1149 21) 24),(R Z5101 u22 22),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u102 (R u101 Z1935 101) 102),Z5714,(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,⟨(R u102 Z2791 102),Z6693,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z576,Z3616,(R Z7439 u80 80),Z576⟩,⟨(R u91 Z1380 91),Z5197,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2209,Z5854,Z2209,Z2209⟩,⟨(R u57 Z2929 57),(R (R Z6864 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z727,Z3816,Z7697,Z727⟩,⟨(R Z1525 u22 22),Z5399,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u110 110),(R Z6176 u80 80),(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R (R Z2484 u80 80) u108 108) u110 110)⟩,⟨(R u57 Z3111 57),Z6988,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3193,Z7013,(R u1 Z10 1)⟩,⟨Z778,Z3862,Z7747,Z778⟩,⟨Z1545,(R Z5424 u22 22),Z1545,Z1545⟩,⟨Z2554,Z6257,Z2554,Z2554⟩⟩,⟨⟨(R u72 Z173 72),Z3304,Z7149,(R u72 Z173 72)⟩,⟨(R u91 Z980 91),Z5039,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1786,Z5569,Z1786,Z1786⟩,⟨Z2664,(R (R Z6544 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨Z482,Z3472,(R Z7303 u80 80),Z482⟩,⟨(R u24 (R (R Z1224 u8 8) u22 22) 24),Z5128,(R u24 (R (R Z1224 u8 8) u22 22) 24),(R u24 (R (R Z1224 u8 8) u22 22) 24)⟩,⟨(R (R Z2034 u8 8) u38 38),Z5752,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2839,Z6745,Z2839,Z2839⟩⟩,⟨⟨(R Z642 u5 5),Z3689,(R (R (R Z7461 u44 44) u80 80) u108 108),(R Z642 u5 5)⟩,⟨(R u27 Z1401 27),Z5308,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 Z2342 46),Z5997,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R u57 Z2950 57),(R Z6902 u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3239,Z7037,(R u1 Z38 1)⟩,⟨(R u1 Z833 1),Z3885,Z7772,(R u1 Z833 1)⟩,⟨(R u27 Z1570 27),(R Z5467 u22 22),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2581,(R Z6314 u80 80),Z2581,Z2581⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3321,(R (R Z7181 u44 44) u108 108),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1019,Z5066,Z1019,Z1019⟩,⟨Z1825,Z5615,Z1825,Z1825⟩,⟨Z2686,Z6589,Z2686,Z2686⟩⟩,⟨⟨Z502,Z3525,(R (R Z7363 u44 44) u108 108),Z502⟩,⟨Z1329,Z5152,Z1329,Z1329⟩,⟨Z2086,Z5782,Z2086,Z2086⟩,⟨Z2871,(R Z6784 u80 80),Z2871,Z2871⟩⟩,⟨⟨Z677,Z3743,(R Z7486 u80 80),Z677⟩,⟨(R u21 Z1449 21),Z5338,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2403,Z6046,Z2403,Z2403⟩,⟨(R u121 Z2982 121),Z6924,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3268,(R Z7071 u80 80),(R u65 Z71 65)⟩,⟨Z910,(R Z4922 u22 22),Z7794,Z910⟩,⟨(R u24 Z1620 24),(R Z5490 u22 22),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2616,Z6362,Z2616,Z2616⟩⟩,⟨⟨(R u72 Z380 72),Z3372,Z7248,(R u72 Z380 72)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z5089 u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R Z1866 u108 108),Z5678,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6638 u44 44) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3579,Z7394,(R u91 Z544 91)⟩,⟨(R u27 Z1362 27),Z5179,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R Z2164 u108 108) u110 110),Z5816,(R (R Z2164 u108 108) u110 110),(R (R Z2164 u108 108) u110 110)⟩,⟨Z2897,Z6840,Z2897,Z2897⟩⟩,⟨⟨Z703,Z3784,Z7543,Z703⟩,⟨Z1501,Z5369,Z1501,Z1501⟩,⟨(R u46 Z2439 46),Z6115,(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3089,Z6948,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3284,Z7094,(R u65 Z125 65)⟩,⟨Z931,(R Z4962 u22 22),(R (R Z7824 u44 44) u108 108),Z931⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5519,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2648,Z6495,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z434 65),Z3418,(R (R Z7273 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R u24 Z1154 24),Z5107,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R u102 Z1957 102) u110 110),Z5721,(R (R u102 Z1957 102) u110 110),(R (R u102 Z1957 102) u110 110)⟩,⟨(R u102 Z2795 102),Z6710,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z588 u44 44),Z3633,(R Z7443 u80 80),(R Z588 u44 44)⟩,⟨(R u91 Z1384 91),(R Z5212 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2219 u108 108),Z5864,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2933 121),(R (R Z6868 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z732,Z3823,Z7702,Z732⟩,⟨Z1529,Z5403,Z1529,Z1529⟩,⟨Z2488,Z6195,Z2488,Z2488⟩,⟨(R u57 Z3123 57),Z6992,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3202,(R (R Z7018 u44 44) u108 108),(R u1 Z17 1)⟩,⟨Z784,Z3868,(R (R Z7752 u44 44) u108 108),Z784⟩,⟨Z1549,(R Z5441 u22 22),Z1549,Z1549⟩,⟨Z2559,(R (R Z6265 u44 44) u108 108),Z2559,Z2559⟩⟩,⟨⟨(R u72 Z178 72),Z3308,(R (R Z7154 u44 44) u108 108),(R u72 Z178 72)⟩,⟨(R u24 Z990 24),Z5052,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1799,Z5584,Z1799,Z1799⟩,⟨Z2669,Z6554,Z2669,Z2669⟩⟩,⟨⟨Z486,Z3491,(R (R Z7313 u44 44) u108 108),Z486⟩,⟨Z1254,Z5135,Z1254,Z1254⟩,⟨(R u102 Z2049 102),Z5769,(R u102 Z2049 102),(R u102 Z2049 102)⟩,⟨(R (R Z2855 u103 103) u117 117),Z6755,(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨Z656,Z3694,(R Z7466 u80 80),Z656⟩,⟨(R u91 Z1421 91),(R Z5316 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 (R Z2351 u38 38) 46),Z6014,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨(R u57 Z2954 57),Z6908,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3251,Z7043,(R u1 Z42 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4127,(R (R Z7777 u44 44) u108 108),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1584 91),(R Z5472 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2586,(R (R (R Z6321 u44 44) u80 80) u108 108),Z2586,Z2586⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z3337,(R Z7193 u80 80),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1031,Z5074,Z1031,Z1031⟩,⟨Z1834,Z5639,Z1834,Z1834⟩,⟨Z2693,Z6596,Z2693,Z2693⟩⟩,⟨⟨Z507,Z3550,Z7372,Z507⟩,⟨Z1344,Z5156,Z1344,Z1344⟩,⟨(R (R Z2112 u97 97) u109 109),Z5786,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u24 Z2875 24),Z6797,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u46 Z681 46),Z3750,Z7522,(R u46 Z681 46)⟩,⟨(R u21 Z1461 21),Z5348,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2414,(R (R Z6073 u44 44) u108 108),Z2414,Z2414⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6931,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3272,(R (R (R Z7075 u44 44) u80 80) u108 108),(R u1 Z90 1)⟩,⟨Z916,Z4930,(R (R Z7800 u44 44) u108 108),Z916⟩,⟨(R u24 Z1626 24),(R Z5494 u22 22),(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2623,Z6369,Z2623,Z2623⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3378,Z7253,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1140,(R Z5093 u22 22),Z1140,Z1140⟩,⟨(R u37 Z1879 37),Z5703,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2755,(R (R Z6643 u44 44) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u91 Z554 91),Z3596,(R Z7403 u80 80),(R u91 Z554 91)⟩,⟨(R u27 Z1369 27),Z5183,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R (R Z2169 u108 108) u110 110),Z5843,(R (R Z2169 u108 108) u110 110),(R (R Z2169 u108 108) u110 110)⟩,⟨(R Z2908 u88 88),Z6846,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z3791,(R (R Z7550 u44 44) u108 108),(R (R Z719 u80 80) u110 110)⟩,⟨Z1507,Z5375,Z1507,Z1507⟩,⟨(R u46 Z2449 46),Z6131,(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨(R Z3099 u108 108),(R (R Z6952 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3291,Z7128,(R u65 Z130 65)⟩,⟨Z935,Z5002,(R (R Z7828 u44 44) u108 108),Z935⟩,⟨(R Z1734 u38 38),Z5532,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2652,(R (R Z6507 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z447 65),Z3432,(R (R Z7277 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R u21 Z1164 21),Z5111,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1962 37),Z5733,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u102 Z2799 102),Z6720,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z605,Z3641,(R Z7448 u80 80),Z605⟩,⟨(R u91 Z1389 91),(R Z5220 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z5870,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u121 Z2937 121),Z6878,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z745,Z3830,(R (R Z7715 u44 44) u108 108),Z745⟩,⟨Z1533,Z5408,Z1533,Z1533⟩,⟨(R u121 Z2516 121),(R (R Z6207 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R (R Z3155 u109 109) u117 117),Z6998,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3209 u110 110),Z7027,(R u65 Z22 65)⟩,⟨Z793,Z3876,Z7761,Z793⟩,⟨Z1553,(R Z5454 u22 22),Z1553,Z1553⟩,⟨Z2563,Z6285,Z2563,Z2563⟩⟩,⟨⟨(R u72 Z184 72),Z3312,Z7167,(R u72 Z184 72)⟩,⟨(R u24 Z1001 24),Z5056,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5591,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2676,Z6566,Z2676,Z2676⟩⟩,⟨⟨Z492,Z3509,(R (R Z7346 u44 44) u108 108),Z492⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5139,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u102 (R u72 Z2053 72) 102),Z5773,(R u102 (R u72 Z2053 72) 102),(R u102 (R u72 Z2053 72) 102)⟩,⟨Z2859,Z6765,Z2859,Z2859⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z3706,(R (R (R Z7471 u44 44) u80 80) u108 108),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1425 91),(R Z5321 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2382,Z6033,Z2382,Z2382⟩,⟨(R u121 Z2974 121),Z6913,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3259,Z7051,(R u65 Z62 65)⟩,⟨(R Z878 u85 85),Z4904,(R (R Z7781 u44 44) u108 108),(R Z878 u85 85)⟩,⟨(R u91 Z1591 91),(R Z5477 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2590,(R Z6329 u80 80),Z2590,Z2590⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3343,(R Z7199 u80 80),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1038 u88 88),Z5079,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1847,Z5656,Z1847,Z1847⟩,⟨Z2697,(R (R Z6603 u44 44) u108 108),Z2697,Z2697⟩⟩,⟨⟨Z511,Z3566,Z7376,Z511⟩,⟨Z1350,Z5165,Z1350,Z1350⟩,⟨Z2126,Z5798,Z2126,Z2126⟩,⟨Z2880,Z6804,Z2880,Z2880⟩⟩,⟨⟨Z685,Z3762,Z7528,Z685⟩,⟨Z1476,Z5353,Z1476,Z1476⟩,⟨(R (R Z2429 u103 103) u109 109),Z6086,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6937 u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3276,(R Z7081 u80 80),(R u1 Z100 1)⟩,⟨Z922,Z4948,Z7809,Z922⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5504 u22 22),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2632,(R (R Z6376 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z3385,(R (R Z7258 u44 44) u108 108),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5097 u22 22),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u37 Z1885 37),Z5710,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6651 u44 44) u108 108),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z560,Z3603,(R Z7409 u80 80),Z560⟩,⟨(R u27 Z1376 27),Z5189,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R Z2193 u44 44),Z5850,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2914 57),Z6853,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z3810,(R (R Z7690 u44 44) u108 108),(R (R Z723 u80 80) u110 110)⟩,⟨Z1516,Z5379,Z1516,Z1516⟩,⟨(R Z2460 u44 44),Z6154,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨(R Z3103 u108 108),Z6982,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨Z157,Z3295,Z7134,Z157⟩,⟨(R u27 Z954 27),Z5010,(R (R Z7832 u44 44) u108 108),(R u27 Z954 27)⟩,⟨(R u102 Z1750 102),Z5546,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2656,Z6533,Z2656,Z2656⟩⟩,⟨⟨Z463,Z3441,Z7290,Z463⟩,⟨(R (R Z1196 u85 85) u88 88),Z5115,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u37 Z1972 37),Z5737,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2813,Z6726,Z2813,Z2813⟩⟩,⟨⟨(R Z615 u108 108),Z3652,(R Z7452 u80 80),(R Z615 u108 108)⟩,⟨(R u91 Z1393 91),Z5261,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2287 37),Z5965,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2942 121),Z6891,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z764,Z3839,(R (R Z7734 u44 44) u108 108),Z764⟩,⟨Z1537,Z5413,Z1537,Z1537⟩,⟨Z2541,Z6223,Z2541,Z2541⟩,⟨(R u46 Z3172 46),(R (R Z7002 u44 44) u108 108),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3180,(R (R Z7009 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R Z771 u80 80),Z3859,Z7743,(R Z771 u80 80)⟩,⟨Z1542,(R Z5420 u22 22),Z1542,Z1542⟩,⟨Z2551,Z6249,Z2551,Z2551⟩⟩,⟨⟨(R Z166 u8 8),Z3301,Z7142,(R Z166 u8 8)⟩,⟨(R u91 Z973 91),Z5022,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1765,Z5552,Z1765,Z1765⟩,⟨Z2661,(R (R Z6541 u44 44) u108 108),Z2661,Z2661⟩⟩,⟨⟨Z479,Z3463,(R Z7298 u80 80),Z479⟩,⟨(R u24 Z1210 24),Z5124,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2019,Z5749,Z2019,Z2019⟩,⟨Z2829,Z6734,Z2829,Z2829⟩⟩,⟨⟨Z630,Z3666,(R Z7458 u80 80),Z630⟩,⟨(R u27 Z1398 27),Z5283,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 Z2335 46),Z5974,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R u57 Z2947 57),Z6897,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨Z35,Z3234,Z7033,Z35⟩,⟨(R Z802 u8 8),Z3882,Z7767,(R Z802 u8 8)⟩,⟨(R u27 Z1564 27),(R Z5462 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2577,(R Z6309 u80 80),Z2577,Z2577⟩⟩,⟨⟨Z247,Z3317,Z7177,Z247⟩,⟨(R u24 Z1008 24),Z5062,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1821,Z5606,Z1821,Z1821⟩,⟨Z2683,Z6581,Z2683,Z2683⟩⟩,⟨⟨Z499,Z3521,Z7359,Z499⟩,⟨Z1307,Z5146,Z1307,Z1307⟩,⟨(R u57 Z2070 57),Z5778,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u24 Z2866 24),(R (R Z6772 u44 44) u108 108),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z674,Z3722,(R Z7483 u80 80),Z674⟩,⟨(R u91 Z1430 91),Z5330,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2394,Z6040,Z2394,Z2394⟩,⟨(R u121 Z2979 121),Z6921,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3265,(R (R Z7061 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R Z906 u22 22),Z4912,Z7791,(R Z906 u22 22)⟩,⟨Z1606,(R Z5487 u22 22),Z1606,Z1606⟩,⟨Z2600,(R Z6345 u80 80),Z2600,Z2600⟩⟩,⟨⟨(R u72 Z332 72),Z3355,Z7238,(R u72 Z332 72)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5085,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z1860,Z5671,Z1860,Z1860⟩,⟨(R u37 Z2708 37),Z6620,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3574,(R (R Z7382 u44 44) u108 108),(R u27 Z531 27)⟩,⟨Z1356,Z5176,Z1356,Z1356⟩,⟨(R Z2141 u44 44),Z5812,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2891,Z6835,Z2891,Z2891⟩⟩,⟨⟨(R u46 Z690 46),Z3776,Z7538,(R u46 Z690 46)⟩,⟨Z1496,Z5363,Z1496,Z1496⟩,⟨Z2435,(R Z6111 u80 80),Z2435,Z2435⟩,⟨(R Z3075 u44 44),(R Z6943 u80 80),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3281,Z7091,(R u65 Z116 65)⟩,⟨Z928,(R Z4956 u22 22),Z7816,Z928⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5509,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2645,Z6393,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z417 1),Z3413,Z7267,(R u1 Z417 1)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z5104,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u102 (R u101 Z1937 101) 102),Z5715,(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,⟨Z2792,Z6698,Z2792,Z2792⟩⟩,⟨⟨Z577,Z3619,(R Z7440 u80 80),Z577⟩,⟨(R u91 Z1381 91),Z5198,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2211,Z5857,Z2211,Z2211⟩,⟨(R u121 Z2930 121),(R (R Z6865 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z728,Z3817,(R (R Z7698 u44 44) u108 108),Z728⟩,⟨(R Z1526 u22 22),Z5400,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6190,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨(R u57 Z3112 57),Z6989,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3195,Z7014,(R u1 Z11 1)⟩,⟨Z780,Z3863,(R (R Z7749 u44 44) u108 108),Z780⟩,⟨Z1546,(R Z5427 u22 22),Z1546,Z1546⟩,⟨Z2555,Z6261,Z2555,Z2555⟩⟩,⟨⟨(R u72 Z174 72),Z3305,Z7150,(R u72 Z174 72)⟩,⟨(R u91 Z982 91),Z5040,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1787,Z5570,Z1787,Z1787⟩,⟨Z2665,Z6549,Z2665,Z2665⟩⟩,⟨⟨Z483,Z3473,(R Z7304 u80 80),Z483⟩,⟨(R u24 (R (R Z1225 u8 8) u22 22) 24),Z5131,(R u24 (R (R Z1225 u8 8) u22 22) 24),(R u24 (R (R Z1225 u8 8) u22 22) 24)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5755,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2841,Z6746,Z2841,Z2841⟩⟩,⟨⟨(R Z643 u5 5),Z3690,(R Z7463 u80 80),(R Z643 u5 5)⟩,⟨(R u27 Z1402 27),Z5309,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 Z2345 46),Z5999,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u57 Z2951 57),Z6903,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3245,(R Z7038 u80 80),(R u1 Z39 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z3890,Z7773,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1571 27),(R Z5469 u22 22),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2582,(R Z6317 u80 80),Z2582,Z2582⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3322,Z7187,(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1025,Z5070,Z1025,Z1025⟩,⟨Z1828,Z5616,Z1828,Z1828⟩,⟨Z2687,Z6590,Z2687,Z2687⟩⟩,⟨⟨Z504,Z3545,Z7367,Z504⟩,⟨Z1330,Z5153,Z1330,Z1330⟩,⟨(R u121 Z2093 121),Z5783,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u24 Z2872 24),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u46 Z678 46),Z3746,(R Z7487 u80 80),(R u46 Z678 46)⟩,⟨Z1450,Z5340,Z1450,Z1450⟩,⟨Z2404,Z6062,Z2404,Z2404⟩,⟨Z2998,(R (R Z6925 u44 44) u108 108),Z2998,Z2998⟩⟩⟩,⟨⟨⟨Z87,Z3269,(R Z7072 u80 80),Z87⟩,⟨Z911,Z4926,Z7795,Z911⟩,⟨(R u24 Z1621 24),(R Z5491 u22 22),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2618,Z6363,Z2618,Z2618⟩⟩,⟨⟨(R u72 Z383 72),Z3373,Z7249,(R u72 Z383 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z5090 u22 22),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1867,Z5691,Z1867,Z1867⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6639 u44 44) u108 108),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u91 Z546 91),Z3589,Z7395,(R u91 Z546 91)⟩,⟨(R u27 Z1365 27),Z5180,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2165 u108 108) u110 110),Z5819,(R (R Z2165 u108 108) u110 110),(R (R Z2165 u108 108) u110 110)⟩,⟨Z2899,(R (R Z6841 u44 44) u108 108),Z2899,Z2899⟩⟩,⟨⟨Z705,Z3786,(R (R Z7547 u44 44) u108 108),Z705⟩,⟨Z1503,Z5370,Z1503,Z1503⟩,⟨Z2443,Z6116,Z2443,Z2443⟩,⟨Z3091,Z6949,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3288,Z7118,(R u65 Z126 65)⟩,⟨Z932,(R Z4963 u22 22),(R (R Z7825 u44 44) u108 108),Z932⟩,⟨Z1712,Z5522,Z1712,Z1712⟩,⟨Z2649,Z6498,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z437 65),Z3420,(R (R Z7274 u44 44) u108 108),(R u65 Z437 65)⟩,⟨(R u24 Z1155 24),Z5108,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u37 Z1959 37),Z5723,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u102 Z2796 102),Z6714,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z589 u44 44),Z3635,(R Z7444 u80 80),(R Z589 u44 44)⟩,⟨(R u91 Z1385 91),(R Z5213 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2220 u108 108),Z5865,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2934 121),Z6874,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z733,Z3824,(R (R Z7705 u44 44) u108 108),Z733⟩,⟨Z1530,Z5404,Z1530,Z1530⟩,⟨(R u57 Z2490 57),Z6201,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u121 Z3132 121),(R (R Z6994 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3205 u110 110),(R (R Z7019 u44 44) u108 108),(R (R u1 Z18 1) u5 5)⟩,⟨Z787,Z3873,(R (R Z7753 u44 44) u108 108),Z787⟩,⟨Z1550,(R Z5443 u22 22),Z1550,Z1550⟩,⟨Z2560,Z6277,Z2560,Z2560⟩⟩,⟨⟨(R u72 Z179 72),Z3309,(R (R Z7155 u44 44) u108 108),(R u72 Z179 72)⟩,⟨(R u24 Z995 24),Z5053,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1801,Z5586,Z1801,Z1801⟩,⟨Z2672,Z6555,Z2672,Z2672⟩⟩,⟨⟨Z488,Z3495,Z7317,Z488⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5136,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u102 (R u72 Z2050 72) 102),Z5770,(R u102 (R u72 Z2050 72) 102),(R u102 (R u72 Z2050 72) 102)⟩,⟨(R (R Z2856 u103 103) u117 117),(R (R Z6757 u44 44) u108 108),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨(R Z665 u69 69),Z3696,(R Z7467 u80 80),(R Z665 u69 69)⟩,⟨(R u91 Z1422 91),(R Z5317 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6016,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R u57 Z2955 57),Z6909,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3252,Z7045,(R u1 Z43 1)⟩,⟨(R u65 Z859 65),(R Z4131 u22 22),(R (R Z7778 u44 44) u108 108),(R u65 Z859 65)⟩,⟨(R u91 Z1585 91),(R Z5473 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2587,(R (R (R Z6322 u44 44) u80 80) u108 108),Z2587,Z2587⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z3339,(R Z7194 u80 80),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1035,Z5076,Z1035,Z1035⟩,⟨Z1837,Z5643,Z1837,Z1837⟩,⟨Z2694,Z6598,Z2694,Z2694⟩⟩,⟨⟨Z508,Z3551,Z7373,Z508⟩,⟨Z1345,Z5158,Z1345,Z1345⟩,⟨Z2117,Z5787,Z2117,Z2117⟩,⟨(R u24 Z2877 24),(R (R Z6799 u44 44) u108 108),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z682,Z3752,Z7523,Z682⟩,⟨Z1463,Z5349,Z1463,Z1463⟩,⟨Z2415,(R (R Z6074 u44 44) u108 108),Z2415,Z2415⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6932 u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3273,(R Z7078 u80 80),(R u1 Z91 1)⟩,⟨Z918,(R Z4937 u22 22),(R (R Z7801 u44 44) u108 108),Z918⟩,⟨Z1629,(R Z5496 u22 22),Z1629,Z1629⟩,⟨Z2626,(R (R Z6373 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3380,Z7254,(R (R u72 Z402 72) u88 88)⟩,⟨Z1141,(R Z5094 u22 22),Z1141,Z1141⟩,⟨(R u37 Z1880 37),Z5704,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2758,(R (R Z6646 u44 44) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u91 Z555 91),Z3598,(R (R (R Z7404 u44 44) u80 80) u108 108),(R u91 Z555 91)⟩,⟨(R u27 Z1371 27),Z5184,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2170,Z5847,Z2170,Z2170⟩,⟨(R Z2909 u88 88),Z6848,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z3792,(R (R Z7551 u44 44) u108 108),(R (R Z720 u80 80) u110 110)⟩,⟨Z1510,Z5376,Z1510,Z1510⟩,⟨(R u46 Z2450 46),Z6132,(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨Z3100,Z6954,Z3100,Z3100⟩⟩⟩,⟨⟨⟨Z141,Z3292,(R (R Z7130 u44 44) u108 108),Z141⟩,⟨Z936,Z5003,(R (R Z7829 u44 44) u108 108),Z936⟩,⟨(R Z1735 u38 38),Z5540,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2653,(R (R Z6508 u44 44) u108 108),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z450 65),Z3433,Z7287,(R u65 Z450 65)⟩,⟨Z1193,Z5112,Z1193,Z1193⟩,⟨(R u37 Z1969 37),Z5734,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2801 u117 117),Z6721,(R Z2801 u117 117),(R Z2801 u117 117)⟩⟩,⟨⟨(R Z612 u80 80),Z3642,(R Z7449 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1390 91),(R Z5221 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z5871,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R u121 Z2939 121),Z6881,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z750,Z3833,(R (R Z7716 u44 44) u108 108),Z750⟩,⟨Z1534,Z5409,Z1534,Z1534⟩,⟨(R u121 Z2523 121),(R (R Z6208 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3158,Z6999,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3210 u110 110),Z7028,(R u65 Z25 65)⟩,⟨Z796,Z3877,Z7763,Z796⟩,⟨(R u27 Z1554 27),(R Z5457 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2565,(R Z6293 u80 80),Z2565,Z2565⟩⟩,⟨⟨(R u72 Z185 72),Z3313,Z7168,(R u72 Z185 72)⟩,⟨(R u24 Z1002 24),Z5057,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1815 u97 97),Z5598,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2677,Z6570,Z2677,Z2677⟩⟩,⟨⟨Z495,Z3512,Z7349,Z495⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5141,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u72 Z2055 72),Z5774,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2861,Z6768,Z2861,Z2861⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z3713,(R (R (R Z7472 u44 44) u80 80) u108 108),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1426 91),(R Z5323 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2385,Z6034,Z2385,Z2385⟩,⟨(R u121 Z2975 121),Z6914,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3260,Z7052,(R u65 Z63 65)⟩,⟨Z883,Z4905,Z7787,Z883⟩,⟨(R u91 Z1592 91),(R Z5478 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2592,(R Z6333 u80 80),Z2592,Z2592⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3349,(R Z7200 u80 80),(R (R Z323 u5 5) u8 8)⟩,⟨Z1039,Z5081,Z1039,Z1039⟩,⟨Z1848,Z5657,Z1848,Z1848⟩,⟨Z2698,(R (R Z6604 u44 44) u108 108),Z2698,Z2698⟩⟩,⟨⟨Z512,Z3568,(R (R Z7378 u44 44) u108 108),Z512⟩,⟨Z1351,Z5171,Z1351,Z1351⟩,⟨(R u46 Z2134 46),Z5799,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨Z2886,Z6829,Z2886,Z2886⟩⟩,⟨⟨(R u46 Z686 46),Z3763,Z7530,(R u46 Z686 46)⟩,⟨Z1477,Z5357,Z1477,Z1477⟩,⟨(R (R Z2430 u103 103) u109 109),Z6092,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6938 u80 80),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3277,Z7084,(R u1 Z101 1)⟩,⟨Z924,Z4949,Z7810,Z924⟩,⟨(R Z1654 u88 88),(R Z5505 u22 22),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2633,Z6381,Z2633,Z2633⟩⟩,⟨⟨Z406,Z3386,Z7261,Z406⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z5098 u22 22),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5711,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6673,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z565,Z3613,(R Z7434 u80 80),Z565⟩,⟨(R u27 Z1377 27),Z5190,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2194 u44 44),Z5851,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2918 57),(R (R Z6856 u44 44) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z724,Z3811,Z7693,Z724⟩,⟨Z1519,Z5380,Z1519,Z1519⟩,⟨Z2469,Z6158,Z2469,Z2469⟩,⟨Z3105,Z6983,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z161,Z3297,Z7135,Z161⟩,⟨(R u91 Z964 91),Z5011,Z7843,(R u91 Z964 91)⟩,⟨Z1752,Z5547,Z1752,Z1752⟩,⟨Z2657,Z6534,Z2657,Z2657⟩⟩,⟨⟨Z471,Z3443,Z7291,Z471⟩,⟨(R (R Z1197 u85 85) u88 88),Z5116,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u37 Z1973 37),Z5739,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2815,Z6727,Z2815,Z2815⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3653,(R Z7453 u80 80),(R (R Z616 u80 80) u108 108)⟩,⟨Z1394,Z5270,Z1394,Z1394⟩,⟨(R u37 Z2290 37),Z5966,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2943 121),Z6892,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z765,Z3840,Z7737,Z765⟩,⟨Z1538,Z5414,Z1538,Z1538⟩,⟨Z2542,(R Z6233 u80 80),Z2542,Z2542⟩,⟨Z3173,Z7004,Z3173,Z3173⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3186,Z7011,(R u1 Z7 1)⟩,⟨(R Z773 u80 80),Z3860,Z7744,(R Z773 u80 80)⟩,⟨Z1543,(R Z5421 u22 22),Z1543,Z1543⟩,⟨Z2552,Z6250,Z2552,Z2552⟩⟩,⟨⟨(R Z167 u8 8),Z3302,(R (R Z7145 u44 44) u108 108),(R Z167 u8 8)⟩,⟨(R u91 Z977 91),Z5025,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1770,Z5555,Z1770,Z1770⟩,⟨Z2662,(R (R Z6542 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨Z480,Z3465,(R Z7299 u80 80),Z480⟩,⟨(R u24 Z1219 24),Z5125,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z2032 u38 38),Z5750,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2830,Z6737,Z2830,Z2830⟩⟩,⟨⟨(R Z639 u5 5),Z3668,(R Z7459 u80 80),(R Z639 u5 5)⟩,⟨(R u27 Z1399 27),Z5294,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 Z2339 46),Z5986,(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨(R u57 Z2948 57),Z6898,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3236,Z7034,(R u1 Z36 1)⟩,⟨(R Z803 u8 8),Z3883,(R (R Z7769 u44 44) u108 108),(R Z803 u8 8)⟩,⟨(R u27 Z1565 27),(R Z5463 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2579,(R Z6310 u80 80),Z2579,Z2579⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3318,Z7178,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1013,Z5063,Z1013,Z1013⟩,⟨Z1822,Z5610,Z1822,Z1822⟩,⟨Z2684,Z6582,Z2684,Z2684⟩⟩,⟨⟨Z500,Z3522,Z7360,Z500⟩,⟨Z1324,Z5147,Z1324,Z1324⟩,⟨(R u57 Z2074 57),Z5779,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u24 Z2868 24),Z6774,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R u46 Z675 46),Z3724,(R Z7484 u80 80),(R u46 Z675 46)⟩,⟨Z1446,Z5333,Z1446,Z1446⟩,⟨Z2398,(R Z6043 u80 80),Z2398,Z2398⟩,⟨(R u121 Z2980 121),Z6922,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3266,Z7065,(R u65 Z69 65)⟩,⟨(R Z908 u22 22),Z4914,Z7792,(R Z908 u22 22)⟩,⟨(R u24 Z1608 24),(R Z5488 u22 22),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2604,Z6358,Z2604,Z2604⟩⟩,⟨⟨(R u72 Z334 72),Z3357,Z7239,(R u72 Z334 72)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z5087,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z1863,Z5673,Z1863,Z1863⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6621,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z534,Z3575,Z7392,Z534⟩,⟨Z1357,Z5177,Z1357,Z1357⟩,⟨Z2152,Z5813,Z2152,Z2152⟩,⟨Z2893,Z6838,Z2893,Z2893⟩⟩,⟨⟨(R u46 Z691 46),Z3780,(R (R Z7539 u44 44) u108 108),(R u46 Z691 46)⟩,⟨(R Z1499 u85 85),Z5364,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u46 Z2437 46),Z6113,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨(R Z3076 u44 44),(R Z6944 u80 80),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3282,Z7092,(R u65 Z117 65)⟩,⟨Z929,(R Z4957 u22 22),Z7817,Z929⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5511,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2646,Z6493,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z424 1),Z3415,Z7268,(R u1 Z424 1)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5105,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u102 (R u101 Z1938 101) 102),Z5716,(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,⟨(R u102 Z2793 102),Z6705,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z582,Z3620,(R Z7441 u80 80),Z582⟩,⟨(R u91 Z1382 91),Z5201,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2214,Z5858,Z2214,Z2214⟩,⟨(R u121 Z2931 121),(R (R Z6866 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z729,Z3818,Z7700,Z729⟩,⟨Z1527,Z5401,Z1527,Z1527⟩,⟨(R (R Z2486 u80 80) u108 108),Z6193,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨(R u57 Z3117 57),Z6990,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3197,Z7015,(R u1 Z15 1)⟩,⟨Z781,Z3864,(R (R Z7750 u44 44) u108 108),Z781⟩,⟨Z1547,(R Z5431 u22 22),Z1547,Z1547⟩,⟨Z2557,Z6263,Z2557,Z2557⟩⟩,⟨⟨Z175,Z3306,Z7151,Z175⟩,⟨Z985,Z5041,Z985,Z985⟩,⟨Z1788,Z5579,Z1788,Z1788⟩,⟨Z2666,Z6550,Z2666,Z2666⟩⟩,⟨⟨Z484,Z3475,(R Z7306 u80 80),Z484⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5132,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R (R Z2037 u8 8) u38 38),Z5760,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2850,Z6748,Z2850,Z2850⟩⟩,⟨⟨Z647,Z3691,(R Z7464 u80 80),Z647⟩,⟨(R u27 Z1403 27),Z5312,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 Z2348 46),Z6009,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R u57 Z2952 57),Z6906,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3246,Z7039,(R u1 Z40 1)⟩,⟨(R u1 Z840 1),Z3891,Z7774,(R u1 Z840 1)⟩,⟨(R u27 Z1572 27),(R Z5470 u22 22),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2583,(R Z6318 u80 80),Z2583,Z2583⟩⟩,⟨⟨(R u72 Z285 72),Z3325,(R Z7191 u80 80),(R u72 Z285 72)⟩,⟨Z1029,Z5072,Z1029,Z1029⟩,⟨Z1830,Z5634,Z1830,Z1830⟩,⟨Z2688,Z6591,Z2688,Z2688⟩⟩,⟨⟨Z505,Z3546,Z7369,Z505⟩,⟨Z1331,Z5154,Z1331,Z1331⟩,⟨(R u121 Z2100 121),Z5784,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2873,(R Z6790 u80 80),Z2873,Z2873⟩⟩,⟨⟨Z679,Z3747,(R Z7488 u80 80),Z679⟩,⟨(R u21 Z1455 21),Z5341,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2406,Z6066,Z2406,Z2406⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6928,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨Z88,Z3270,(R Z7073 u80 80),Z88⟩,⟨Z913,Z4927,(R (R Z7798 u44 44) u108 108),Z913⟩,⟨Z1622,(R Z5492 u22 22),Z1622,Z1622⟩,⟨Z2620,Z6365,Z2620,Z2620⟩⟩,⟨⟨(R u72 Z386 72),Z3375,(R (R Z7250 u44 44) u108 108),(R u72 Z386 72)⟩,⟨Z1138,(R Z5091 u22 22),Z1138,Z1138⟩,⟨(R Z1869 u108 108),Z5694,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z6640 u44 44) u108 108),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u91 Z548 91),Z3591,(R Z7401 u80 80),(R u91 Z548 91)⟩,⟨(R u27 Z1367 27),Z5181,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R Z2166 u108 108) u110 110),Z5839,(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,⟨Z2902,Z6844,Z2902,Z2902⟩⟩,⟨⟨Z714,Z3787,(R (R Z7548 u44 44) u108 108),Z714⟩,⟨Z1504,Z5371,Z1504,Z1504⟩,⟨Z2444,Z6126,Z2444,Z2444⟩,⟨Z3093,Z6950,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3289,(R (R Z7121 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z933,(R Z4964 u22 22),(R (R Z7826 u44 44) u108 108),Z933⟩,⟨Z1726,Z5529,Z1726,Z1726⟩,⟨Z2650,(R (R Z6505 u44 44) u108 108),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z441 65),Z3425,(R (R Z7275 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R u24 Z1157 24),Z5109,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u37 Z1960 37),Z5724,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2797,Z6715,Z2797,Z2797⟩⟩,⟨⟨(R Z590 u44 44),Z3637,(R Z7445 u80 80),(R Z590 u44 44)⟩,⟨(R u91 Z1387 91),(R Z5214 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2221 u108 108),Z5866,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2935 121),Z6875,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z734,Z3825,(R (R Z7713 u44 44) u108 108),Z734⟩,⟨Z1531,Z5405,Z1531,Z1531⟩,⟨(R u57 Z2493 57),(R (R Z6205 u44 44) u108 108),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u121 Z3138 121),Z6996,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3207 u110 110),(R (R Z7020 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z789,Z3874,Z7759,Z789⟩,⟨Z1551,(R Z5445 u22 22),Z1551,Z1551⟩,⟨Z2561,Z6281,Z2561,Z2561⟩⟩,⟨⟨(R u72 Z180 72),Z3310,(R (R Z7156 u44 44) u108 108),(R u72 Z180 72)⟩,⟨(R u24 Z996 24),Z5054,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1811,Z5587,Z1811,Z1811⟩,⟨Z2674,Z6558,Z2674,Z2674⟩⟩,⟨⟨Z489,Z3496,Z7343,Z489⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5137,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u102 Z2051 102),Z5771,(R u102 Z2051 102),(R u102 Z2051 102)⟩,⟨(R Z2857 u103 103),Z6759,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z3701,(R (R (R Z7469 u44 44) u80 80) u108 108),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1423 91),(R Z5318 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6017,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R u57 Z2956 57),(R (R Z6910 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3257,(R (R Z7046 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u65 Z866 65),Z4587,(R (R Z7779 u44 44) u108 108),(R u65 Z866 65)⟩,⟨(R u91 Z1586 91),(R Z5474 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2588,(R (R (R Z6323 u44 44) u80 80) u108 108),Z2588,Z2588⟩⟩,⟨⟨Z300,Z3340,(R (R (R Z7195 u44 44) u80 80) u108 108),Z300⟩,⟨(R Z1036 u88 88),Z5077,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1839 u44 44),Z5647,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2695,(R (R Z6601 u44 44) u108 108),Z2695,Z2695⟩⟩,⟨⟨Z509,Z3563,Z7374,Z509⟩,⟨Z1347,Z5159,Z1347,Z1347⟩,⟨(R u46 Z2122 46),Z5788,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u24 Z2878 24),Z6801,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z683,Z3756,(R (R Z7524 u44 44) u108 108),Z683⟩,⟨(R u21 Z1467 21),Z5350,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2418,(R (R Z6075 u44 44) u108 108),Z2418,Z2418⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6935 u80 80),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3274,(R Z7079 u80 80),(R u1 Z92 1)⟩,⟨Z920,Z4941,(R (R Z7802 u44 44) u108 108),Z920⟩,⟨Z1636,(R Z5497 u22 22),Z1636,Z1636⟩,⟨Z2627,(R (R Z6374 u44 44) u108 108),Z2627,Z2627⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3382,Z7255,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z5095 u22 22),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u37 Z1882 37),Z5708,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2764,(R (R Z6647 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u91 Z557 91),Z3599,(R Z7407 u80 80),(R u91 Z557 91)⟩,⟨(R u27 Z1372 27),Z5187,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2181,Z5848,Z2181,Z2181⟩,⟨(R Z2910 u88 88),(R (R Z6849 u44 44) u108 108),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z3795,Z7564,(R (R Z721 u80 80) u110 110)⟩,⟨Z1512,Z5377,Z1512,Z1512⟩,⟨(R u46 Z2451 46),Z6134,(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨(R Z3101 u108 108),Z6955,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨Z149,Z3293,Z7132,Z149⟩,⟨(R u27 Z941 27),Z5005,(R (R Z7830 u44 44) u108 108),(R u27 Z941 27)⟩,⟨(R Z1737 u38 38),Z5544,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2654,Z6513,Z2654,Z2654⟩⟩,⟨⟨Z455,Z3437,Z7288,Z455⟩,⟨Z1194,Z5113,Z1194,Z1194⟩,⟨(R u37 Z1970 37),Z5735,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2806,Z6722,Z2806,Z2806⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3644,(R Z7450 u80 80),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1391 91),Z5233,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z5872,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u121 Z2940 121),(R Z6886 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z761,Z3835,(R (R Z7717 u44 44) u108 108),Z761⟩,⟨Z1535,Z5410,Z1535,Z1535⟩,⟨(R u121 Z2529 121),Z6218,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u46 Z3166 46),Z7000,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3211,Z7029,(R u65 Z26 65)⟩,⟨(R Z798 u8 8),Z3879,Z7764,(R Z798 u8 8)⟩,⟨(R u27 Z1558 27),(R Z5459 u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2570,(R Z6294 u80 80),Z2570,Z2570⟩⟩,⟨⟨(R u72 Z186 72),Z3314,Z7170,(R u72 Z186 72)⟩,⟨Z1005,(R Z5058 u22 22),Z1005,Z1005⟩,⟨(R (R Z1817 u97 97) u103 103),Z5601,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2680,(R (R Z6574 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨Z496,Z3515,Z7353,Z496⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5142,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u72 Z2056 72),Z5775,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2862,Z6769,Z2862,Z2862⟩⟩,⟨⟨Z671,Z3716,(R (R (R Z7473 u44 44) u80 80) u108 108),Z671⟩,⟨(R u91 Z1427 91),(R Z5324 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2388,Z6035,Z2388,Z2388⟩,⟨(R u121 Z2976 121),Z6915,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3262,Z7054,(R u65 Z64 65)⟩,⟨Z898,(R Z4906 u22 22),Z7788,Z898⟩,⟨(R u91 Z1596 91),(R Z5479 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2593,(R Z6338 u80 80),Z2593,Z2593⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3351,Z7207,(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1040 u88 88),Z5082,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1850,Z5659,Z1850,Z1850⟩,⟨Z2699,Z6609,Z2699,Z2699⟩⟩,⟨⟨(R u27 Z518 27),Z3569,(R (R Z7379 u44 44) u108 108),(R u27 Z518 27)⟩,⟨Z1353,Z5172,Z1353,Z1353⟩,⟨(R u46 Z2135 46),Z5800,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨Z2887,Z6830,Z2887,Z2887⟩⟩,⟨⟨(R u46 Z687 46),Z3769,Z7531,(R u46 Z687 46)⟩,⟨Z1483,Z5359,Z1483,Z1483⟩,⟨(R (R Z2432 u103 103) u109 109),Z6098,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3052,(R (R (R Z6939 u44 44) u80 80) u108 108),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3278,Z7085,(R u1 Z103 1)⟩,⟨Z925,Z4950,Z7811,Z925⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5506 u22 22),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2639,Z6385,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z408 1),Z3388,Z7262,(R u1 Z408 1)⟩,⟨(R Z1147 u88 88),(R Z5099 u22 22),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 (R u101 Z1932 101) 102),Z5712,(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6674,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z566,Z3614,(R Z7435 u80 80),Z566⟩,⟨(R u91 Z1378 91),Z5191,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2195 u44 44),Z5852,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2925 57),Z6858,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z725,Z3813,Z7695,Z725⟩,⟨(R Z1521 u22 22),Z5381,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R (R Z2482 u108 108) u110 110),Z6166,(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,⟨(R u57 Z3106 57),(R (R Z6985 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3298,Z7136,(R Z162 u8 8)⟩,⟨(R u91 Z967 91),Z5014,Z7846,(R u91 Z967 91)⟩,⟨(R u102 Z1755 102),Z5548,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2658,Z6535,Z2658,Z2658⟩⟩,⟨⟨Z472,Z3446,Z7292,Z472⟩,⟨(R (R Z1198 u85 85) u88 88),Z5117,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u37 Z1974 37),Z5740,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2824,Z6728,Z2824,Z2824⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3656,(R (R (R Z7454 u44 44) u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u27 Z1395 27),Z5273,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2291 37),(R Z5969 u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2944 121),Z6893,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z766,Z3841,Z7739,Z766⟩,⟨Z1539,Z5415,Z1539,Z1539⟩,⟨Z2544,(R Z6234 u80 80),Z2544,Z2544⟩,⟨(R u46 Z3174 46),Z7005,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41113 ok41113)
