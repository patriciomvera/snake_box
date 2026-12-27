import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s30489 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (node (lf 55528357437477) (lf 125353654517856) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575585) (lf 8486466154184659615816) (lf 12953575585) (lf 12953575585)) (node (lf 140753327751344) (lf 130851816718356) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 7379454317793297612932) (lf 774702708119928856) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6862972516324592599178) (lf 105564391079976) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510330785941) (lf 12013830180) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153058410315284664) (lf 999883786651680794) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429708439) (lf 878297596123529256) (lf 14429708439) (lf 14429708439)) (node (lf 434227) (lf 16643981408) (lf 434227) (lf 434227)) (node (lf 14967070931) (lf 1062930885046861832) (lf 14967070931) (lf 14967070931)) (node (lf 14167680482238152835136) (lf 990910676283883556) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 990879889489084564) (lf 1144013270727770164) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11585104751532957909018) (lf 6420241643651337650206) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1108016365720846502) (lf 108861181181966) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3309867) (lf 130855172161606) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 8412526037914533249156) (lf 1117019164512288870) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 1144040757645852768) (lf 1630279) (lf 1630279)) (node (lf 2056403) (lf 990879889286758426) (lf 2056403) (lf 2056403))) (node (node (lf 95668115988618) (lf 1026904287253135384) (lf 95668115988618) (lf 95668115988618)) (node (lf 11879686309) (lf 11543511084) (lf 11879686309) (lf 11879686309)) (node (lf 119311441649815) (lf 135804451422256) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846119099) (lf 990888685782564896) (lf 16846119099) (lf 16846119099))) (node (node (lf 119307280507017) (lf 1144006673658003496) (lf 119307280507017) (lf 119307280507017)) (node (lf 9002839869819446395028) (lf 9150485864056349065240) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825498701911) (lf 8191093033839028895752) (lf 69825498701911) (lf 69825498701911)) (node (lf 3449251) (lf 14765342762) (lf 3449251) (lf 3449251))) (node (node (lf 122608365609119) (lf 963875882702389312) (lf 122608365609119) (lf 122608365609119)) (node (lf 12550774941) (lf 7379508369780556333096) (lf 12550774941) (lf 12550774941)) (node (lf 13282196222757367775272) (lf 129757137190926) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3359035) (lf 1802344) (lf 3359035) (lf 3359035)))) (node (node (node (lf 90169886703749) (lf 11543863340) (lf 90169886703749) (lf 90169886703749)) (node (lf 1384489) (lf 10201333784) (lf 1384489) (lf 1384489)) (node (lf 57730333745161) (lf 1071955126732570632) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980582645) (lf 936845489851465754) (lf 16980582645) (lf 16980582645))) (node (node (lf 83418980732527781374738436) (lf 837755301926486044) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015240155279) (lf 126455917625396) (lf 105015240155279) (lf 105015240155279)) (node (lf 66526426882121) (lf 16577839214) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104664527069) (lf 1071971071261786144) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7969822190145161560200) (lf 1135014320024813612) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1466519) (lf 8412471988117571960860) (lf 1466519) (lf 1466519)) (node (lf 70925010329689) (lf 130851011411976) (lf 70925010329689) (lf 70925010329689)) (node (lf 3162383) (lf 129757137420330) (lf 3162383) (lf 3162383))) (node (node (lf 35736342749209) (lf 109960491696200) (lf 35736342749209) (lf 35736342749209)) (node (lf 1135012671697289372) (lf 9150611973642008690728) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 16980484269) (lf 990879888884105236) (lf 16980484269) (lf 16980484269)) (node (lf 3424597) (lf 120960776274008) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40134926082057) (lf 1138784) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222793) (lf 136349911810076) (lf 101716705222793) (lf 101716705222793)) (node (lf 128657491771530) (lf 16577151002) (lf 128657491771530) (lf 128657491771530)) (node (lf 2089207) (lf 8191246166121964421146) (lf 2089207) (lf 2089207))) (node (node (lf 7822122132367603810436) (lf 810734803673841694) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 26941189365801) (lf 126457259802696) (lf 26941189365801) (lf 26941189365801)) (node (lf 136903762043081) (lf 140749501890664) (lf 136903762043081) (lf 136903762043081)) (node (lf 9445881521099734106334) (lf 936845490522554404) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8043618172539877081226) (lf 1144021519413788718) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639513) (lf 9371783744745506291740) (lf 8120639513) (lf 8120639513)) (node (lf 1603345245998456930) (lf 6493974567954688507918) (lf 1603345245998456930) (lf 1603345245998456930)) (node (lf 3244315) (lf 114361021300784) (lf 3244315) (lf 3244315))) (node (node (lf 864779649745649816) (lf 1035944471856726100) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114341567) (lf 1144008871808598060) (lf 17114341567) (lf 17114341567)) (node (lf 140203773485231) (lf 765693307493105684) (lf 140203773485231) (lf 140203773485231)) (lf 3514795)))) (node (node (node (node (lf 286727) (lf 3375481) (lf 286727) (lf 286727)) (node (lf 99517145063587) (lf 136348770959456) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953526449) (lf 9150611991234194735176) (lf 12953526449) (lf 12953526449)) (node (lf 1007699) (lf 999913476418420756) (lf 1007699) (lf 1007699))) (node (node (lf 1269899) (lf 878300893584719896) (lf 1269899) (lf 1269899)) (node (lf 8633913991695749628042) (lf 11275075624) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134705007206549) (lf 12013879338) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056315) (lf 9445804907121590779930) (lf 2056315) (lf 2056315))) (node (node (lf 18143619751945) (lf 864783496760524840) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466531) (lf 136354743648356) (lf 1466531) (lf 1466531)) (node (lf 16846119067) (lf 8191047997842755108872) (lf 16846119067) (lf 16846119067)) (node (lf 17249067257) (lf 129757137371172) (lf 17249067257) (lf 17249067257))) (node (node (lf 52229017165839) (lf 954865384912748602) (lf 52229017165839) (lf 52229017165839)) (node (lf 16845889723) (lf 864777996316704798) (lf 16845889723) (lf 16845889723)) (node (lf 66527500755045) (lf 122055320911886) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178801) (lf 14899871838) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 3154452519) (lf 1144040762276560998) (lf 3154452519) (lf 3154452519)) (node (lf 1468229558448218118) (lf 9298276032309361573990) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1728691) (lf 90170288537626) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 1116976279800709144) (lf 10134659219) (lf 10134659219)) (node (lf 1062946280693907620) (lf 138550008840236) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076798002144061571270) (lf 2023632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711438235534573684) (lf 118757993938976) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 101715094446217) (lf 837764098019508268) (lf 101715094446217) (lf 101715094446217)) (node (lf 516135) (lf 963853889584152600) (lf 516135) (lf 516135)) (node (lf 1576329145255452758) (lf 1062942979674947592) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3178761) (lf 130853293113386) (lf 3178761) (lf 3178761))) (node (node (lf 122606218076303) (lf 1026926277485690944) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953493661) (lf 9371810772940340330536) (lf 12953493661) (lf 12953493661)) (node (lf 15906726059) (lf 84672327663636) (lf 15906726059) (lf 15906726059)) (node (lf 3375425) (lf 14899019870) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764852231) (lf 12080734260) (lf 4764852231) (lf 4764852231)) (node (lf 57727112224777) (lf 92369446043676) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013001) (lf 129754385727502) (lf 119311039013001) (lf 119311039013001)) (node (lf 16980549861) (lf 792718203792261146) (lf 16980549861) (lf 16980549861))) (node (node (lf 117108257235091) (lf 963877533110681628) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015105904783) (lf 12483035194) (lf 105015105904783) (lf 105015105904783)) (node (lf 66526963769429) (lf 1153030368271532102) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445872513900345131228) (lf 8781623044573571514400) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1270031589472165906) (lf 878307492130979886) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1368215) (lf 6420241642551826022428) (lf 1368215) (lf 1368215)) (node (lf 1585320401457315872) (lf 990910674404835336) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293455) (lf 13960085552) (lf 3293455) (lf 3293455))) (node (node (lf 53328528777241) (lf 1035937878545055816) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592315) (lf 9372080988917983051816) (lf 4362592315) (lf 4362592315)) (node (lf 69826438291503) (lf 6493992585651732906004) (lf 69826438291503) (lf 69826438291503)) (node (lf 3473751) (lf 140752254009472) (lf 3473751) (lf 3473751)))) (node (node (node (lf 79791760605869319544422404) (lf 15436177510) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 828755251310133384) (lf 94568603549726) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14698586323) (lf 1112507865551798298) (lf 14698586323) (lf 14698586323)) (node (lf 66528306077785) (lf 9445624763136495632410) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7822230220957885309060) (lf 954849991749959710) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11215908654132681343016) (lf 117661971955796) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 119311307448473) (lf 1153052358504087662) (lf 119311307448473) (lf 119311307448473)) (node (lf 9408965512754617893054) (lf 1062946280088928292) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1946378261) (lf 900827139937992756) (lf 1946378261) (lf 1946378261)) (node (lf 16711622837) (lf 7896107269240841109532) (lf 16711622837) (lf 16711622837)) (node (lf 134156258156770) (lf 990882087504740366) (lf 134156258156770) (lf 134156258156770)) (node (lf 3359007) (lf 120958091067440) (lf 3359007) (lf 3359007))) (node (node (lf 105563922088088) (lf 1144030866671910996) (lf 105563922088088) (lf 105563922088088)) (node (lf 12819226783) (lf 9298276000423524368428) (lf 12819226783) (lf 12819226783)) (node (lf 16040960209) (lf 7969786154746709934100) (lf 16040960209) (lf 16040960209)) (lf 3359079)))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 1138821) (lf 1138821)) (node (lf 95119098552453) (lf 139651063988320) (lf 95119098552453) (lf 95119098552453)) (node (lf 17248559265) (lf 1117009263874277460) (lf 17248559265) (lf 17248559265)) (node (lf 2007267) (lf 990910675210141716) (lf 2007267) (lf 2007267))) (node (node (lf 1171471) (lf 878307490654584856) (lf 1171471) (lf 1171471)) (node (lf 3020251173) (lf 138549740404776) (lf 3020251173) (lf 3020251173)) (node (lf 1098999269653364884) (lf 129754385956906) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114833147) (lf 990882088712699936) (lf 17114833147) (lf 17114833147))) (node (node (lf 84628054252200188107210772) (lf 954870334661230632) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11363716797751741530132) (lf 139653412798566) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 139103053766813) (lf 9445426594857286320136) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224751809) (lf 7969786166841337839658) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 88521357615255) (lf 1026922978950807610) (lf 88521357615255) (lf 88521357615255)) (node (lf 9224227823600260169882) (lf 8486276985408123666472) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66527500754985) (lf 140747018862606) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309873) (lf 17181573248) (lf 3309873) (lf 3309873)))) (node (node (node (lf 73733) (lf 10201686040) (lf 73733) (lf 73733)) (node (lf 11342766215) (lf 1144050657881211000) (lf 11342766215) (lf 11342766215)) (node (lf 1035945575462789314) (lf 806229004821676040) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8121131109) (lf 8781388854094412939290) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161207443) (lf 1143997877564981272) (lf 14161207443) (lf 14161207443)) (node (lf 61026184060943) (lf 116559910174766) (lf 61026184060943) (lf 61026184060943)) (node (lf 9076798001593970114710) (lf 2023644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050875) (lf 15839002656) (lf 17249050875) (lf 17249050875))) (node (node (lf 119307817394313) (lf 94567328907308) (lf 119307817394313) (lf 119307817394313)) (node (lf 93696104730989123072213014) (lf 6198817663272125448220) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 122610245099679) (lf 1062946278209880072) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293449) (lf 972891880130543658) (lf 3293449) (lf 3293449))) (node (node (lf 8191075032088930599054) (lf 1116998270033264704) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16980123805) (lf 8486403086197690269736) (lf 16980123805) (lf 16980123805)) (node (lf 15772442795) (lf 693635713455046676) (lf 15772442795) (lf 15772442795)) (node (lf 3547567) (lf 1933416) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 12886040640) (lf 13355786375) (lf 13355786375)) (node (lf 89464347826474012186542088) (lf 102265050841116) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 118760746303624) (lf 1112477078823108628) (lf 118760746303624) (lf 118760746303624)) (node (lf 16443547829) (lf 118757591285786) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339658901) (lf 1026927927893983260) (lf 99516339658901) (lf 99516339658901)) (node (lf 131404458745999) (lf 12885688384) (lf 131404458745999) (lf 131404458745999)) (node (lf 66526963769417) (lf 1112511168247480408) (lf 66526963769417) (lf 66526963769417)) (node (lf 115457138711704186634747998) (lf 1153042461624369184) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 87421711769747) (lf 95666840535086) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515577) (lf 9150359765465805717532) (lf 1515577) (lf 1515577)) (node (lf 1859683) (lf 81373390077966) (lf 1859683) (lf 1859683)) (node (lf 3277077) (lf 11812012080) (lf 3277077) (lf 3277077))) (node (node (lf 10625756950164884652056) (lf 1144024265844047944) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228341807) (lf 9150449846254446313516) (lf 4228341807) (lf 4228341807)) (node (lf 1648386740300070958) (lf 8191093040436098662420) (lf 1648386740300070958) (lf 1648386740300070958)) (node (lf 3244383) (lf 999920078051590232) (lf 3244383) (lf 3244383)))) (node (node (node (lf 110511187370119) (lf 16912572540) (lf 110511187370119) (lf 110511187370119)) (node (lf 32438747504683) (lf 117658348077086) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698569875) (lf 129754385825818) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955258445950943288) (lf 8191327230915257237530) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838725143) (lf 1035914785042776094) (lf 5838725143) (lf 5838725143)) (node (lf 1369129474381414440) (lf 139652204838996) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 977398781112287384) (lf 639585920856735752) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 70927023841345) (lf 14765293604) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 121506840682651) (lf 98965375418420) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416524441) (lf 9371909845535072895004) (lf 12416524441) (lf 12416524441)) (node (lf 1099008066820260004) (lf 990885386039672846) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3277089) (lf 129754184089648) (lf 3277089) (lf 3277089))) (node (node (lf 11208532131) (lf 1026938375871692886) (lf 11208532131) (lf 11208532131)) (node (lf 70922862583841) (lf 1116988373153349678) (lf 70922862583841) (lf 70922862583841)) (node (lf 17248919761) (lf 1062946279015186452) (lf 17248919761) (lf 17248919761)) (lf 3228009)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 125906229436549) (lf 1135032459752079460) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933327044768) (lf 9150621006130030886998) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2023651) (lf 999880488116797460) (lf 2023651) (lf 2023651))) (node (node (lf 1215997190170861574) (lf 963853892469833752) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 130304007577771) (lf 105564659515436) (lf 130304007577771) (lf 130304007577771)) (node (lf 103367511432038939215151126) (lf 16577331248) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114816747) (lf 990885387247632416) (lf 17114816747) (lf 17114816747))) (node (node (lf 84122774184073) (lf 1116985075893731368) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973625493) (lf 6420178589958019465240) (lf 101716973625493) (lf 101716973625493)) (node (lf 138553297944732) (lf 720650714149552136) (lf 138553297944732) (lf 138553297944732)) (node (lf 3195139) (lf 1062946280491581482) (lf 3195139) (lf 3195139))) (node (node (lf 88521357582479) (lf 1144021520219095098) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980123835) (lf 8486285992607378423848) (lf 16980123835) (lf 16980123835)) (node (lf 57731139051561) (lf 990910674807488526) (lf 57731139051561) (lf 57731139051561)) (node (lf 3506485) (lf 15839461464) (lf 3506485) (lf 3506485)))) (node (node (node (lf 303109) (lf 10604339230) (lf 303109) (lf 303109)) (node (lf 11745419399) (lf 92369177608216) (lf 11745419399) (lf 11745419399)) (node (lf 1646665) (lf 16577003528) (lf 1646665) (lf 1646665)) (node (lf 8389566549) (lf 7969759136447480545306) (lf 8389566549) (lf 8389566549))) (node (node (lf 29139004497941) (lf 878294296783290396) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524510375) (lf 126455514972206) (lf 97318524510375) (lf 97318524510375)) (node (lf 48934106603545) (lf 2023528) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304224719069) (lf 7969885240535582031904) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7969714099905612644488) (lf 1035935128222482476) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1515671) (lf 6346436651858344083484) (lf 1515671) (lf 1515671)) (node (lf 122610177982622) (lf 14765064200) (lf 122610177982622) (lf 122610177982622)) (node (lf 3244301) (lf 990910676686536746) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140077751713934) (lf 1144019867797536832) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16979959965) (lf 1035920280117837864) (lf 16979959965) (lf 16979959965)) (node (lf 16980484331) (lf 6272613642368306118676) (lf 16980484331) (lf 16980484331)) (node (lf 3260743) (lf 17181802624) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355901063) (lf 14228217940) (lf 13355901063) (lf 13355901063)) (node (lf 97318121824393) (lf 117658213859356) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925315) (lf 129754385776660) (lf 1925315) (lf 1925315)) (node (lf 1040503) (lf 15838953498) (lf 1040503) (lf 1040503))) (node (node (lf 117110136316053) (lf 1144000076588236828) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715651726) (lf 139650862661696) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103972048137830297449857048) (lf 140754066047104) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 141304358985951) (lf 990885387516067876) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 6862900449933387776138) (lf 1116988374428614702) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639541) (lf 9150368772665060474908) (lf 8120639541) (lf 8120639541)) (node (lf 15772475619) (lf 6493947546356924235790) (lf 15772475619) (lf 15772475619)) (node (lf 3490073) (lf 8191246178216592326704) (lf 3490073) (lf 3490073))) (node (node (lf 88521357631641) (lf 116557561462868) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341855) (lf 8486403088396713525292) (lf 8523341855) (lf 8523341855)) (node (lf 17114718439) (lf 936842190913880084) (lf 17114718439) (lf 17114718439)) (node (lf 3375457) (lf 122060555485278) (lf 3375457) (lf 3375457)))) (node (node (node (lf 110512261243017) (lf 711652313336627224) (lf 110512261243017) (lf 110512261243017)) (node (lf 1342104577746755618) (lf 139648580960286) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 12544308436063486623764) (lf 135803645984800) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141303956283609) (lf 9445705827929788448794) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14429659287) (lf 1144021518340046878) (lf 14429659287) (lf 14429659287)) (node (lf 11879686313) (lf 138552827412566) (lf 11879686313) (lf 11879686313)) (node (lf 14967087323) (lf 936830095480487944) (lf 14967087323) (lf 14967087323)) (node (lf 70926889590881) (lf 130852890460196) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10805813397) (lf 1035926879670681652) (lf 10805813397) (lf 10805813397)) (node (lf 34638576050203) (lf 9150611967044938924060) (lf 34638576050203) (lf 34638576050203)) (node (lf 108203214782563847118798886) (lf 990888684574605326) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457321) (lf 14765572166) (lf 3457321) (lf 3457321))) (node (node (lf 15235113123) (lf 1135024763170685014) (lf 15235113123) (lf 15235113123)) (node (lf 11806492703664705568800) (lf 1144019866924875840) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 140753462198480) (lf 14765162516) (lf 140753462198480) (lf 140753462198480)) (lf 3244399))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 125357412614240) (lf 55528894308389) (lf 55528894308389)) (node (lf 17248559295) (lf 9150548940839411433544) (lf 17248559295) (lf 17248559295)) (node (lf 1007733) (lf 140747421515796) (lf 1007733) (lf 1007733))) (node (node (lf 900812294652502150) (lf 783709907374686232) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8633859947400709554314) (lf 109962437656616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134705007239381) (lf 16577232932) (lf 134705007239381) (lf 134705007239381)) (node (lf 9445854497302812229816) (lf 8781650062872800903194) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14429642887) (lf 810740301231980584) (lf 14429642887) (lf 14429642887)) (node (lf 483379) (lf 16912449632) (lf 483379) (lf 483379)) (node (lf 16846151899) (lf 6051225685288554807304) (lf 16846151899) (lf 16846151899)) (node (lf 141304359002361) (lf 1062968270321811492) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1302559) (lf 1144021519816441908) (lf 1302559) (lf 1302559)) (node (lf 11585104749883086422042) (lf 7895981169550786134046) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1108012517094375590) (lf 13959806990) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3326251) (lf 140750776959046) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 1135033559263707238) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 1144050653250650208) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056371) (lf 720660609754202138) (lf 2056371) (lf 2056371))) (node (node (lf 783713206178758790) (lf 1026927927625547800) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130304007577765) (lf 125355869110316) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609976631495) (lf 13289021510) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372081034554964132026) (lf 8191147090228696973344) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88520954912905) (lf 1144021519011135528) (lf 88520954912905) (lf 88520954912905)) (node (lf 516153) (lf 7896161310237346398232) (lf 516153) (lf 516153)) (node (lf 53332690001951) (lf 738665112659066888) (lf 53332690001951) (lf 53332690001951)) (node (lf 3514795) (lf 122057199960106) (lf 3514795) (lf 3514795))) (node (node (lf 87421577519247) (lf 963877535526600768) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980074669) (lf 864783493874843688) (lf 16980074669) (lf 16980074669)) (node (lf 16040960235) (lf 9445732842930482954254) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 1933532) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 13087637548) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 136349643374616) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311039013063) (lf 1153019920025387016) (lf 119311039013063) (lf 119311039013063)) (node (lf 16712114405) (lf 7969786158045244817434) (lf 16712114405) (lf 16712114405))) (node (node (lf 83418980840616371454885892) (lf 864776899690758172) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 131403519221903) (lf 109963645616186) (lf 131403519221903) (lf 131403519221903)) (node (lf 48934106505241) (lf 17181335680) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980549869) (lf 1153035864554602528) (lf 16980549869) (lf 16980549869))) (node (node (lf 1269787) (lf 1144008872681259052) (lf 1269787) (lf 1269787)) (node (lf 1564839) (lf 8486258964412544385052) (lf 1564839) (lf 1564839)) (node (lf 53332690018337) (lf 140746616209416) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211535) (lf 1153042462295457834) (lf 3211535) (lf 3211535))) (node (node (lf 53328528793625) (lf 1026930675532202056) (lf 53328528793625) (lf 53328528793625)) (node (lf 1135009372759752860) (lf 9150620980841263448104) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 139104127590573) (lf 8191075026037589147668) (lf 139104127590573) (lf 139104127590573)) (node (lf 3490133) (lf 129756869296216) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9740061028098481635332) (lf 1597536) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 6789194545579406164104) (lf 138548935098396) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1712328) (lf 1112497969947000858) (lf 1712328) (lf 1712328)) (node (lf 2023655) (lf 891797395594592282) (lf 2023655) (lf 2023655))) (node (node (lf 7822230220957885309074) (lf 837756401438113822) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737416622125) (lf 136352864600136) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311441666201) (lf 130857722863726) (lf 119311441666201) (lf 119311441666201)) (node (lf 9445881521099734106302) (lf 7969786163542802956324) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1286173) (lf 837768496066019380) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 864776896805077020) (lf 12953526453) (lf 12953526453)) (node (lf 13134604255219359170596) (lf 87970459942926) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3277083) (lf 8191327243009885143088) (lf 3277083) (lf 3277083))) (node (node (lf 88521290514584) (lf 1135023663659057236) (lf 88521290514584) (lf 88521290514584)) (node (lf 12819325103) (lf 8486529189186280128556) (lf 12819325103) (lf 12819325103)) (node (lf 140203773452463) (lf 96766955749396) (lf 140203773452463) (lf 140203773452463)) (lf 3539297)))) (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 136352529055840) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953526433) (lf 9150620998433449492552) (lf 12953526433) (lf 12953526433)) (node (lf 111830139851395718072385586) (lf 114359142252564) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1400971) (lf 837753102903230488) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 125355600674856) (lf 1417261) (lf 1417261)) (node (lf 1098999269854716114) (lf 16577282090) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 8523849851) (lf 90170691190816) (lf 8523849851) (lf 8523849851))) (node (node (lf 48930482233365) (lf 878307491728326696) (lf 48930482233365) (lf 48930482233365)) (node (lf 1466515) (lf 139653278580836) (lf 1466515) (lf 1466515)) (node (lf 9224371956933029675162) (lf 693629116385280008) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304358969537) (lf 1153042461892804644) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 52228882915343) (lf 963872584167505978) (lf 52228882915343) (lf 52228882915343)) (node (lf 12550758555) (lf 1144001175227203614) (lf 12550758555) (lf 12550758555)) (node (lf 57731273498697) (lf 9530310670) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211569) (lf 1704040) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (node (lf 6912548903) (lf 1135043454868357240) (lf 6912548903) (lf 6912548903)) (node (lf 127008023060679) (lf 9372063008604333998182) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224480056518695862450) (lf 7969732114849716273178) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403094675) (lf 1116999920173121560) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 139649520484396) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571222) (lf 14496981080) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 208915800236154) (lf 14765260832) (lf 208915800236154) (lf 208915800236154))) (node (node (lf 119307280490633) (lf 864785695783780396) (lf 119307280490633) (lf 119307280490633)) (node (lf 516119) (lf 8486466127796380549144) (lf 516119) (lf 516119)) (node (lf 1576312652513853470) (lf 96766150443016) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 3211529) (lf 140748897910826) (lf 3211529) (lf 3211529))) (node (node (lf 122606218043535) (lf 1026927930309902400) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980123829) (lf 7822320299542938452008) (lf 16980123829) (lf 16980123829)) (node (lf 16040943843) (lf 936833394820726804) (lf 16040943843) (lf 16040943843)) (node (lf 3408193) (lf 15839510622) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597689991) (lf 13087703092) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128457) (lf 94568469331996) (lf 57727649128457) (lf 57727649128457)) (node (lf 118761216090310) (lf 1071955127135223822) (lf 118761216090310) (lf 118761216090310)) (node (lf 16980549845) (lf 9445525683944693301274) (lf 16980549845) (lf 16980549845))) (node (node (lf 117108525670547) (lf 85771235885084) (lf 117108525670547) (lf 117108525670547)) (node (lf 131404458746027) (lf 136351925076026) (lf 131404458746027) (lf 131404458746027)) (node (lf 53332287332377) (lf 16577691856) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089087) (lf 9445705831228323332128) (lf 2089087) (lf 2089087))) (node (node (lf 1270046982769180699) (lf 900815592314437678) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 2023591) (lf 6862963500321660567580) (lf 2023591) (lf 2023591)) (node (lf 12987084341976450662432) (lf 120955406712840) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3326223) (lf 118759067680816) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293661) (lf 1117002671837872200) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592303) (lf 7895990184446622285868) (lf 4362592303) (lf 4362592303)) (node (lf 201219084509286) (lf 90169885884436) (lf 201219084509286) (lf 201219084509286)) (node (lf 3277145) (lf 122059750178910) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9740205152083657170950) (lf 15436636262) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 828759099802173576) (lf 102265185058846) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14295916691) (lf 135804451242010) (lf 14295916691) (lf 14295916691)) (node (lf 70926621024345) (lf 972891879056801818) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1237015) (lf 963857191004717086) (lf 1237015) (lf 1237015)) (node (lf 1369121227842879528) (lf 14227865684) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 136903762026649) (lf 5460875831733246869512) (lf 136903762026649) (lf 136903762026649)) (node (lf 2105473) (lf 108862657576996) (lf 2105473) (lf 2105473))) (node (node (lf 2214830101) (lf 954862086377865268) (lf 2214830101) (lf 2214830101)) (node (lf 12953526441) (lf 8486403079600620503068) (lf 12953526441) (lf 12953526441)) (node (lf 1099008066820260004) (lf 93468018163726) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408159) (lf 129757137469488) (lf 3408159) (lf 3408159))) (node (node (lf 105563922071704) (lf 117657073090646) (lf 105563922071704) (lf 105563922071704)) (node (lf 17114325167) (lf 9372062976718496792620) (lf 17114325167) (lf 17114325167)) (node (lf 16040960177) (lf 990888684977258516) (lf 16040960177) (lf 16040960177)) (lf 3424615)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 1035953267949748324) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115288670369) (lf 1035945568885276758) (lf 106115288670369) (lf 106115288670369)) (node (lf 2007251) (lf 8191327227616722354196) (lf 2007251) (lf 2007251))) (node (node (lf 148436083138566) (lf 900803497686532120) (lf 148436083138566) (lf 148436083138566)) (node (lf 3288703013) (lf 139649252048936) (lf 3288703013) (lf 3288703013)) (node (lf 1098999269854716052) (lf 1071955129014272042) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16980599019) (lf 93469226123296) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252196339615170568) (lf 92368305651752) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93091568007182266614972436) (lf 138555109113976) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139103053717661) (lf 6051252706886319079432) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050817) (lf 990888686453653546) (lf 17249050817) (lf 17249050817))) (node (node (lf 88521357615247) (lf 1035930178205564986) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953542837) (lf 9150359772062875484200) (lf 12953542837) (lf 12953542837)) (node (lf 57731273269289) (lf 990900779202691086) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375413) (lf 14765719640) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 13087473688) (lf 1409359877) (lf 1409359877)) (node (lf 15503532199) (lf 1144052853146370172) (lf 15503532199) (lf 15503532199)) (node (lf 963880284776317062) (lf 1112473779482869768) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8121131093) (lf 9445471640749164757018) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161240211) (lf 1144021517937393688) (lf 14161240211) (lf 14161240211)) (node (lf 25841409253391) (lf 117659421818926) (lf 25841409253391) (lf 25841409253391)) (node (lf 1777753) (lf 14899634270) (lf 1777753) (lf 1777753)) (node (lf 139105067180253) (lf 130852622024736) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 119309428072601) (lf 1026915282369413164) (lf 119309428072601) (lf 119309428072601)) (node (lf 1515699) (lf 7895918118056491204636) (lf 1515699) (lf 1515699)) (node (lf 140202699612319) (lf 108860778528776) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326217) (lf 120960239091754) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627843104918) (lf 1116999922857476160) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12148121757) (lf 9150485872852442087464) (lf 12148121757) (lf 12148121757)) (node (lf 16846250155) (lf 1062934184387100692) (lf 16846250155) (lf 16846250155)) (node (lf 3162439) (lf 15972810856) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134610055) (lf 13087801408) (lf 10134610055) (lf 10134610055)) (node (lf 89464347826477860678582280) (lf 105563585773596) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 972891882211819656) (lf 806237801720135700) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16443416757) (lf 14765211674) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108525703317) (lf 1035913685531148316) (lf 117108525703317) (lf 117108525703317)) (node (lf 7010555477762724118670) (lf 126456722931776) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53332287234073) (lf 135804586000478) (lf 53332287234073) (lf 53332287234073)) (node (lf 115457138711704186634747966) (lf 6494019616045590200356) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 102815008792731) (lf 107214061436974) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543157) (lf 9297933718055750565916) (lf 4362543157) (lf 4362543157)) (node (lf 6913040483) (lf 7969660050658608447502) (lf 6913040483) (lf 6913040483)) (node (lf 3375385) (lf 15839133744) (lf 3375385) (lf 3375385))) (node (node (lf 10625756967207516225564) (lf 1144024269602144328) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228341791) (lf 9298023798844391161900) (lf 4228341791) (lf 4228341791)) (node (lf 16040943847) (lf 738671709728833556) (lf 16040943847) (lf 16040943847)) (node (lf 3277151) (lf 120960775422040) (lf 3277151) (lf 3277151)))) (node (node (node (lf 92919001325701) (lf 16913031292) (lf 92919001325701) (lf 92919001325701)) (node (lf 32438747488291) (lf 10603986974) (lf 32438747488291) (lf 32438747488291)) (node (lf 8043744303020015894674) (lf 135805524983834) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 113643749955258445950812216) (lf 972862188887408666) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10268893331) (lf 1116979578335592478) (lf 10268893331) (lf 10268893331)) (node (lf 11879702701) (lf 14362083414) (lf 11879702701) (lf 11879702701)) (node (lf 1117012018962530456) (lf 5682263782215928414216) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 70927023808609) (lf 122056797306916) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10537361557) (lf 107214464090164) (lf 10537361557) (lf 10537361557)) (node (lf 16711622825) (lf 1116978477548699676) (lf 16711622825) (lf 16711622825)) (node (lf 134156258156708) (lf 96766553096206) (lf 134156258156708) (lf 134156258156708)) (node (lf 3326241) (lf 1071953475720249392) (lf 3326241) (lf 3326241))) (node (node (lf 11476967587) (lf 1035945571368353878) (lf 11476967587) (lf 11476967587)) (node (lf 70922862469153) (lf 8486529190285791756334) (lf 70922862469153) (lf 70922862469153)) (node (lf 17248919729) (lf 108861583835156) (lf 17248919729) (lf 17248919729)) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 1135032463510175844) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 9298194958719975735382) (lf 1630403) (lf 1630403)) (node (lf 2023635) (lf 6272613645666841002010) (lf 2023635) (lf 2023635))) (node (node (lf 96217938911367) (lf 963877532842246168) (lf 96217938911367) (lf 96217938911367)) (node (lf 11611234469) (lf 109962706092076) (lf 11611234469) (lf 11611234469)) (node (lf 122610110882003) (lf 135803646115888) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114816731) (lf 1062942981285560352) (lf 17114816731) (lf 17114816731))) (node (node (lf 119307280507029) (lf 1116999921246863400) (lf 119307280507029) (lf 119307280507029)) (node (lf 12148056213) (lf 7379454317788934766616) (lf 12148056213) (lf 12148056213)) (node (lf 1135028616763703452) (lf 6493992579054663139336) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3219847) (lf 108863060230186) (lf 3219847) (lf 3219847))) (node (node (lf 122606352326807) (lf 900825487919087680) (lf 122606352326807) (lf 122606352326807)) (node (lf 12550840493) (lf 9150368779262130241576) (lf 12550840493) (lf 12550840493)) (node (lf 66527500509225) (lf 1062968268845416462) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522869) (lf 130856380121176) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000343173) (lf 13087522846) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 95667712540696) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745223) (lf 98415418343432) (lf 57730333745223) (lf 57730333745223)) (node (lf 8389566517) (lf 990885386844979226) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801155093) (lf 774704907143184412) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015240155307) (lf 136351119769646) (lf 105015240155307) (lf 105015240155307)) (node (lf 53332287348809) (lf 1933491) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249050869) (lf 972891879459455008) (lf 17249050869) (lf 17249050869))) (node (node (lf 7969822190145161576596) (lf 1116987274916986924) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 2023609) (lf 6420223628153316507676) (lf 2023609) (lf 2023609)) (node (lf 139652943790238) (lf 122054918258696) (lf 139652943790238) (lf 139652943790238)) (node (lf 3260685) (lf 1062968270724464682) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 1144021520621748288) (lf 1318945) (lf 1318945)) (node (lf 864793395117523100) (lf 1134999473396383784) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15906726061) (lf 87970862596116) (lf 15906726061) (lf 15906726061)) (node (lf 3293511) (lf 140753461313646) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13356032135) (lf 14228676692) (lf 13356032135) (lf 13356032135)) (node (lf 101716705222821) (lf 10469769244) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925339) (lf 1112477079225761818) (lf 1925339) (lf 1925339)) (node (lf 974951) (lf 130852219371546) (lf 974951) (lf 974951))) (node (node (lf 117110136348821) (lf 1144021518205829148) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715618958) (lf 117661166649416) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441764553) (lf 135804585050206) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304358887647) (lf 1062942981553995812) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8043492070650799079562) (lf 1116999921649516590) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543129) (lf 9371729701549977747484) (lf 4362543129) (lf 4362543129)) (node (lf 15504007331) (lf 84671925010446) (lf 15504007331) (lf 15504007331)) (node (lf 3522841) (lf 891809490222497840) (lf 3522841) (lf 3522841))) (node (node (lf 106113677910173) (lf 116561319559252) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575611) (lf 9150485875051465343020) (lf 12953575611) (lf 12953575611)) (node (lf 16040911023) (lf 7969759133148945661972) (lf 16040911023) (lf 16040911023)) (node (lf 3408225) (lf 1071978771869712478) (lf 3408225) (lf 3408225)))) (node (node (node (lf 756688309476966532) (lf 878288798956634136) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1342104577880973346) (lf 94569274638376) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1531287650886656020) (lf 1112511164489383968) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 136905641107641) (lf 999920073890840602) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10671546515) (lf 774711504212951080) (lf 10671546515) (lf 10671546515)) (node (lf 12953460909) (lf 139652339056726) (lf 12953460909) (lf 12953460909)) (node (lf 14832853203) (lf 990873291008933896) (lf 14832853203) (lf 14832853203)) (node (lf 70926889590849) (lf 140748495257636) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 121506840682645) (lf 1116999922052169780) (lf 121506840682645) (lf 121506840682645)) (node (lf 67623924883483) (lf 9150620974244193681436) (lf 67623924883483) (lf 67623924883483)) (node (lf 131407143526599) (lf 8191147080333092323342) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162411) (lf 122059079008326) (lf 3162411) (lf 3162411))) (node (node (lf 8338730055520019054755) (lf 1135024766928781398) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11806492703664705503264) (lf 9150620994035402981440) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 140753462198448) (lf 122055723565076) (lf 140753462198448) (lf 140753462198448)) (lf 3260783))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 126453166162016) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691323553) (lf 1117002666804510792) (lf 106115691323553) (lf 106115691323553)) (node (lf 958563) (lf 936857584076898324) (lf 958563) (lf 958563))) (node (node (lf 900812294652502148) (lf 878297595049787416) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8633913991695816810634) (lf 116559507521576) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 121510599237781) (lf 135804451323940) (lf 121510599237781) (lf 121510599237781)) (node (lf 1121531563521802424) (lf 9445732849527552720922) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7895918115861830975622) (lf 878300894658461736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482931) (lf 17046683744) (lf 1482931) (lf 1482931)) (node (lf 14967070875) (lf 84671522357256) (lf 14967070875) (lf 14967070875)) (node (lf 17249067261) (lf 9445705833427346587684) (lf 17249067261) (lf 17249067261))) (node (node (lf 18144022454287) (lf 864793392365174842) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819325099) (lf 774706003769131038) (lf 12819325099) (lf 12819325099)) (node (lf 1108016365720617126) (lf 118756785979406) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359023) (lf 14497218648) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 8412526040113757855876) (lf 1135033563021803622) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1468229559387750471) (lf 1144052852273938528) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1859795) (lf 1062937483324686362) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 1035911486507892760) (lf 1204243) (lf 1204243)) (node (lf 15906250925) (lf 126455380754476) (lf 15906250925) (lf 15906250925)) (node (lf 118211661586583) (lf 16577511494) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 108862389141536) (lf 2072701) (lf 2072701))) (node (node (lf 101715631349909) (lf 783720902490964012) (lf 101715631349909) (lf 101715631349909)) (node (lf 466967) (lf 954846690329395224) (lf 466967) (lf 466967)) (node (lf 69825498701855) (lf 1062939681140015112) (lf 69825498701855) (lf 69825498701855)) (node (lf 3547567) (lf 11409358890) (lf 3547567) (lf 3547567))) (node (node (lf 122606218076311) (lf 105562445185088) (lf 122606218076311) (lf 122606218076311)) (node (lf 16980074653) (lf 9150449844055423057960) (lf 16980074653) (lf 16980074653)) (node (lf 15906726115) (lf 5903651739295679725588) (lf 15906726115) (lf 15906726115)) (node (lf 3440955) (lf 15973711982) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1006706695) (lf 11678081070) (lf 1006706695) (lf 1006706695)) (node (lf 26940786647049) (lf 139648178307096) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 806237801317482510) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712114389) (lf 990888685379911706) (lf 16712114389) (lf 16712114389))) (node (node (lf 86321931657363) (lf 954848892238331932) (lf 86321931657363) (lf 86321931657363)) (node (lf 96218744414351) (lf 116560715481146) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526426882073) (lf 17181892736) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980549853) (lf 990910676015448096) (lf 16980549853) (lf 16980549853))) (node (node (lf 32437673631771) (lf 810743599766863918) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564823) (lf 9150341751067296202780) (lf 1564823) (lf 1564823)) (node (lf 70925010329633) (lf 891787499989942280) (lf 70925010329633) (lf 70925010329633)) (node (lf 3244303) (lf 999892582744703018) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293663) (lf 1026930679290298440) (lf 53330676293663) (lf 53330676293663)) (node (lf 1135012671294636188) (lf 9371981909726180720680) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 1135037413930598572) (lf 720657311219318804) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3359063) (lf 122060556337246) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205143286557491204) (lf 15301959780) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 828759099802173604) (lf 139648446742556) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5839167571) (lf 135803645935642) (lf 5839167571) (lf 5839167571)) (node (lf 2023639) (lf 1062958374045925402) (lf 2023639) (lf 2023639))) (node (node (lf 7822230218758660702340) (lf 864777999202385950) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416622121) (lf 138551887888456) (lf 35737416622121) (lf 35737416622121)) (node (lf 136903762043033) (lf 135805659873390) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445881521099733975230) (lf 990888686051000356) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 18143888236565) (lf 864790093830291508) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622761) (lf 9150449837458353291292) (lf 12416622761) (lf 12416622761)) (node (lf 130307497681061) (lf 6493992582353198022670) (lf 130307497681061) (lf 130307497681061)) (node (lf 3293467) (lf 8781623053369664536624) (lf 3293467) (lf 3293467))) (node (node (lf 864779649745649816) (lf 1135023667417153620) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819325087) (lf 9150611975841031946284) (lf 12819325087) (lf 12819325087)) (node (lf 1144045712696983726) (lf 7305703368091958116372) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3391845)))) (node (node (node (node (lf 1161947396767268868) (lf 3424633) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 125906229436579) (lf 138547794247776) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953460897) (lf 963886874932985940) (lf 12953460897) (lf 12953460897)) (node (lf 2023669) (lf 1071971070456479764) (lf 2023669) (lf 2023669))) (node (node (lf 368669) (lf 878304192119652376) (lf 368669) (lf 368669)) (node (lf 26941055131685) (lf 126455112319016) (lf 26941055131685) (lf 26941055131685)) (node (lf 990910679573217428) (lf 135803646066730) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8389615675) (lf 936838893184253984) (lf 8389615675) (lf 8389615675))) (node (node (lf 48929945329673) (lf 900827139132686376) (lf 48929945329673) (lf 48929945329673)) (node (lf 1482805) (lf 136354877866086) (lf 1482805) (lf 1482805)) (node (lf 139103053766869) (lf 1062934183581794312) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249067201) (lf 96768432144426) (lf 17249067201) (lf 17249067201))) (node (node (lf 86441664369572614550798358) (lf 963877535123947578) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16845856939) (lf 9150620975343705309214) (lf 16845856939) (lf 16845856939)) (node (lf 57731273498665) (lf 15838855182) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244337) (lf 1933520) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766243) (lf 1135043458626453624) (lf 11342766243) (lf 11342766243)) (node (lf 118210990497927) (lf 806222407751811080) (lf 118210990497927) (lf 118210990497927)) (node (lf 2007157) (lf 990882088310046746) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 1134990678310223896) (lf 14161191059) (lf 14161191059)) (node (lf 26941189349391) (lf 102266258800686) (lf 26941189349391) (lf 26941189349391)) (node (lf 9076770979996205891734) (lf 16577658968) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 208915598884980) (lf 122056528871456) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 119309428007061) (lf 900827139401121836) (lf 119309428007061) (lf 119309428007061)) (node (lf 319511) (lf 9150548914451132366872) (lf 319511) (lf 319511)) (node (lf 1576329145255452702) (lf 990888684171952136) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 3227913) (lf 936857585553293354) (lf 3227913) (lf 3227913))) (node (node (lf 122608365592719) (lf 1035933476740448320) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953428125) (lf 900812290893873192) (lf 12953428125) (lf 12953428125)) (node (lf 16846282987) (lf 7969687075554907602964) (lf 16846282987) (lf 16846282987)) (node (lf 3440961) (lf 130856782774366) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134560903) (lf 12483387450) (lf 10134560903) (lf 10134560903)) (node (lf 89462576903014139050622984) (lf 95667980976156) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 972891882211819656) (lf 1153019920428040206) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16980549813) (lf 108861986488346) (lf 16980549813) (lf 16980549813))) (node (node (lf 117110136283283) (lf 107212853477404) (lf 117110136283283) (lf 117110136283283)) (node (lf 131403384971407) (lf 138550948364346) (lf 131403384971407) (lf 131403384971407)) (node (lf 66526426865737) (lf 135805659644014) (lf 66526426865737) (lf 66526426865737)) (node (lf 70927023726687) (lf 999920074293493792) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1270046982634954770) (lf 954858787842981934) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 2023575) (lf 7379472334386467536924) (lf 2023575) (lf 2023575)) (node (lf 12987084341976450662432) (lf 999873891047030792) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3178773) (lf 14765391920) (lf 3178773) (lf 3178773))) (node (node (lf 53330676293657) (lf 1135017066589290568) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592287) (lf 783720899605282860) (lf 4362592287) (lf 4362592287)) (node (lf 201218077802542) (lf 936838892378947604) (lf 201218077802542) (lf 201218077802542)) (node (lf 3162463) (lf 130855843250280) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9740205152083657170948) (lf 16644137080) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 828759099802157192) (lf 109961766567966) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14698602707) (lf 1112511164086730778) (lf 14698602707) (lf 14698602707)) (node (lf 66527500640313) (lf 114359544905754) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2080579607) (lf 86870747512862) (lf 2080579607) (lf 2080579607)) (node (lf 1369129474381430828) (lf 136353669906516) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 136903761928345) (lf 5682236760618164142088) (lf 136903761928345) (lf 136903761928345)) (node (lf 70927023841401) (lf 13959987236) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88521223397525) (lf 963869285632622644) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526425) (lf 9150485866255372320796) (lf 12953526425) (lf 12953526425)) (node (lf 129757741858980) (lf 936842190511226894) (lf 129757741858980) (lf 129757741858980)) (node (lf 3440927) (lf 1071977669405294640) (lf 3440927) (lf 3440927))) (node (node (lf 1335331) (lf 117660831187030) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 9372080991117006307372) (lf 17114325151) (lf 17114325151)) (node (lf 17248936145) (lf 8191147083631627206676) (lf 17248936145) (lf 17248936145)) (lf 3457383)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 1035953271707844708) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197695649) (lf 1117010363385905238) (lf 141300197695649) (lf 141300197695649)) (node (lf 2007219) (lf 120956212019220) (lf 2007219) (lf 2007219))) (node (node (lf 148437156880390) (lf 954846693215076376) (lf 148437156880390) (lf 148437156880390)) (node (lf 97318390292645) (lf 95669054717996) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761367) (lf 1153019922307088426) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 936842191719186464) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054252200188107210760) (lf 107213658783784) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416622757) (lf 139654620758136) (lf 12416622757) (lf 12416622757)) (node (lf 138553297944788) (lf 87970057289736) (lf 138553297944788) (lf 138553297944788)) (node (lf 17249018049) (lf 8191147095726255112234) (lf 17249018049) (lf 17249018049))) (node (node (lf 105014166282395) (lf 1116999922454822970) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953542829) (lf 9371720700947792756776) (lf 12953542829) (lf 12953542829)) (node (lf 66527500738633) (lf 972891878251495438) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391797) (lf 122060286967896) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 10470121500) (lf 2483101701) (lf 2483101701)) (node (lf 11745419427) (lf 1144052856904466556) (lf 11745419427) (lf 11745419427)) (node (lf 1035937878814244998) (lf 806234502379896840) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8121131061) (lf 93468823470106) (lf 8121131061) (lf 8121131061))) (node (node (lf 7748434236364146507923) (lf 711654512359882780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61026049810447) (lf 11677728814) (lf 61026049810447) (lf 61026049810447)) (node (lf 53332287348821) (lf 16577708126) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980599021) (lf 140748226822176) (lf 16980599021) (lf 16980599021))) (node (node (lf 119309428007049) (lf 1026927928967725100) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564857) (lf 711654509474201628) (lf 1564857) (lf 1564857)) (node (lf 140202699579551) (lf 13959757832) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178765) (lf 114360618647594) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140627843104910) (lf 1135012668542779456) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16980025517) (lf 963862685677174824) (lf 16980025517) (lf 16980025517)) (node (lf 9224444023324234498218) (lf 8781343814799604269076) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3211591) (lf 17180917864) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 13422911560) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824421) (lf 109961632350236) (lf 97318121824421) (lf 97318121824421)) (node (lf 118761216090248) (lf 135803645886484) (lf 118761216090248) (lf 118761216090248)) (node (lf 9298276040562678857908) (lf 122056126218266) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 99516071190661) (lf 1116978478823964700) (lf 99516071190661) (lf 99516071190661)) (node (lf 8781505959783715651750) (lf 136352327729216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769369) (lf 16577691752) (lf 66526963769369) (lf 66526963769369)) (node (lf 115457138711704186634616894) (lf 936842191987621924) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 120407194837147) (lf 1026916381881040942) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825639465) (lf 9371720694350722990108) (lf 3825639465) (lf 3825639465)) (node (lf 15504023779) (lf 990873291411587086) (lf 15504023779) (lf 15504023779)) (node (lf 3408153) (lf 130853695766576) (lf 3408153) (lf 3408153))) (node (node (lf 10625756967207516225560) (lf 963886877818667092) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523341883) (lf 9371810775139363586092) (lf 8523341883) (lf 8523341883)) (node (lf 17114718443) (lf 6494019607249497178132) (lf 17114718443) (lf 17114718443)) (node (lf 3318163) (lf 129757137797208) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110511187370117) (lf 17046790270) (lf 110511187370117) (lf 110511187370117)) (node (lf 1342097980676988962) (lf 136350046027806) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1744981) (lf 1112519960179884058) (lf 1744981) (lf 1744981)) (node (lf 113643491687329514818043960) (lf 1062968269650722842) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10671562903) (lf 1134993976845107230) (lf 10671562903) (lf 10671562903)) (node (lf 11879702697) (lf 126458199326806) (lf 11879702697) (lf 11879702697)) (node (lf 1117012018962432152) (lf 6051198663690790535176) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 70927023808577) (lf 11006705700) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 121506572230805) (lf 1026919680415924276) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711622809) (lf 1144000075715575836) (lf 16711622809) (lf 16711622809)) (node (lf 1892455) (lf 936845489046159374) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 13960265798) (lf 3195173) (lf 3195173))) (node (node (lf 15235063971) (lf 1117010364661170262) (lf 15235063971) (lf 15235063971)) (node (lf 11806208975238511067168) (lf 9150620984139798331438) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15906513073) (lf 13959856148) (lf 15906513073) (lf 15906513073)) (lf 3162479)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855906) (lf 1144039659006836836) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 9371981935014948159574) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 87971265249306) (lf 2023603) (lf 2023603))) (node (node (lf 86871016292486) (lf 83572212629528) (lf 86871016292486) (lf 86871016292486)) (node (lf 130303739125925) (lf 116559775957036) (lf 130303739125925) (lf 130303739125925)) (node (lf 122610110881991) (lf 120958090633264) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114816699) (lf 96767761055776) (lf 17114816699) (lf 17114816699))) (node (node (lf 88520954929289) (lf 1134999474403246120) (lf 88520954929289) (lf 88520954929289)) (node (lf 16443154597) (lf 7896107267041817853976) (lf 16443154597) (lf 16443154597)) (node (lf 138553297895580) (lf 90169080578056) (lf 138553297895580) (lf 138553297895580)) (node (lf 3318163) (lf 13960036394) (lf 3318163) (lf 3318163))) (node (node (lf 105014166282383) (lf 900827140743299136) (lf 105014166282383) (lf 105014166282383)) (node (lf 12550840477) (lf 9297942731852075089960) (lf 12550840477) (lf 12550840477)) (node (lf 13282196222757368004680) (lf 999920073085534222) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359031) (lf 140751984918616) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074084997) (lf 11275427880) (lf 11074084997) (lf 11074084997)) (node (lf 15503515783) (lf 105563317338136) (lf 15503515783) (lf 15503515783)) (node (lf 48933166964745) (lf 135798813687816) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564533) (lf 96767358402586) (lf 7852564533) (lf 7852564533))) (node (node (lf 46732801187861) (lf 783712106397941788) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524510351) (lf 139649654702126) (lf 97318524510351) (lf 97318524510351)) (node (lf 66526963769431) (lf 2023660) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304224653533) (lf 999913477223727136) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 7969822186296669536392) (lf 1116999921515298860) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564851) (lf 7379454319987958022172) (lf 1564851) (lf 1564851)) (node (lf 139652943757470) (lf 9127657480) (lf 139652943757470) (lf 139652943757470)) (node (lf 3293453) (lf 9445705836725881471018) (lf 3293453) (lf 3293453))) (node (node (lf 35736342749213) (lf 954873081494143048) (lf 35736342749213) (lf 35736342749213)) (node (lf 1135012671697354924) (lf 1144006672785342504) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 16980484325) (lf 936836693355659284) (lf 16980484325) (lf 16980484325)) (node (lf 3342663) (lf 1071971073811923014) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7305658333200028598407) (lf 14362435670) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318121808009) (lf 125354795368476) (lf 97318121808009) (lf 97318121808009)) (node (lf 1794187) (lf 1112485875318915098) (lf 1794187) (lf 1794187)) (node (lf 974935) (lf 140747824168986) (lf 974935) (lf 974935))) (node (node (lf 117110136283269) (lf 756691608145297438) (lf 117110136283269) (lf 117110136283269)) (node (lf 8781505959233624260750) (lf 13422559304) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136903762043093) (lf 1153057309192093790) (lf 136903762043093) (lf 136903762043093)) (node (lf 141304358756543) (lf 96768029491236) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8043618172539944263818) (lf 1135002772938129454) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120705081) (lf 837755299040804892) (lf 8120705081) (lf 8120705081)) (node (lf 8634112179769926238370) (lf 990876589946519566) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162395) (lf 972891880533196848) (lf 3162395) (lf 3162395))) (node (node (lf 106113677910169) (lf 1026937272601968724) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575599) (lf 963864884700430380) (lf 12953575599) (lf 12953575599)) (node (lf 17114718383) (lf 990885386442326036) (lf 17114718383) (lf 17114718383)) (node (lf 3440993) (lf 1153043565162528862) (lf 3440993) (lf 3440993)))) (node (node (node (lf 900803497552822404) (lf 756688309610414104) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 102816082665643) (lf 95668786282536) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510599237843) (lf 129754385874976) (lf 121510599237843) (lf 121510599237843)) (node (lf 141303956054201) (lf 120956614672410) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14429642899) (lf 878296496611885096) (lf 14429642899) (lf 14429642899)) (node (lf 12953460905) (lf 15301640288) (lf 12953460905) (lf 12953460905)) (node (lf 16846135515) (lf 8191020976244990836744) (lf 16846135515) (lf 16846135515)) (node (lf 70926889394241) (lf 990900780679086116) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 14832378013) (lf 1135006071473012788) (lf 14832378013) (lf 14832378013)) (node (lf 11584834533905444192282) (lf 9372062967922403770396) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 131407143297191) (lf 792711606722494478) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195179) (lf 13288407110) (lf 3195179) (lf 3195179))) (node (node (lf 1351717) (lf 1144031962425442390) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268019740704) (lf 9371981922920320254016) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 130857723101360) (lf 9932963860) (lf 130857723101360) (lf 130857723101360)) (lf 3285391))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (node (lf 88253503491431971867082756) (lf 126456924258400) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744801) (lf 8486529204579442917448) (lf 141300197744801) (lf 141300197744801)) (node (lf 958547) (lf 972891878654148628) (lf 958547) (lf 958547))) (node (node (lf 1171595) (lf 810731505138958360) (lf 1171595) (lf 1171595)) (node (lf 8633913990596238000266) (lf 117659019165736) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134704738771093) (lf 129754385907748) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153058410315055288) (lf 1153006175592972314) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1253401) (lf 837761898996252712) (lf 1253401) (lf 1253401)) (node (lf 1532083) (lf 126459138850916) (lf 1532083) (lf 1532083)) (node (lf 14698569883) (lf 990876589543866376) (lf 14698569883) (lf 14698569883)) (node (lf 141304359002305) (lf 120957285761060) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 52229017165851) (lf 900822189384204346) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819325083) (lf 9371720695450234617886) (lf 12819325083) (lf 12819325083)) (node (lf 9076870067985174806694) (lf 14765113358) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440943) (lf 1802448) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 1144040758518464614) (lf 1368103) (lf 1368103)) (node (lf 1468220762355195910) (lf 9150621013826612281444) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1859763) (lf 6493992588950267789338) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 1035935126880305176) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 136350985551916) (lf 15906218149) (lf 15906218149)) (node (lf 122609976533143) (lf 1704115) (lf 122609976533143) (lf 122609976533143)) (node (lf 1711438235534573684) (lf 13959954464) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 119307817394325) (lf 810742500255236140) (lf 119307817394325) (lf 119307817394325)) (node (lf 417815) (lf 9150539907251877609496) (lf 417815) (lf 417815)) (node (lf 69825364418591) (lf 93467615510536) (lf 69825364418591) (lf 69825364418591)) (node (lf 3383707) (lf 15839084586) (lf 3383707) (lf 3383707))) (node (node (lf 105014032031887) (lf 107215269396544) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953493677) (lf 9298023796645367906344) (lf 12953493677) (lf 12953493677)) (node (lf 16846266603) (lf 6493947549655459119124) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 17181671552) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 13087653934) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128485) (lf 86871887822876) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502125705) (lf 12013649934) (lf 119310502125705) (lf 119310502125705)) (node (lf 16712114357) (lf 8191147086930162090010) (lf 16712114357) (lf 16712114357))) (node (node (lf 99516071190675) (lf 963856091493089308) (lf 99516071190675) (lf 99516071190675)) (node (lf 131403384971431) (lf 117660227125306) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332287332425) (lf 135802974437446) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980484317) (lf 972865487422292000) (lf 16980484317) (lf 16980484317))) (node (node (lf 32437539397651) (lf 864786795295408174) (lf 32437539397651) (lf 32437539397651)) (node (lf 2023615) (lf 9371702679952213475356) (lf 2023615) (lf 2023615)) (node (lf 70925010280481) (lf 114358336946184) (lf 70925010280481) (lf 70925010280481)) (node (lf 3260687) (lf 108863462883376) (lf 3260687) (lf 3260687))) (node (node (lf 35736342732825) (lf 1035937874786959432) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564735) (lf 9298275998224501112872) (lf 1564735) (lf 1564735)) (node (lf 1957999) (lf 1062937482922033172) (lf 1957999) (lf 1957999)) (node (lf 3424599) (lf 14765654120) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205152082650513412) (lf 15302418532) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 792726454291169416) (lf 92369580261406) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14430150867) (lf 972875936138199066) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 8781541976481743814682) (lf 2039929) (lf 2039929))) (node (node (lf 7822230220957683957892) (lf 900806796221415454) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416605737) (lf 139651399532616) (lf 35737416605737) (lf 35737416605737)) (node (lf 136903762026697) (lf 140753327513728) (lf 136903762026697) (lf 136903762026697)) (node (lf 9445881518900173848766) (lf 8191147092427720228900) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 2214830107) (lf 900818890849321012) (lf 2214830107) (lf 2214830107)) (node (lf 12416622745) (lf 9371810766343270563868) (lf 12416622745) (lf 12416622745)) (node (lf 134706081079461) (lf 90169483231246) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326235) (lf 999920075367235632) (lf 3326235) (lf 3326235))) (node (node (lf 105563922088092) (lf 1144030862913814612) (lf 105563922088092) (lf 105563922088092)) (node (lf 17114325179) (lf 9150620983040286703660) (lf 17114325179) (lf 17114325179)) (node (lf 17248936173) (lf 936845489448812564) (lf 17248936173) (lf 17248936173)) (lf 3539301)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 139647305891936) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559281) (lf 9150548947436481200212) (lf 17248559281) (lf 17248559281)) (node (lf 2056437) (lf 1153035863749296148) (lf 2056437) (lf 2056437))) (node (node (lf 147337511141380) (lf 864774700667502616) (lf 147337511141380) (lf 147337511141380)) (node (lf 3288703019) (lf 136350717116456) (lf 3288703019) (lf 3288703019)) (node (lf 1098997070630109332) (lf 98417700044842) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8523833403) (lf 7969732118148251156512) (lf 8523833403) (lf 8523833403))) (node (node (lf 48930482233353) (lf 954855489308098600) (lf 48930482233353) (lf 48930482233353)) (node (lf 11363716797751741530148) (lf 138553901154406) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 121510733455517) (lf 8781343808202534502408) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249050873) (lf 936845490925207594) (lf 17249050873) (lf 17249050873))) (node (node (lf 86441664369572614550765582) (lf 102263910301754) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16845856923) (lf 6420241649148895789096) (lf 16845856923) (lf 16845856923)) (node (lf 66527500755017) (lf 130851414065166) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260721) (lf 15973613678) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1089541) (lf 3309953) (lf 1089541) (lf 1089541)) (node (lf 11745435815) (lf 1144050654123114616) (lf 11745435815) (lf 11745435815)) (node (lf 127008023044231) (lf 666607519627640840) (lf 127008023044231) (lf 127008023044231)) (node (lf 8389599349) (lf 8191093043734633545754) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403111059) (lf 1135014318682636312) (lf 10403111059) (lf 10403111059)) (node (lf 61026184060971) (lf 109962840309806) (lf 61026184060971) (lf 61026184060971)) (node (lf 9076798002144061472918) (lf 1802419) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 208915800236148) (lf 10738270240) (lf 208915800236148) (lf 208915800236148))) (node (node (lf 101715631349897) (lf 954857688331354156) (lf 101715631349897) (lf 101715631349897)) (node (lf 974871) (lf 1116976278525444120) (lf 974871) (lf 974871)) (node (lf 12913288357932668993566) (lf 792708308187611144) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3260681) (lf 990900781081739306) (lf 3260681) (lf 3260681))) (node (node (lf 7010483411371519295630) (lf 1035935129564659776) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980123821) (lf 8412616109902717845544) (lf 16980123821) (lf 16980123821)) (node (lf 16040943787) (lf 990876590349172756) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 140752387571806) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 13087752250) (lf 11208302727) (lf 11208302727)) (node (lf 89464347826477860678582308) (lf 98966515908636) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 114362699792520) (lf 1112473780288176148) (lf 114362699792520) (lf 114362699792520)) (node (lf 16443547861) (lf 13959905306) (lf 16443547861) (lf 16443547861))) (node (node (lf 86321931657349) (lf 1026906486276390940) (lf 86321931657349) (lf 86321931657349)) (node (lf 131403384938639) (lf 109964048269376) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526426865689) (lf 140754065948800) (lf 66526426865689) (lf 66526426865689)) (node (lf 69827243663455) (lf 120957017325600) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1270046982769172498) (lf 963865987097739310) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 9076653869361316282518) (lf 7822194192156302082076) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1585337444088872992) (lf 129751499735048) (lf 1585337444088872992) (lf 1585337444088872992)) (node (lf 3227925) (lf 122057602613296) (lf 3227925) (lf 3227925))) (node (node (lf 10625612834976808796184) (lf 1135017070347386952) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523358271) (lf 8486285994806401679404) (lf 8523358271) (lf 8523358271)) (node (lf 201219084509230) (lf 990882087907393556) (lf 201219084509230) (lf 201219084509230)) (node (lf 3211615) (lf 1153052360450244718) (lf 3211615) (lf 3211615)))) (node (node (node (lf 92919001325703) (lf 16644595832) (lf 92919001325703) (lf 92919001325703)) (node (lf 1400875) (lf 116558836432926) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 135800021647386) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950943320) (lf 990910675612794906) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5838675991) (lf 1026907585788018718) (lf 5838675991) (lf 5838675991)) (node (lf 1369129474381430824) (lf 138552693194836) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1117012018962530504) (lf 78074452492296) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 70927023841377) (lf 118758262374436) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10805813403) (lf 963877534721294388) (lf 10805813403) (lf 10805813403)) (node (lf 16711688377) (lf 963856088607408156) (lf 16711688377) (lf 16711688377)) (node (lf 134155788370084) (lf 7969759129850410778638) (lf 134155788370084) (lf 134155788370084)) (node (lf 3178785) (lf 999895881279586352) (lf 3178785) (lf 3178785))) (node (node (lf 2885984291) (lf 1026938372113596502) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 864786792409727022) (lf 1581121) (lf 1581121)) (node (lf 16040730801) (lf 792714905257377812) (lf 16040730801) (lf 16040730801)) (lf 3539303)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 125905424130181) (lf 1117018065000661092) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197630113) (lf 1144031961552781398) (lf 141300197630113) (lf 141300197630113)) (node (lf 2056439) (lf 1153042460819062804) (lf 2056439) (lf 2056439))) (node (node (lf 148437157003279) (lf 954870333587488792) (lf 148437157003279) (lf 148437157003279)) (node (lf 11879686315) (lf 102266124582956) (lf 11879686315) (lf 11879686315)) (node (lf 52232775721031) (lf 12013928496) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980598971) (lf 7969759139746015428640) (lf 16980598971) (lf 16980598971))) (node (node (lf 88520954929301) (lf 1026927928699289640) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416622741) (lf 139654889193596) (lf 12416622741) (lf 12416622741)) (node (lf 121510666338460) (lf 936836692550352904) (lf 121510666338460) (lf 121510666338460)) (node (lf 1157564759124410560) (lf 792726999885283370) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 122606352326811) (lf 1135009370007896122) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953542813) (lf 783718700582027304) (lf 12953542813) (lf 12953542813)) (node (lf 66527500738601) (lf 120960238862350) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473717) (lf 14496366680) (lf 3473717) (lf 3473717)))) (node (node (node (lf 172037) (lf 13087506460) (lf 172037) (lf 172037)) (node (lf 15503515811) (lf 85772107743256) (lf 15503515811) (lf 15503515811)) (node (lf 1035945575395639430) (lf 12013600776) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389566565) (lf 936842191316533274) (lf 8389566565) (lf 8389566565))) (node (node (lf 1220629) (lf 756690508633669660) (lf 1220629) (lf 1220629)) (node (lf 91277957943850287122169894) (lf 125356003328046) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 66526426882133) (lf 1466472) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980599005) (lf 936857584882204704) (lf 16980599005) (lf 16980599005))) (node (node (lf 6789122479188201341064) (lf 1035922481624170540) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515687) (lf 9371657643955939688476) (lf 1515687) (lf 1515687)) (node (lf 139652943790294) (lf 118756383326216) (lf 139652943790294) (lf 139652943790294)) (node (lf 3195149) (lf 129756332113962) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627843072142) (lf 1135014321366990912) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980025501) (lf 9150548923247225389096) (lf 16980025501) (lf 16980025501)) (node (lf 15906726117) (lf 6051252713483388846100) (lf 15906726117) (lf 15906726117)) (node (lf 3227975) (lf 15973843054) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355835527) (lf 13423370312) (lf 13355835527) (lf 13355835527)) (node (lf 92919941079177) (lf 116558702215196) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794243) (lf 1112511163684077588) (lf 1794243) (lf 1794243)) (node (lf 991351) (lf 10335617050) (lf 991351) (lf 991351))) (node (node (lf 117108257235077) (lf 1134992877333479452) (lf 117108257235077) (lf 117108257235077)) (node (lf 8781442908838841073806) (lf 138551351017536) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 66526426767385) (lf 16577822940) (lf 66526426767385) (lf 66526426767385)) (node (lf 115457101795695841518534718) (lf 7969759141945038684196) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 120409073901723) (lf 1035923581135798318) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639449) (lf 783712103512260636) (lf 3825639449) (lf 3825639449)) (node (lf 15369789603) (lf 666610817155891214) (lf 15369789603) (lf 15369789603)) (node (lf 3424537) (lf 140749300564016) (lf 3424537) (lf 3424537))) (node (node (lf 10625756967207516209176) (lf 963886881576763476) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341871) (lf 7896107278036934131756) (lf 8523341871) (lf 8523341871)) (node (lf 16040943791) (lf 93468420816916) (lf 16040943791) (lf 16040943791)) (node (lf 3342687) (lf 1153042465382465624) (lf 3342687) (lf 3342687)))) (node (node (node (lf 110512261111941) (lf 17047249022) (lf 110512261111941) (lf 110512261111941)) (node (lf 1342104577880981547) (lf 138549069316126) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1531272257522515988) (lf 16577200160) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 113643749955258445145505848) (lf 8781623041275036631066) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10268893319) (lf 1144001176099864606) (lf 10268893319) (lf 10268893319)) (node (lf 12953460911) (lf 136353804124246) (lf 12953460911) (lf 12953460911)) (node (lf 1117012018828214424) (lf 81372987424776) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 70927023611969) (lf 15839035428) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 14832345243) (lf 1026927929504596020) (lf 14832345243) (lf 14832345243)) (node (lf 1531963) (lf 8486529180390187106332) (lf 1531963) (lf 1531963)) (node (lf 61029942616135) (lf 7969786151448175050766) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424553) (lf 118760544075846) (lf 3424553) (lf 3424553))) (node (node (lf 11476983971) (lf 1117010368419266646) (lf 11476983971) (lf 11476983971)) (node (lf 11806492703664705568816) (lf 8486466149786613104704) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 17248690353) (lf 118757188632596) (lf 17248690353) (lf 17248690353)) (lf 3211631)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 1144039662764933220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1859779) (lf 1117019159478976608) (lf 1859779) (lf 1859779)) (node (lf 2056419) (lf 7969714100451206758426) (lf 2056419) (lf 2056419))) (node (node (lf 95667109314694) (lf 107212585041944) (lf 95667109314694) (lf 95667109314694)) (node (lf 15906218155) (lf 117659287601196) (lf 15906218155) (lf 15906218155)) (node (lf 122610110881943) (lf 120958091190320) (lf 122610110881943) (lf 122610110881943)) (node (lf 16846250171) (lf 7969786161343779700768) (lf 16846250171) (lf 16846250171))) (node (node (lf 119307817394327) (lf 1135014319756378152) (lf 119307817394327) (lf 119307817394327)) (node (lf 16443154581) (lf 900803494800850968) (lf 16443154581) (lf 16443154581)) (node (lf 1826911) (lf 990882087102087176) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 118758665027626) (lf 3416479) (lf 3416479))) (node (node (lf 122606352326799) (lf 954868683447631936) (lf 122606352326799) (lf 122606352326799)) (node (lf 16980074677) (lf 9371729708147047514152) (lf 16980074677) (lf 16980074677)) (node (lf 13282128667113555558440) (lf 120955809366030) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424567) (lf 14899970142) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 13087604776) (lf 11074183301) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 109961363914776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 129754385678344) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852433461) (lf 7305703371390492999706) (lf 7852433461) (lf 7852433461))) (node (node (lf 83417800140907063963435012) (lf 810733704162213916) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318524477583) (lf 109963242962996) (lf 97318524477583) (lf 97318524477583)) (node (lf 53332287348761) (lf 15973376110) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249050845) (lf 114359947558944) (lf 17249050845) (lf 17249050845))) (node (node (lf 7969822190145161576584) (lf 1135001673426501676) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1466535) (lf 756690505747988508) (lf 1466535) (lf 1466535)) (node (lf 1144036915530088606) (lf 15838806024) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3326221) (lf 120957688414250) (lf 3326221) (lf 3326221))) (node (node (lf 53328528793629) (lf 963880280748900424) (lf 53328528793629) (lf 53328528793629)) (node (lf 1135012671697354908) (lf 8486529186987256873000) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 15906676909) (lf 7969714097152671875092) (lf 15906676909) (lf 15906676909)) (node (lf 3391829) (lf 999920076843630662) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 14362894422) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 126454307012636) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925259) (lf 12013748250) (lf 1925259) (lf 1925259)) (node (lf 2040055) (lf 7969885237237047148570) (lf 2040055) (lf 2040055))) (node (node (lf 6641530511650192507012) (lf 783713205909569566) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 125357748158536) (lf 1450033) (lf 1450033)) (node (lf 119311441764505) (lf 15839158376) (lf 119311441764505) (lf 119311441764505)) (node (lf 140203773386943) (lf 7305703376888051138596) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8043618171440365453450) (lf 1135014320159031342) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639529) (lf 9150422815860589019164) (lf 8120639529) (lf 8120639529)) (node (lf 1876069) (lf 1062934183984447502) (lf 1876069) (lf 1876069)) (node (lf 3195163) (lf 120960239140912) (lf 3195163) (lf 3195163))) (node (node (lf 106113677893785) (lf 1026937276360065108) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575583) (lf 9371909854331165917228) (lf 12953575583) (lf 12953575583)) (node (lf 131407411994799) (lf 8191120062033862934548) (lf 131407411994799) (lf 131407411994799)) (node (lf 3490145) (lf 140752253354088) (lf 3490145) (lf 3490145)))) (node (node (node (lf 900812293645844612) (lf 878294296514854936) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 129205167055019) (lf 102265856147496) (lf 129205167055019) (lf 129205167055019)) (node (lf 119311307530389) (lf 135805525032992) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153058410315284696) (lf 1153042461221715994) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10671546503) (lf 783718703467708456) (lf 10671546503) (lf 10671546503)) (node (lf 864788446912544936) (lf 15435874400) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832853147) (lf 666607518621007880) (lf 14832853147) (lf 14832853147)) (node (lf 70926620958785) (lf 129756332064804) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 14832345237) (lf 1135014320561684532) (lf 14832345237) (lf 14832345237)) (node (lf 11585104751532957909034) (lf 7379454321087469649950) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1108016365720846534) (lf 8781442890692871716878) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3260715) (lf 15839313990) (lf 3260715) (lf 3260715))) (node (node (lf 29140078370853) (lf 1144031966183538774) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575601) (lf 963880277863219272) (lf 12953575601) (lf 12953575601)) (node (lf 140753461969072) (lf 15838904340) (lf 140753461969072) (lf 140753461969072)) (lf 3309935))))))
set_option maxRecDepth 524288 in
private def p30489 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c247ac0210022039422e8089010e417c28a80ed0eb2225405d89bd136a23d437b81b90a6a28ca4dec6fd19f6266a44ac9e30dfa267a3acc97d0dfa259216cc83d08ba006400886430c82191432382d912da25d427084e50102259c28a888700c216646a542d98046191c008864304421914320883d08ba008400c875909c21394040851501ca270c44a89dd05b226f282dc5991a45270e82d82031142270c05d8cfb80c233ea82dcc2f1142224c2cc8f06985f02ec6e749ef91621bbc456498b8046006437186e50bba176424f906a8eb3008c32380110c86088432286410c1e197c41e845d13de27e410189eb0a2a1bf437789a113fa3c1c1f0858d0dc617644f945738cbe20f4259833506a20dbc1ba857309ce13744df89a11132262c4f5806107921bf437b81cd13f227f408a86910eae1b8c39085dd0f5a196e3ac894e8ae720f432d837506de0d4419a83330cbe022c04484b30ae622544ea899f09c226f44ec80610dfa1bdc0e689e313ce0454348875707221b8c39089890bba1eb41e4894d0eb30b941fa465b86d20dd41b78351066a0ccc32f808b011212cc443896512da13844b3897100c21bf437b81cd12fa260408a86910ea60e44371872712c617742ec879d06060f244a289790452196c1984573804200441b4837501ca0dbc41e8019096618fc2b9865b211202ec3ac84e10102416c617475986020d4419c83350112021c4d083110f2a1c7c3aa8111037607040d788ea8ae70dbc19b8335107a022c043908120fa26844c5857304521d644a7507d907a420483e908901760084008836906ea039433d836f004600642708081210a266c0308cff0b3226a4843c5550ade15a42df821aa10b004400c837509c2020441e908120fa422405d863f00420da4072835106720cdc19a865f0112021c01284b32116187c2c187f303721c8c4e0908511d9420683e802100220da41ba80e506720cd40448087210206e4843508b866a0ccc0458089072220f483e9089017618fc1a88337010e12cc391898f0ae608a44a887598bb60b72391c301039a04443ac83110e461e62844c37506de0cd432f888f114a41fe44e905f0dee22c434885d90dc541f6010801106d20dd4072836f066a0ccc0458089045641f42b9907f13170cd4199808b0112262c1c8869d0d2e27f437889f8a10f006400888a513e623c405d84e10102271c842c06119d54206010801106d20dd40728019210222944f980bb09c202044e3908380c233da840c02100220da41ba80e506de0cd4199808b011208ac83e8573210241fe83f888b20be1a5c1c8507f817641fa840c33506661174045808913160e4434e8536a0ff0dd419a83330116022400c801109c202042e189c1130e1bdc1c8869d13a141f61ba836f003200444d0888f09c202ec040899b0b8701842c98cfe8ae718fc18083750cf60dbc1a883c906621e74393879306220c3c05d81fd03fe080c44088a120be170c2b9507b8476176c2c250798c821a0283bc3e10d2241d683886e4a0e7188c1a747ef9fc21c943f7419b8042006424f819b020941c622e8089010e00940118019002214e459381dd035d33f6328832099e70cc43ce87270f520fd2675c089010e33ac67e818b19e50b6610182d8a0df139429c506d835e14e2835c23f069d41a60b38dc0a0cf1c8c3ac50658a6a06e2831c3070cc21a743154933926608040ff8974926724cc1018926a0c326a4100892a86430c14190505f913a22b437e888e9e3301844184ee9811628be77482911e3128ae5158a2f0de226c282ec68d06ff0c0c1bf505b80c2215282cc8270f89415e34886e285b3018468e42d785ae0d0c16c50558b52413a829c12720a305ec0f5504f811607cc141504d86e203e409e47518ffa1d4281bc467091d402627f815a9233244c48c84c9121d0ff61e583fd066240243d4456d8cbe40da2adc663046e156c2c041418ada18442b9413982820ce409c4ba597522e8c3798ba484d30cd41a18268a097193c2b4504986e209aa3f9c49d08651c7638e87f2a08f0dbc3435045883610d2821c65f06e61a1a249ca2f14121bdc4d8448d891a184c24950418c1e1884245503f84661612133c267066e09b281ec3730d092c9e07a80f30a7211740164b25964a2c9c59684b5165d40ee06c848ea0730dd4343503786ea1a12592cb23165212dc5924b23897a13245915035810e027a819c23b0aaa1602818c6430cfd40be49b859111f540b639b88190f1540ae043809d013e01fc03e810107d20dc47f85013887e404a3bec8170ef51c6e38d877d04e940a60c290278092024a812c0350492019a3c0c71d0f01408e2d18460a0433fdc13a501f90321df280ec0450129406e02490198562025280bc0951fef3fdc3be50158a0a1182809c04700cd40461578274a01f1904341500d80fe01f41b882648f67205c3d9500b86621e4c804c8270f39401e12e807ea00b1dec40b8734a007012404a50018e6a3ffe40b87409ffb04741a74ffb902e1d727fcc75f1fef20643a14ff58c721aa23efc7e10fbd3fce1e4830304e20dfa067c4650931031606280cf00593fc63318233069d178e33085e30b0f08ec2c34fef846616027f6c4e31fcd3fae119842b0b053fa61a98301040a0c3a7f3c0f909553f9602c84369fc70d4c1fb4fe18aa615e2337c6570cdd) (ReplayFast.packedGroup 6 0x18ac37185d90ab9170e32e865f0c1e19043ac897d0dde26041f086e30dca171c2ec851f12f2033c115858d1fc21f2440187ec89e30c9c4ba865f08ba13c44b383750b321a0432085151f410dee32f864311de0cdc34043278cbe191c1b486808487008c18680110cbe0c9c340864304421914320862d0c1e20f41aa830104a61974121837b0b86278c4ee86ef0406279c1f086e30b8e17644f0830f045616343f7879a8b8720f4129865f064e1a0431686430c821914011830d002208841bd824308ba145430a860f092a008400c85c314321bbc50e83e10dc61b942ec85dd20e208fc07288a1069e30bc0cd893305f610622e1c45d0a2a125432f82030c16170c27689cd0dde27441f090748b87080c18680210022039461789ef07c21b8c783858d07e31764452437b80220c3401089d91402080c30589c109da039444e80bb1b95090e0088355061a0c0432e802109660dec2e189d91402080c18787950e3e1d5430589c109da039482f80ef0176374c088811307e2090a2e1c37b06aa12cc37e88951432080c2e1905f09da2734305c5991de9170e18080ef0176073418988e902210dee22e851513520de61018ef0864f20f41aa830d04a6197424a865f08ba02240438021002212cc199833506720dbc33d83750b86139c072832706f6267c4d2888f0c7e02ec077860b130a196c4dc83790d221b9428f8539019e06bc3e281bb0e4e1d4c0884379933e18fc22e808b0112145470a8daf1bba0de4121465b8cba125422e86cb0a420f5429b82431c31182e045808907221a5c34e89b50dde26e21bdc495004a008422e847300220c340728339066a0ccc32e865b01de1c8c4ec84650c7e02ec1bd861f0c16263c34b9063141a1bc4507460b8c7e0d54180865d0112021c1e482430622355c6d887930e4e1f14067851f031606e4476437b86aa0c040458089072218ac4c785510792090c1888de11b621e4c1bd8727100a182a391c0ef06720cd41998355092a1bdc478872311ce279a391c0ef0e4523c637b88f111ea225434889e691eb0d5439148f1804a1bdc010845d08e60d5422f80230c56157447a85390dca23c247ac6fd0112021c0d788710f3a16f4364479d88ba0cb232dc02500421174239845f0112021c011905f113a41fc3ce432784a61254012802108ba170c273847306ea19ec1b78339066a0ccc41e83550cbe117c044808700460064259865b086e253c193905f113a1e7637b88b10d2218ac372855d0a7216f40d786c9065b05f428b4327866a0ccc1aa83010cba022c04480ef11ea2764193832d112a1bdc08a89e70ea61a4439383910f3a26241e48330929f267c44788f588ca18fc05d889381de044c3aa871f0f7e11e232dc5c309ce0dd433d836f06720cdc19a883d06aa0c3418082530cbe008c00884b311c2088432d84471126267c44789a90c7e02ec077820302260c4c474c4dd0ea9224e0108011061a03941aa849508ba0224043907f01de224c29b81b911d21bdc478c72313cd23a622e84950a6e27645008a0f11da02ec10185271ba123860118011210d196e24a802100220c340728339066a008c110865b20fe2384473c5d9066e0cd4371861f0b01238622e8089010e14dc0dc88e70dee276447088ec91cf279c47b88e1817633aa391c63f01761c8a32dc02100220c34072899f111e26a405d820319e9170e1ba836f066e0cd4199830d04a6197424a865f107a00940118019002212cc04084330b8603bc32d80610fd223844d688ef0442239c4d448e180c20064012843306720cdc19a845d0112021c4708537037223a44778a050dee289a477c5550b0523a61868023002208844748599143a1bdc50048e98112021c6788d0b1a9a348c0c5820311dd239e101905a91c30cdc19a833306aa0c040458089112628140e686fd022a288c3a986910e4e0e44371879d132617741e4895704520cc2449c5d90b091fa62c984231a89196e1aa8301011602244cd89c10dfa1bdc0e689cd13a21a441c886e3130e17642ee83c9138e252c11582e519e5170e24a8019004a10cc447905f113a224c37b88b10d221b8c2ec88a50b26108c78c8d448ae71eac26ec81f0f290cbe34e86e4865b0ce419a8089010e06ec0e081af11d10c9e115822913c241ec4a6424386aa0c04124824320160c4a16cc7270f3a0cc2129c65f05b21a042b9832b064e0da41ba836f06a20cd441e825309ce13844ea896d134222644f5863f01761bf437b81cd13f227f418886910f2a1b8c38f85dd0f56196a129c65f05b21a042b9832d06560dd41b78351066a20f400c801101020cbc26e89a1113227ac4df86fd0dee073403089f913fa1a4437185dd0bb2253c4f982e50b260fd412987ad101e1dda197c65f0d020da41ba802100220394197897113b222742e189c0865f197c340837509e20da41b78339066a022404388f5065e259444386f701da260483288e0865f0044010865f0d020da41ba80e506de0cbc4cf888f1336170e05d9082865f0044010865f0d020da41ba80e5065e0cb41958339066a022404386f70fd203b42e188e920ca279a3f4c6f706ea0d4419a83330cbe422444988b10b261a4437186e50b8e177424d8535110618ac43c82e50aa207141fa85790f52209c3f445c381da02ec2e1908313a1170e34886e30dca14d447385c30bb2)) (q (ReplayFast.packedGroup 6 0x2252392c7250f35203618083109007198434886e08f7f207c3df465b816e05ac32d4113924e044a3f5c89512851eb61d580de8f270c0405d83108f0f198c4774785830220d23bcc82710111d5e31686310c6a1b241d585bd12e91c9e4018778856f022c04483070d3a0e420cdc86100c21be443882b703360ebc4204513817a05146d742b780c21bfc379819b0a26199c010801109661fb44958909137217041af86910d920ee447a864b01be13cc461825303c9066e030819b127e0adc1fac9b90dfe283a15bc06103361fb428984b30d220adc489889d134a0fd42cb875714010fd6173835f0cae22544b8864d0d920e7c1db85bd131e232c50083c9038e18c41fa86750af31eb42a8c80f10190ade03087ed0d220a2c25986ff12120adc4b2889507a319842c88597135a26a42ec85550b020d0c37142b786be1a44330865708ba12cc182864d0d9216f483089a90b2e18c433a880b0e3e1f942b185510aa618ac4d685d90dc61b841f6849b0a71066e28980610966066c31f87850df20adc1d483930af2235a15bc63f0c0a25741f0866111d20d7c47082b7060218d40ff889511ae0c3c2c883970f26288c4cb87270bb209c41e887a10dc61a241bf478580c2066c31f88e90966144c333878711c222542cb8785140213cc32788e68f0f18fc1d483930af2232a3c2c6610b3616442cb89c1140a28042ec8555085615fa390c0ef01da27ac12988ec8c7f18fc50786ed141918fe37c86f3146515e6474808b10c21be44568997039218144ae82710af2103474c46058116021c17b894e8af3022c17082711e250fc601180190bb2177411f42b782c623a414580230042004410d80df11c20f0c2bc83f107b6198434e86e2833712cc03085130516008c010801107620eac1cc821b01be066c2bc866107c21a4415b86e311820fc44b145798022008406f85790c7e1bcc44e860512e118fe45889810c0b02e40ff8dce8af3232c37988d8856f004401080df0cc20f8434886e3056e22541f885910bb2234a15bc5c706be195c2ec85dd12f225142c8822b05c209c41e882b70f0a1e1c393872110121fac33a86050af10fc60ff88950b22373c05c83f08337004401080610a260ec41d580df073221f448988b712061bcc05c89210d2e0f84348840b0335144e22e85130a2e05fc31f479d90c21bcc43a463f80c2144c22e85150a2e18fc1d883b9110d18fe03086670a2613cc22e85150a2e008c008828b0f3a18fc1d886c7043624fc48e86ff12ca267c484888f137207fc05d82531b6e25560e188e4923b0a2c0118011043612cc48e4927a0ce204a289c061096611f424284830a2605f447886b70d8e249c0f5493f8de61bd44d2492780c2195c011801109660eac1d78399081a1004205821b127e22ec4938881126202e418083590c6a1bcc18889430f2a198438f86e3101617648178674927f0184259893f0de6247648e8912927f3ba404580870966066c170893f112a26044a2894f8bba0b5a49fc08b010e16442cb81411426255450e85d905ad066e0458023003221f44838903124222dc33086e501721b8c0cd85d90bba08fc47f834f04e2314a3bbc77910062042289c08b0046004447885130d6e1b1c3bb887d122622dc37f81c912120eac1d7890311f6086c05c8db7052236e23bbc77711ea24fc4b8889d1262232c05c83af134a071c6dd493f86be1bcc37f88c3075e22ec4408927039202e46dd48c38112021c4b2892b1372223c46183010c6a0e8c05c81c9130a0c446d28795028a1c7c472875507da06bc075811091eb0eac1da888792561bfc498477786be117c01280230516221c18283ab073e23d444e898f134a232c37a81c707920b9c50783f50cc21eb431587210eee24fc19083350dc617640a0855c927f0d7c011801103fa087c2aa8a050b2208ac12748f5860a0a2c044802300221bcc37f89b9111e26144618661039218ac47a8321043e15544d685911b8a05a471148f58cc2022c0448087066a0ce437181af0bba23944a3814504e2386a443c28b0046004410d891d0dfe23d44b28399110d24764b888950b2e0504500488781161bcc47a888712c622fc4c081c90cc20f8437185dd128a09c474d48f583fe22542cb8141119e22840e480b91b6d23c622e85190fda0eb43f488e90752239a474c9130df22472473c8e10f922252470c9710df225f244ac35f0cae0c0431a81ff100b19d418787ef89ba202a3f6c7ed141a1bec4d247ed8df21bfc4da47e992621be449f47c98b22165c3e486f91402238450247c99432238451147c581ea06d61ef81ae836306c41a281b48eb3198483b47578c9216f42b4861f0d91094e1f682528e471c943d74697811219ee8348dae8cb702246e081691c4118fe22e808903020edc28a460b9cfa059c76745c38aaa15a2278c80f0ead094e044808702024192030c06110d9090e05b811080c320f401280190022197c129849504860c9c27884e709d619142198967110e0204340897100c20cdc1b787e912ca25e437b85850bb22602278c3270486094c24a865f107a1174044808712e213c43218681066a0ce41b789650eb21bdc4c085bd0d221b24372879d20d913c6193897112d61254012802108ba11cc32f845f004612cc4ba84f109da221c07785c30d020ccc19a836f12ca1d6437b89810d22) (ReplayFast.packedGroup 6 0x6ec044808b010e21e41f681af06920b4c447889d13d6254444c89a511c62014385888b098a282244cc79d0ea9223e3aa8879037606d435288d911321e74045808707da02240d7834905a6220c44788e3100a1c2c44584bd1151236643c8755036a1a940dd81cd11b2238c445854709aa12fc7ab89f50e162682445c08b010e222a471c8c30112021c0d886610db63d5c402868711612366045808707da02240d7834905a6211243cc45d0a7222ea3aac1b50376117404480870eaa14dc0d888b711d623b443c88f7097e14847b147558eaa06ec22e878511a714ec45d488b9e2235dc15a8f648f0b022404383df020206ba3aac1b50d4a06ec22e80890022008404381c10362230c29b86650eaa1c5c34286450c8e145407288d30f091d563328f570d0e066a0dac6a50376117404480110042021c0da81c10362230c3aa85370cca238c7ab888b03361914323851501ca234c0c088cb0dde2362471c6a508ba1d540da81c10376022404381b10a6e1e6c38b84e108c51d560da82b683831d544d281c111391d564718755111d238e0e68954856f1e7442841b583761a9445d81b50e1a1ea47ab836b056d06d622e8089010e14ec29b849f036921760dd845d1eae201429d88b711da1bbc47b47a987c21c3420c479b83761174044808710c21e6c47188bb0f5220c40e1885d10720f7c40281af093e1c3429b47a991761e6c352845d0f52239c26f85151e99239e22e907107c214da3d4c8bb11c61e6c0dd88e70f5122ee0dd8089010e06c445d485d810e06ec044808b038620e41ef81af075a0e5c1a4810110822134169885d108a12fc1388f1091cf0db446e80d30275238e35288e188ba20d428c88d291bb00940118011003203e459347a98d4a117428a8f5e8f37021c0dd88610d4a117404488510dfa1e743cd81cd03963d5c38b81b1118620c441a853701ea13943d4813a91af02240438d77030a390a469c08902ce39121c0c303028a0e02467c3030701230e044808706720cd40d748058112021c40248c187920f3c471887d11ed1ea6044808701ea06bc1e381b10a3e21d444386590d161b543d488bf904e209245dc839116f022404388b71c8e06146bd48b78112021c0c381891ab122c63f689b0914b197c1b986809143062c0a44895868a1062445c6810335221e044808701ea03440d7884907be3f8c428480587be106419c81ae8f5b004401087ad03d51fae00181488fd30fa41698349035d1f6e024842901261f263db88070e891ebe0458087129d1e863d787b110451e760dd8089004a008c0088019010e1e6c0d8853507da06bc5938861039a20c23cdc839038a21823cac12b00f91d5e41387a08eab071443c41c1838207344764721845e0b4c19a82648e3f062c70e460585c621122e1c2330b0515266dd81671b51144e0b38db48927149c7bd43d18cbe1a02136c65f20f102e6030802300220f441b582fd075e0eac05c85fb0bfe16f4111875904d902e61e883ab07620ebc1cc806105fa0dac3028023002212cc2a486c70d6a16f43ab822304ca09b41a1822f0466106424981310b860c0c289871f109221940458087040a220449b8925017216246f08d57055a37ba38fc8bf1176081446745138022008c11188490a26373c38f88cf0b12234a38fc513017222942c488a08b8700440118223125223044b1888b1326264405c82050b12374a2a4c3d107560ec41d7839900c20bf41b5860508be11740118011096618042e181bb08021d64133826b03fa088c1a5822f046619242f286910dca1b2428f851708c613a438f88c112c60c042a4471f86061e6c424854986b218d418787950e3e1d543ed8549113a1c8405c81108f37232c45f854906b218d418784dd0fb51d6622484628b8701841e882fd07560ebc1b5845f0046004420c834307c20f7413285e5044619242e14697893a14e232dc47d0c55181630280608c7f0f7c20c460587e221b2289c65706b22012249c02100220fd609380de87a301841e883f18cbe0dcc83c43d187a221b20cdc3f109250186030819b07a30fd4430419b87a201844308311056e066c259851307561bcc4908981075e1faa1e8c06110c21bfc3798311056e066c1e88513124216442cb8a27143a155432485bd0ad1144e1d8836d08ba19843ac83e10d22137c12986e30832225428b85eb0d910f461f889090d220f42188c86100c20c441fac6ff10a10fc649f83f48623066c15b80610756077c0ee8399075e20d41f8812708ba12cc26f84e30a2e0c4442a88490f3621021f8c7590f390c46044890f120623742898906856f066c030865709661fb4474863f06da0d7c33083e1110e1fa434b865b056e049c0ee889507e20d3c182862911c21f2424886350cea202c38f879506210fc6030863f03361fb41f082b703ba1814330845d004600641f8431186020c4405e8858856f066c44380610fd21a5c32d87ed0c7e0f8415b86050cc20db422e8089010e008c00c8419035e0bec1e18305069e0fc611f83f10dce1b8c29c861f093a15fa32dc11f0236196a34bc8cb0df2235a32dc65b0d2d1fa644380610fda18fc1f0819b06da23a404480870966077c0c083a9075a046c3f481af112a239a456c5eb0ad52256330845d0c1e1854372898b0a71221e030845d0966145424188f090fb0f9c15b479b8b36))) (q (q (ReplayFast.packedGroup 6 0x1bac05c48c1879a2302030c6eb00c125d614e90548ff7173c29687fb0fa71ff43e94971852a413a4b6c34f024a0c6406f495589fa25524b5c03d03e600b24b3c2bf069d1ffe3ea87fe92cb1b342e74963809a013c1a74869811621a24a7c4f90a711cce019810d00c902163d387328107020c0078084859f011c3b14225808e253a10ec225002a087204fc08700aa0b3c04f495d88d2142a4abc1a3069d255627d862a8ebf20643af48b18b6222c2494c0870a0a06a4494473790321cda4a7c10f087a01924a2c03111dd250e4d389bb0de626ca49fc4f90a2d24de1b581ea9253056c00d809c924f1a6c1fe4921978e2eec3798bc8923b40b4176491385920d3a487c04b120f00ec03d4903821e0192479cad915a21bcc56a44ad8cca119c26d84ac91e3199425648e7801e239a477c24b202523a600e821e91cf007410d479d81ea1e72472c10f00d501b62a1810f03a101ae036800100d5195632a862a8e9f201c3a747c7901e1f1a471c0870a7e14e404e846709b6014c25648e1883e16c423048d98b661d762d8862a839f073c3ae88170edd235e025903491a713e428c47738f4e1dca2d6c5ad0b5618aa461c04300c922ee0bd8516916f00a423048b183f20a22454c41f0c5522762d78460913307cc10d488f824601f2445c43908c51cfe3d3873e8ee31ff43b8477b8ef6205c3c4488789f214ea440c2cd0b5e413a43ec0890156402243cc08700960272434c5af051114fe33286610a7d219633286610a6d217619f86270b0120b60be81ea8ec700c403346b18ffa1d8a33ec6b10d7618aa27ac67d09e9105615082fe880f101c20a834e904b0c2c184802c900b177438b47e98cfa13ca3c8c7d50f211f167e485411f891ebe2d484608f3b01fc03e837102751d560cc819d069d1b9622d85388bab175423046db81fa12aa197c66107ce0cba1fec6610dc90f1e1b9826a8567009422e80110042058c1e382b3062e037c09285191d410ace1598163037e009422e851903ce3a82188ca2b0f5e26d437689b88567022c1e381bf02c600941888ea10db61f1418d82b307ca0f0415483e906860d1c18f85bf07fa179c132879d108a21b441e88650b2e1d521fec1bf02c60f1c01283111d421b6c3e2831f07f91ebe37a86fb14650ace1e381bf02c600941888ea10db61f1418f83fd01160f1c0df8163004a0c4475086db0f8a0c6c15983c10f5e0aa2159c1bf02c60f1c01283111d421b6c3e2831f05660ff67ab83d10d010ace0df8163078e00941888ea10db61f1404580890736021c0dc811706920b4c075831b0dd6009404580871af2327c7898c9d1dca0a444958881124a0d6c15983fc8f8b02240088021010e0efc06f83e5022e06e236dc02506223a841e38163037e022404581a10db61854307831f07220efa3d7c5f11ebd1b6e01283111d420f1c0b181bf0db6197c3cec7070d091e6e049878580ca1d063a088170e511c1e09381ea8db70c440df808b010e35e478987071eae1c5c3d786db1eda0ad44224707837e1a02188c16306211b5e19c833503711a063f6886c878f0f1c0b1845d02d214646f543c782c60224722831188ba1462129c291108106fe4388311078e3d5c0df845d01120044045802110c21bbc43a887d0f5e213442286810a3220d47228f1302d209c41298deb108207741d380de8d03022c1d6884104e23c3a188c871078e3d5c0df802300221c1c188875906d6099c135834b0dae21b434083270c86088c1538f528e5b019c385c8070e591c1e43883c71eae1a9443686d78df22182352c65f208d1a1e18d8266886b197c34343c7882206fa129c839108a21340a28271106a0eb442041bf9d3a00960128871037e0ec412941bf837e094c0dd88e1078e094c0dd8707056e22ea1e3c805107106fe1e38835037e21821e3c253004a0ec443842b788ba14ec3c2853684a70094438825303760224043845d03620adc29b8101035e0f941e383430cca10d428f88c308be1a947ab870b09661274428879b0b8e179438788ef10ca21d4426886d0c62196434786d706ba19cc3bcc77910491e6e04481bb010e094c0d8845d056e14dc385849d020206bc1a186650b0a06ec12982b7086a21d442288690b923d523aac08b010e21e2385c2b70376094c46186a503760224043845d036214dc08081af07ca0f1c28f88c310c2214443a884d0396073432c868f106a20c436a813b105a1c8c44346a58dd6066c05c85738cbe403a21ac0890116021c3f44253856e117446941c18ae620320dac375201d00960e08435134a1e740e08435134a06ec3cd81b50d4a117404480250032021c507870b0de206c446180f5035e3d5c29b83470686094a21ac1bb036a022404384350e1a1f14385c1c108ba23b429d88b6886b06d41b681bb0e1507060da81bb038210d41b6870b88320f8442e4435837606d40e08f570dfa1bbc21a85470d4a117447288b1116e41bc46b44358112021c07a8805035e0fb44dc41c1836a1e6c35281bb08ba02240128019010e07040d888c301ea06bc1a383430dba0f7c29b82538e2e13942f6813f0d0a184c30884ad0b02111421a41c1907211740e288b70a761c3442841b58eaa1c2c12981c10e1a21843aa870b04a607041f081b503763d5c20c86f90a8e0dbc46b88f290f33c5c6be82b51ee51c2e3aa81b50d4a) (ReplayFast.packedGroup 6 0x1d6c3f150b18a0a0572857c02d104a08d41a7469588ce137c47846938d261a54230438387ae0e0a856c00f003a088a168c2d1033a0282855c2af04ed42a631a8674a14f1a3c46750a580ae40d2851c68b0705428638283eb0bba267a84fc6f1213b0f3c1fc509b8bb21b9a1e6c3cd07f142662ea86e29813183430d848e980f13243394bb1817604425d7cc0717662ec42c48bae980f30242cb8591180d3026605858d1811425e37d835d0ce615e62bc83f8a12b1a441fe509389f211822cfc5770b3e1c743dd509187da1ba2847c6e50a6e0fb437147978e4e1e5a82dd05b105d42360cf81e8a11705c427f8516a11313fc0af411f8266047c1a749e393c61ca2843c19f0139421615580a093b3029c4ec508389f214da840c6bd0a2941fe175809720fb3ffc3c4507b8312025a83cc505036d41de2d78e2293ab0ab44ea4d238b5e348a83ac96720e306ac04e506f8a0616cc23044a1894210ca819c10f206541b6158809684f30ddc13c47c180a241143e08432a0d7014420d84470fe541a61ac867093c3061402480a713c1419628c85170c961a4c3155061814e3f9a82fc69d07ce1b8a82dc3e502bd37860238033087e26c44fc8de0a0af061482ac097208f173481fc7ff0e9140f601980451bc21ca47ff8f628f3b1e7403e503b830a207a81ccf6d012d40ce0228f72a0631edc3b049d98092061400689d8a057012c4b387fd205540be1a7902b8252243a810c101095d405609a8121069d1f460b381870a561f3c3e8875f0f6e0524003842692cf02744b39034a01f11cc315500b890235e2804c04b11c1244e1628912a00b12e40e8496787d2259a800c03d0096401a7fec46f11e13fbe0ba80ab02bd3fb627c85149fd708340164fe9866a06ca7f3c18702913f96250834e92af014c02a834e834f069c4ab49e193c205227f1c1f7069d3f8600e8220825b04b408d834e9f930ad44de8ff7012d3f1620d90229ee706242a18f1903a23db63b88746902f05d440b4f6580b60d3a7b1c18501253d7e05380c09e3306240494f0781563ba601d848502560382750c49b08e53a6e0f98295043d388e04490149c37043c70cc04500c9378608480649bbb08bc16a4dd385060a1c1178dd187c60b6a6e7c2ad012937163a8873a9b73191c1b486829b6f125c6be4c018aee30026dac36b04c936c60c58096841308240164daf833e21e26d2c09f0eaa21e26bec577084935e62d385a50c5535660538169114126f614889bc9aaf125c21349bd83de26f26a2c9550c56169c2304d23859a0a2267dc5c50d7a17fa074c9c10e82018a071c0e90026038a67ac5a905320a0a678c5670aca33c2283c5070c5533ce166897499e3255428c85170d66196a675c16913b9327e0c58092993b125c56d4c538ffa01ea617c03903de023c802901093e70ab451587430e6e407c4f9808e8ecb1d943c08274978f40040474b2787ce2c8e34e86e8946715542c04a2b855a400a513c2b52039288e02b82bd2069287604e8053069d286623384aa94270af44ba4a0d825e3ff2504c1f3050d28163e987b894031684100859c93f31ecc39449f588d602d24f9c00504e927be1a789e781f603fc01649e39ffe024a4f0c6b10e8e024a4eec0a7029127663a1809293ab408404c49d18c9e12424e6c1ef04e9271e1bb82869387258c03d49c1808a40624dfc16d105d26f615a827493731e8c3d549b583e200b24b6c03f12d926c62bb8428935b10a44d4c5cd120f1ffc3dd48e1807a097403d482f8156056a413c123120d0b0e1619034903f0114049481d822e04941a747a18f421aa240cc0570145205e05580e08003000404a480f831622840038092900f009c06f47fd84b209841a747f580ae02723f0c08b00a2106c4b547c1809640aa3d6c1790f591ebe04587ae8dab05a483446d38ca640ea32ec4d516450df6181837c8933197424c40cf8cba033a339c6570ce519de32b86768ce3195c33846758cae19d232cc6590da91b4632c86d087071964369430f86060e0a180c301061d0c4e18083128f63022c470475b8f621d6a198c80f06611e9e40787c08f071e9c3c147678f4e1d9a3a5c7a70e95003640c800c8eeb20643ba47c38fc21f0a3f8c81f10391f9640f87e48f47207c3d14769904e1da23eac7d5105d1f2e3fe87ca8f9b201c3f847b7900e1eda3cfc8170fe91c6640b87cc86631e7c198400d8e3200324d2c089010e06c20dac65f0369268638a86a48b87198c2e146db88de1b6a4cfc66120ad266e331907a932f022480449938cbe40e24c8c65f2061263e32f903c9317198c81949898cc640fa0aec08902b90566044815882bf02240af416181120582143c08b050d0a060458280886f106c21b4431883610c2051c0870145261e20d8fe48dc319843704391860e0e42374c6610dd11b8e33086e2850b022c142428981160a22141c08b0505056e044815a88e7107423946858cbe1a1233fc65f0cfd1b9e33086e6816b0c2c05a46838cbe1a0a2c1c6630b05161e33185868aff198c2bf463d8c7a3fa24c2c6631fdd160633185808b0b198c2c24433883610ca2aec41f0ab907ee18481fa930319947f540a1810e028204ec087013925f63328fec916319947f344a98cca12a2258c665096112ae33284aa895f1994257485d811622c230ec61d10b925e638783f08173)) (q (ReplayFast.packedGroup 6 0x2b7c2fb8b091f3204d45ed8ae1161a3ec419383d10c86087477b8291172216645f14bdb82623ac409a8fb71f72266c85c906b0c22187c7d586e107a215145c9c6cd18452c260418fb11f6e2b7c25989931612302c5ed899b0522014477b803d00fd2c267d8843b1efe014403f9045007a262c77b829117ca16645c94ae381323ec42f78fb715be17dc7dc8205197632f415e82bb057236345008083202a264c7cc866b161a2a3c571898b1611280615591051f6102667d885ef1f6e2b7c2fb8fb9040a235c6c68099010610e422484451f323dfc335804913621eec38e859d0abe45ac15a8f2714023bdc01e8e9a940310e4500829717cd2fee5fd86f7183d2f9e2f782ff13422f9c826857ea2d7235c6c682050bde3edc7d88099010644162228f7f009210e44d887bd0e9602525e5c5cd0f071e0c4004adf8aea15dc7bf8abf888a2abe02890448133235c6c685ef1f6e3ec42fb8205111602642248135155e2a0c15a8f27157e2b8c2cb859115be2b840a0803d052a2f2c03f4abf95060c9c1e88abf0c862b7c88282031ded02667dc8fb11f32264c33580991d622e362a38b0081333ec47dc8f990cd6264c7db88d71b1a04747d18463088a3dfc2bb804908521eec3de87ff0e962c047d88fb91f3219ac4c985411f5613e404c81830a7212b419640999efe01247d88fb70aee026415a8f270f6215fc5c681dd17f61bdc2e551658aaa15fa584c599161141362ad8559050508161028fa2958319ac57142059f1a17bc7db8fb10bee081475882fd05ea09044458ac11a7e00c482681e9030645947bf90a522d3278c6c6504d9a7e00c47d88241020e413489e8f7f0aee011c214916793f201a2826cd3f00623ee47d882411f32410c3358ae308a242946c689e31602060c2a081e71f5605ec27c904d0a712b06416807908c51d8e140802702bd08161028f8c85f306140a5420585fa0be417a82410bee17bc7d88fb91f6e1d8c7bf89890aee2b4c55291651a7e097477b8141160e08145608327161a1bfc57f51658062404a8b1c8d71b191d8e8528d8d1f6e3ec43b18d3f04ba11140288141208a26142ad86110ab222941418f27056a2abc55b859515751d8e8528d8d048201144458762a2c33c642a286cd03121d1c3e9852c8ec73edc01889e3030a39640c187630e523ffc78c8a271f563c9c282915f871605840138280a027011c21f901313f226c212cc04b04c209643aa80a2905b1034416515d830a40e40e94191815e06440ad515b8636086a8acc29b209d455e12b81f10435455615385a92281454e2b385650c55454633383270b421674120855f04391fee04e903503060aac3fd514f882210342ff514d86ce036409e514b80ae15ec822514987160a1245bc0890a120e3c45b51478d8e05f42e285190ace15944aa5145853a28228a1c21f043a07d418e862aa10b060c84250eb8f663ffc02490db01261254875514183e60e2c143513f88b616e428d513d8886118a89dc047085144e61f9854703ad44de0f98280880f02740f4805300aa101a5d8c19f0fe9181e27c908088f713e43d7447788f6181c23b435786ae2ec2067c0f1019d3d961ac867280b301647b25135804e0054072424f849e1ddc33a513383e6088a898c46508f144be20d8460a25b015c219512b81f223c2894c0471aad449e3f2880aa24b087477b48b7916e057a891ca6114ae12dc52c43138fde0c4a7f0cfe100f5448651b8a4f0176295a88fc18b103d447636386c50ad12f360bf80e2899f133c319867281af0fb437340c981ae03240164bcb807a007402780510f0e087a4f1c04513c6019a5c0cb811796148c5e6511b82fa0f0288cc43d1ee92cb606c8b2ca22f10f47be40f381ee03cc0164785808a1e1404a5115858e0b2c1a7511382fa44024b5c45708ba25aa888cd8d1f563964407cffb1ffe203a887cf4f031635ca886c247048a33fa001cdb1164a1d0c001910b8e6e023a602c0371809442607e802ca20f0c240fc8954a20b07cc01e8220a20715ec21b4c0599d605a4358873b011d2ffe22d8b2f8cc619842f24b2d8ca60c82594c0fb00592c8635c864f0a392c7e1f483e510d12c7634584c3a1461aa4260c7f1105112ee25d84c109862c7c25e8b208987131425f8c04898312ec5ff8b1d09aa300a25dc4bb09822ca42688b2c8983135c2698c14897712ec26084c3165d440635f851ca1ff148406750fd917e1f6287dcd35087e3dd287ccf890316360a834c63520d143de3928822a1eb1d5c40d50f388763e12878c04500cd43be02c9044982300fc06f4c0f8152037a606c0a7164b36c4450cff911411976592865d181a12fc25c8c10981b303c2658c148cbb133c32e84c5181902064b18080a1db3dfc7a989451a7d43ae0c18538a1d30124214489d8116227282bc2b120ad439e22d8157051103fe07f80f500f91e7603e807f0f3a08bc80a50e5803e0272871c6cd0a591cfe39f8800a1c30fb484c50df82e2265a86ec49721b7012421350d98b520a1a86bc2ab206943562228462a1a710440f550d1834207a2867c6cd16e9433602a8754a197064c04e50c9832621e2863c31701bd43160af8027050d430e0238426a18302ac85fc38b02bd42f6223808109ca10ca85dc3270435263e273898ea173176c85bc23b0b0142d621584ad0692160a859c1150a9a) (ReplayFast.packedGroup 6 0x2c26362862a91873d4c125803100be32ec65e911f03161d0c3a289e30ebe1c2c21c8d59029e43b46ff80a521de25b23e6c04501323d4c7d8824b006227043a2870b1116019a398c4ff02ee2fea38cc73108c5173e1a78913070a0a022d6c27701323d4c1478b0880d7043403545ab82e6430213bcfa3208e1e2438c8fff0f16407c02f80991ea632ec65e8f8d209a363404382770b9e1f340b1808d0b5639640b381691d6237fc0ce819f03320c6c2318fab0b5a2e3446184892155230e65d8cbd22262f347dc8127103a3e6404f88c2a15732f465d895509fa13ec2868485095642ac2288057220542ae7cc8fab1f6e1ba48558fb90a82438a855c4110e2e15b40f54b8d8a32145c23086c50d6e120445445ad997632f422d85190a2e1b1435f848509023ee47cc85ad118715048718fb68b57058c0438cbb197a13fc0c98eb102d637fc055831b007e057c073837707160e3c24484811e4e18ac855841f1f6e16ac23047cd8b9e09dc04c8f530f161cdc3c48fff208e41346c6875f0062017c65d8cbd011e0a2c1478f2703e643342d985b108b2116c3e688c31cb20e2c0af81a3050202cc489862b062a1b141e148c383e6021c675814b029237fc1bb80a5007e0a0404d802c8b9f09dc04c8f530f161e247ff9047209a36347c6878d0e161d7c2e787cd82fe05dc6ff8ceb1cb1173e523803102c6230c758816b02ce1f346ff42779f1a02647a987891ffe411c8268d8d0f1a1c2c01881830b9e058c13b8b8d09fe39640b38eb11187118c0f1809d0872041c4614b8d810e43942304277811a02647a9878b03061e247ff9047209a36343c6870b203e017c22d90e11e4e441413b82ab171944160b1818306ee05140ae8e58a1c3116c0b181830536028413f815d1cb2051454b45cf81323d4c018878b0e6e060c3c48fff208e41346c6878d0e161e7c3af805f011e0a2c1478f2711023edc86685cf171b028c02b90ed1f61173e22d81830556173c365853b1f56149452d817d02ee2e3475850cd83e602648279141050e0b1472c8377029a02940538dff063605fc01f80df2092086a826c045138240746e78fb705563c9c2d79158a08f1cc4605c4631f192fee1c5815c80d711040354be793820ac45f14be5855a373c5f1d07d05d52f6e7b6881e972311642f24b8d830e39625c5c3ef07892c2604c8f5305e2092c7d844258aee0abc21247318e623e3255bc71303d527760b289dc8e632adc04c805f04ce10e477b80351ea6091465d8cbd052629ec1548fa30e6237fc0bf8a4916121e34385806700d60b3c022810703923dfc6c68eb10fea42940cc81eb0816244a584c03501323d4c1228cbb197a0bc417583ef03960aac75881e703d6060c09289e31b1a433481a4731887202647a98293006a0914571872b0e621cdc3c8808f05e2058c0b5816907de3ac472c81e70306064c8b44ae3887201ac167810d1efe110c7cc4ab78132017c1338ef701323d4c1228a8895032a042228f8c8e3707bc175871b0f152a068528057013241142ed84630bf928060f782910b9a1e0c13a42fb85f602524d4c05100fd23a602489b08f9b21f472c45cb88b200b204cc0991f1916763668ae688531b347d540998132118a202c00f11d10bee3a487ff0b9d081600e855b208906ae3dd87ff0b95026604c8d3f0bde3edc2fb8fb91f6210e40d5866b1f32110c7bf857722761eec3ff85cb040a17bc2fb8fb903563ec43358f9908863edc7bf85770de62a242cb8aff22ca2bf20d5c0991a7e17bc7db85f71f6208140d585771efe110c17d82f305ee3ee47d88429080a09241938991224910165808ad50dee1bf458a90a116250bee7d885ef1f6e06ac2bb8f7f08863e6420d85f71f7208148528d8d05f60bfc4d08b8d10da2c0455d8eb10a820ad42e484051f463eac7938b1509f241bc84c42fb9f6217bc7db81ab0aee3dfc8528d8d013234fc22185f71f72081417d84290492163477b82951e4e0ad455b8991157510a65478a89150219fc37e8641152106ae04c8d3f0bde3edc0d58d8d08520aac823901c8853026469f81ab1b1a10e42f78fb70bee3ee421484431f32167435284350cfe0cdc30886410b022c3c56986fd15fd167620d8fb9161a21b45808abb0856150415a8fa31f563c9c27c906f2106438429c44299f6e00c47d88f7f2276404c3dd87bd04921c743a58ef7144e3c9c14a897122a216c42bf8b0c835710e404c8d3f0bde3edc2fb8fb91f6208140d59035214a003c00e804300aa3dfc2c289b10f761ffc38e85a10b3a09242af8ef70442087c19382fb17f6172a0d5c439013234fc2f78fb71f6217dc10282ab05e60af41608f27084a3dfc2218f9903560c9c4c8867f043a184477b90b904920a445c841ab9f6e06ac7dc4425935244ea0d5cb8d1d622ec47d586e70d9a150461140998bde3edc2fb8fb91f62081465d8cbd15be026415582f315c63c9c5848439089211145008f991efe3634335804b10f217343fb87f9203e1edc3e68429084a167400484970abe09d47d5829103563bdc4b388e106ce0872584c0991f6217bc7db8adf0bee3ee41028cbb197a020c584866b1f3204c409081351d622f6c4cd823b2172014483590150c3e259c7d586e107d236342a281890d9a2e2a5edcae11f62166c5464b09840a020c5718f2701320bcc7d885ef1f6e)))) (q (q (q (ReplayFast.packedGroup 6 0x6401081bb03b2213441c83d310e2214442080990d1a1bf42a787d90fc61d5c391837f051e0fea138c3b3073a0ea41db814d109a008c00880190116008443888511082211404c860504e21bf478885f71e791dd616985ef05b91a0603c81d4829b02240a68e6a8b571a0c340449f8112117428c86c71ce910b647a893a84ef060c0f3414d81160c3408382771c0e00dc0538169017e1d343a88ffb0e76023c1458ceb029a3f0c7988fc1030a0ddc1478ebb1eba1034363911a84ef021c6ca4207851e27ca0eac45d00460d9c28b85190ca62cb42478625076a447410f415b8a42149447540ff88361074895409990c62184016402f820610b42564001997632f404c8f5304ee34fc7c6815b1d621fe47dc83f300023634025887911ae00bc04984491f323ec42a3866b15a22684580409387d201f403f80ff0f3a04a4117834e805f09dc69f80011b1a235c15580991ea6056c75887f91f720fcc017803b007a37fc77b816b05260bb4816808e800302647a980931e4e0ab40ad8eb10ff23ee41f9828f0b5a0bb40c1818503121e2c3c48e591f561cdc7ff85050002058c0b5882f1bfd0006000808e8127024404c8f5302b63ac43fc8fb907e6024c7d581890a8a075472c816703a644443b741d583aa024c0ad8eb11f5606243fc8fb90a8a02647a983f30716081c2d6809705261d1c77b87712282074c22d816b0b5637fa103c2ab05620a142d78fb683ab024c0ad8eb11f5606243fc8fb90a8a02647a983f3051616b415582b11f6e3ec414580991ea6056c75887f91f720fcc1c5829b10d23bdc01381ed002a00e412382f10f161e3c39b87750ee2023c10381d502c605ac186810701be37fa049c0990ff217ec4618e5901323d4c0ad8eb10ff23ee41f982771a7e32ec65e85af02ce024c14582931dee07cc250904f222a0aac2ee915d0a8e3e8c7cc84f9093e14da049c8c31cb222040ad8eb102ce22747bf804901261d0c39b875f0fd6023a44ec15b1d62230c72c816711023e3404c8f530ff23ee41f982771a7e106c028844520d622742198f990a62151c5c28b35075a2e22461c0990ff217ec60587f91f72056c7588f8d04ee34fc22490771f32151c431488182b63ac40c28e5903061cc47d147f99f1a17b47db82771a7e02647a987f905560ac48b147f99f1a17b47db82771a7e3ec456f809914563eac3fc8ab515fe42e44c5899b0c222bf48358445118615b44408adc8ff33e345158fab0bda3edc13b8d3f1f622b7c5218d8d1502235c7bf899b181610e42248f991f4613e42e687f90f6e35f424a84bd0a6e1c24586479580761e52521cf8d0bda2bd2515cf8d04ee34fc0ad8eb11456150c3ac8f9894573e342f68fb704ee34fc7d88adf1456363454088d713362bfa515cf8d0bda3edc13b8d3f1f622b7c0ad8eb1031241520adc15b1f5617562ea84f91f4517567c68b8d0bda3ee47d882771a7e056c7d58daf1b1a302c21c844508923dfc7cc80490cd628ac29c85370306024c3a287b721b6290c4c9886f10da1752521cfb11f723e3413b8d3f08923e643358a430cfe191432085151f45290e58084bf148528ae7c68fb10bda3ee413b8d3f08923e6433584451efe10e404c8f53092a436c3de874b14563c9c44e801f083a005c437912b208601ea5c6c2771a7e056c7d58daf1b1a3e3457acfb715ea118a591c23b05b5068636e81a10a752bd67c682771a7e02647a98439088a3dfc7d88ae3a03601243e489b082b73e3413b8d3f0eb2056a461cadd01060144822807d046600f40a0826515fa0dcc440c5951601056e7c6815b08c5109e3a587d682b73e6428f8f8d04ee34fc21c84451efe3ec424b815b21ba35f42138d8d1f6e010c04e81990bda12bc7dc87cd8a822bca0adcf9904ee34fc7c684451efe125c7d8851f01323d4c3de874b02b615047dc85ed1f6e2b7c80d8d8d0096027446b8199133612bc57a415b8f721f4c7cc82771a7e3e342228f7f092e147c65e8af30f9a1b6c25784a91cb20404236816f02b51f3613b8d3f0a56060c0c588791b191d868218719932601ea2d6c09720fa0bb217cc75f05f1128601e831504be086a165c1ef202109de13b8f8c84ff13fc85f427781323d4c7d1805f197632f413b82ab04fe3c9c15782ad0b5a3edc6c683ef0bda3ee41f98eb102fa07ac23190a505a2027c08f845084ff1c6413b82ab01323d4c7d8824b006207cc14d82830b5e3edc80982b11efe42946c6427781323d4c7d8824b04ee00c4175828b05260a3c77b8f27059636344408fb720263dfc8528fa3197a32ec13b80991ea63ec412582ef07de0bac14582931dee0a3c79382cb1b1a22042fd86bf00623edc8098f7f094205fc02b841b01161d843d884610a2a42e413f8437208a0ef423384db063a123a3b0c0991ea609dc7d8824b05d60a3c79382cb1b1a0b241628fa3197a32ec17783ef05160a4c77b88810bf61afc0188fb720263dfc250817f1bfe058c02b81f300be116c27c8287219a2c8c1ce87610e2e1c2c1e38ae3043a262c82244a180ae07cc28c851d078a116c27d831506360c74141848f1226110c25042cb81323d4c13b8fb104960bac1478f2701160a4c77b81f305160bbc7d18cbb197a1f347db85ed0b5e3ee4141828722820fcc2ed82cb058e0ddc1c68e591d6205f44618fab09f2424c46987b1083a) (ReplayFast.packedGroup 6 0x17343cf8788a17b42ac28b86c512a942ae28c851d090625527f7c4ff1fdd3886043804b007a209236ac04b00ae114233dc6d50cf605ac7104feb84323faa4c5c0870836015c3fa90a508c2262c2988436a0e3014c83850a98836113c42b50a7881a0f1284fc05512cd425e02b87f50332259a815c6630cca015c21b4b29a27e17123e0c2c1033a028a094c123121d01de03b90a505820afc3fa841b0096021c01d8f01121e2094094902b1e220986331843680ef429416087f50586012c13087c100ee4114219861d02023fc23e0c261214a0b0415f87f508360b0c0258087104a1f0478884370cc6156c5945077843a42b417a90349e77096c79d5075a01204d40259074a0df16a415e8284a0c316a415e9148a0bb0c2c183815ea0ab06a404e504d82e2064c4cbc997208f006c04e502d84be01ea803c64f091d3f0e0558173007e0c6c07345078a12141a7b2c39f0b893d7e01381589ebb00fc18d913290d3116c2e24195832a21a44b64f3d833e028279dc31504393cc6307861f0add28763aa8a1c9e231994080834e9e0f0ef40a983c49e0b05e440e81e09e071b1c0be88d29653012c04387fd00ee2ca2780c119121d3b5e07a813a91c71fd44714839900620e21fcc6fb07f13b2e02890bc985f0a3c61747ef86b21fba13bc99104ed3b1688c8f849d7710f47c24ea18882445a74fc4b521fd301e3198c0696d30a7c5b440cf896a033a3c7c3590f1d3a5e01e915687f70f3c1fd414d87aa0532747c29b228139ae1ac90a89c730f548534e1f8a023a82709c5a922892cb61b38b2c8d2b03e434a46db8cca1b6a708c6431149381e58a8ad90df62c5a6f4c4ff225d376e028844517f537160ba8f069b7f13fc0b885189b5b0f7416d4d9b8d8e354a6ccc6510ad11fce20d87f28d0300f434047cd892e1f326cac08b20dd35de2aa89849adf00fc8ad487d82ea21f26a9c4ff02ee146a1c3c16f070e06540ac4d49852e0e1415d828096d316a41c2828483b307645b44c0b8a86125c295488f8076223a5fdc03d200d2e3643c88d717130fa416a4aff8262112a57ec10b03a12bd62a887a495bf031c0164a818f6218aa521c461115310744544a2b82ca41824f9c109136b05947af498f8c8a19fa47ac5a9050523ae1228045006a237603388c38e523ffc6e748bd88ce12a245ac43f13610b0e02582c2913b0a4c04747ef8f1e1fbc834488181560562434c41b00b626d2430c0f909be04ea41cc6e7065e0f841e045e18bc211823d0c7a1213d20c634686a8819f148c067482f8c62165c3fcc35f0ce1133e1b084ce8fd718bc33947e3a0b2206a3d6c4850a291eae3ab905c8f3b19144c743f986ba18bc34687a107f11e3e31a83008eeb03d40d746838c6a3d92340c25d043d16ae320867e893f1a34467442d87d61b9a1fdc6f106631a2c32c431d877e0ace1f1839084ef008c0088db920860882138c7f11015089e113833084a718bc84b41d587d642520e3c6bf0a3105363478658828f194c81b40d186ca194410a8320817f191c1b48684801b02fc41a800d08be022c06883b3076e0ea41ce884110e22144426868d07920dfc3d187ab028e0a4c1738f3b1dae20f410a85c4828f20c41ad83f70dfa2182068c0bf106a03441d9884081a302fc41a828f052203447818ee3076e0ea42f9887110a23c1437d832710d9034614780bf106a00344188315076e0ea41ce831d10e22144426868d06b60f2406883f70f561fc435540d18dd616aa05fc089017e39bc05f808b1e721e7418d8f01052200340b1808901a221041d381ea81a33b140b38e6e817f02240ea814d074e02fc0a3816701a2210205fc14d04e20e9c0ea808b1d2e094c05f414d84e20754006808b029a20c442881c71d2e0a4405f414d83aa09c418b814d0ca6058c22e849f0a32059c1da86bf1d961a0c216427183aa058c006845d0f5a14620eac00d01120754138827707560e9c20683fb056509de044827102c607aa138c27102ce05a46df42719b5a05ac70f414d82c605320eac0890116376c0b48e3881a30a4418d8e2a817f0c6c747400d801a3f0405f80d101b205320a3c0890116059c71c400d8112003405f80d101b20534737400d83aa09c405f80d101b2041c045808704ee048c0a68d491b323ce42318031008a0c6c21c8f0100ca07bc148872b108200341cd8147109909de0a68ec484e302fc06881671069075605f80d11069053622e8516817f05340448277017e09c43c78e6e829b022413b8271029a0d9c00880f5027a118c03c81d51cdd09de138808704ee1dd46a9427786ce09dc1a2813d029a09c4008868084ef09c40a68367002209dc09e8681906a118c340879d82d238423c7c45d0a320eac0f342778116021c1a4827705a61e3c07a808b02d2376c6f482ad11ba237c0c58e1284ef03d405f8271081a09dc41c478f84e220d205fc27106ce04ec07a878f017e1e746df877582d220d205fc14d061a041c138836702760d141a480f50f1e02fc04385f51b3502fe3ba808b010e0b4c05f47758116021c74b879d1add02fe04387751aa635dc01b80a702d20a3c05f8dc5011d1dd63ce8dbf1d3e05a43ba479d82ce061445a478f811236b470f816b10691dd615688bc87f70a3c4204271829a0d9c045808704e20fec09d834506921dd21fdc3b3073a0ea41db80230022)) (q (ReplayFast.packedGroup 6 0x262c7c64135826a108490082be8c53473c1519150857f07648008ca7089641d47c4413583b2402402582c1057e474409a8121194e259a15fc51f08420764804900123fa112c15f852f8bea3e62160cdb71f150afe21082c311ae0afc2c28879030615dc5e587b90fa614bc2fb82c11d69076616181d90c5233023b2c71d0b4118a60ec902b194a235c15e8c8b0556320c9018cb883b3076431482c30bea3eda314c2c31f1e076616181d90c52328c653861d157d18a66538c8111ae0af4644887903060aac2108623067a18a41a082c3052227343bf87d3195e17dc3ac8cc30dc632ac478852f210632ca297c6cd0a82125c297452b853241ba160c5430a5507660ec88d7057e0b0417a8db28d631f4c605452b892e304a0ecc04b0a561f040ec88d710f2432415582bd057e060c0cc8a0d0ffa020c22286b11dd637cc7268f1b03de0a443b28cea8d63012c29587c103b2235c15f887903321ff48f28daf03060af415590c91b6e15dc9028a011bae3c7c7918e35179640c467541d98a56076412ccc3d1f0d07660ec825914463dd212ccdf51dda07642958f1d04b242947ba425980960a443e082ab057e2734506877f0d6209646298339143909660098f751f0e1fd48c2818319d6393a0eccf8b0a5637d4210844b219243cc6d7804b0fae3e247278f85014609640b484972042076404147d780961f0415f8a0d0fad48162fa8ef6a40715dc500452b8a5648062fa8000a3ff17d47934db78bea3ec25c9c66b17251f5e17a80828ecf1d9c3eb452b9dda14ac025903505220af478e4bcb887636da295ceed00960b0c0438f8d1d4e37d45e5841b14461fd48528f1d03060aac15f89cd0efe1ac43e98f8713ba393c82a84ff1f1211842d28581208a10dc22384951f0a150c2954bcb809640d47c58f750aee0aac15e8f1d179627328f2c44923c947f607c84aea3f715dc2e651f98c3215ba817c2bd19e93c1e01e91ce8a5b1d7c3e7852c93170a8c800844b214a0afc160898a99cb0af414b82fe99c7338c672834e882f105c0f54f018d9a2c12774c17f1dd136ce780902e9923059c0b58db298ff32441488c8698fb31f463f834e9317097401e91cf2012112c4c58f069e77059c716498ba0e24024161844b02763cec2db898a9e0f40ac3fa80f503660d3c79d831506da16f478351f799fa0ef2840c485210147d607a81b2a26b15bc328864f226947ce3128580a36b1b1c8da51f18d7e46d2584c6b7161147be14b8282a0e7185c83951ed890202b4070507982f21b1c8d2419582f606521d9d07902bd096e1d980e484ab096c12a834ea3d7121488051e980a2111421951e786920cdc09d51e5a02a020a8f1d0af04720d3a3b1c38b0ec547860c187308ebb13fc0be838b2236057c35b86c5004e02cc3ae8286911f0144222888ea3bf44bc22851dd854a2ca28edc4f9117547660bc840d03d5475e24b8e3b8a821b3460b4e2d9c760a4471651d59d320a4474851d38d8e1712871c18b21c52ca63638b28a3a311245fd51cf860a0c2410d49a9888a26a213fc17704fd464e1829192a39b03d409b51cb8d9623cc37a86f716012bfe03d8aff00fd472618383090511423679e82c1033e462c84380552119093e1af824ea11b047c50e8413211910562068414a38f0a5c8e34015803a005403e4c3d826220b261dcc3d18760d3a8e3c2b905fd1e6e022879aa1d70c6c8bd8d6e937f13e4875419589fe06440bd803f011213fc4df80ab0329065e0cb816f071642c28e1d1c303d5471602c87f2a38703d40f351c18c8a13ac2b651bf8a0e05828dec7450f6e4372828c12320a146ee50689c2a373145432dc4830cb546de0b38187222146d627f81770a3146ce81580570836021c01d88250125438618d90e08127012c46b809310f144160ba9104861b0c3410d51b18a864392802c4b5200946be0b381d0a35b012c8168da4a35705fc28e51a987163fba880c17f2201436e0b890daa34f0f8c13e82d4a34b121428e51a382fa14628d0c12702f614740f283ab01c5467e1259012a33b107c0fa802ca2d345a4646519b847616128ccc1671fcd43f632c90fd0a95465e0be851ca32b064c8c7519386c60d3a76dc293051e3b6a6e3c16702d2371a8c8d0a504762e228c7ce8f071605bc22d815ca31b104427481eaa3171994330853ca313049c0bc831b01c5461e1ca83a103d546160c990dea30709f4154502d807a04bc8165181845e09928bfc65f09e545f63af8fe6839f061c0e78a2aa2f7009c608517988ce23c28bbc3e10dcd45d605485cea2df45bc22a517383ea15728b8c183029545be24e8436a2db088401380e6a2d707cc14d8315044545a63308663059a16bc2f25163868a0d2416a515d8792094a057c0af0059456e18283090441455e2bb90cca2a30c1418486150c4e15a411041198076046405480e0a28b097c12b834e84f70ddc13d5141859a40d289fc4890c5505ce0b9815ea1cb125c872513b81ea0d3a899c1f32265041608c80a9020944ce14d8d6ea24b05fc28b45358a6a1c5a876c03d04be43b27aec29b1eb9447616688d6a08f06a48238160a22f1b6c016511187e615140e950ff83e643fa882c4ff0a3543fe1c5829b050143b618c821aa1cb061c29550e1815605cc60850db89fe05725c4c7f517124292866c2af0b9943061f982f0a17f) (ReplayFast.packedGroup 6 0x130e34683d509851a3e3478757117e404c15783828f9f42dc21b478f8a823c021c7c185101e0e3a357c5dd05a9180e0c38a6c899f13e40cf8f3d110e238c8508fec87ef12148ed420b8a861f3a07ec18920d9037603c837105ea09aa017ca61005e2974318882f0ce619c452485950b12295452f80dd115a296c25e8a5908561a5206ec4b314c2295c89184cf0856260451b8625225500be53080dd149e1a0c83480fd0c0648ac32784b311da297c2c88a4904161abc312848f115a20dc41a80c9005e0fda357c1fd149e18d482585bd14c61e3c39288230d5d23b62aa90b507ef3fac52c40fd94c20374527906901fa29242c88a5f0aaa26e4327856e81fb298406e8a4f20d21a0c301864f01fa295426b858f146e297c1b883f681fb12cc07e88ad946e135452d43f7846635dc2aa88ad04c903f603c814104ce17d422a40dd94c2194407e922506ca03448c083f70ce626e459688ed01ba489c51b49b994c2180e52b8c0714b508b6116802c87ef2934301862f14c60eac1cf83b514a629445568a4b05c63fcc4dc83f6a44f20dc41a84d7098a295452c802f0ade155c01640fd8ca2298410a8a4901fa19c433b862f0c6612cc5318a570b7a489c914522b94aa134452d5229a096189424740fd94c2166c2c88a5514be155407e90b5209629642de8a630c5e19cc7f5c4bd14b503f65308837106a295c31986730966448c215878701fa08f47f552258ca2292453092290b224892914c6710c5e298c2de8140a44f20dc41a80d9019a28dc7f584d7098a29540178a58a44b297c2aa856ea4471a64370522182fe2ca290fc31b1d2d487611782daa437194c1115023810e408a8d9c6bd0a3945f636e83e90a7543963fa809d00a612ba6a5c5a9050934b601a80629a3f34b477291b31a3d34b66968f69048a352a696c247049234b2502c2b5120d1f3e0c3843b21ca28143e7800722f9486620d8450a13b189430f850a9ff3151c2a28fd09f831894308848a955b0f241e58aac94871b6c016842f020612ba359c6b30b721b045214b85833e41c40508a0f170a23c25f1cd591ff2447a5f0c18915f9120e2418fec97bf042c4da4bdd810601fc0279014970f11ac234815e970b188428092090a75283e29c853d0a0648224fec64f0922189482549eb8d1a1a9c87a88ce91ef08bc5f146ab8d56180c35741c186a6070484e48ed819a33f20adc15b141e27ac29388ec82b7056c4fe852311ed1f163e28fc097072e0c5ee8b850a4e2f825c1cbdf170614845c34bdf8a4614945ef47658eca1eea90bc2452367092c77a502d8dea40b28d2c4452365468624291a0a0c30a5c8305097a056425a1fcc3c907f10b2e14682ca8abb15942ae506f86de41ba82dc0ab20b5404e1ea90129ffb05ec8d24105809a041207ec0fd1ff9451e1539146a287456c8a1506588b6419290ac69908c144a621e9128a42710ec57152118836175c2ed8461086e13ec2554763806a1d8a600c497087630023cac4470f29483e04f82d1143915760fa857b0ab948362bb8a8c857f0afc3a14a0985362822905c30506ca1d52483c8e9120e47ea887d10f1c7948262ee83eb0dc5481e1e2827d077d1e5e1aa8796a40b004c00d807e9e130a4c784520385ae0f8c14351e58c4a22c28e8c3e905b52f8e1f48f10812b2f8c04a518185ea460257ec54315f947260c4879a93f310f4023912913f21cca06bc5450d9a29cc06b8b049aaf12146ab5185881607aa6abc4ff02ea145a2efc5df04761ff20b9c50902e528166ab8a051815459e35e8518a0a7414c0bd8ebb075646928b2c3f31239445e2d485b10ad543ce27c86c702fe1462841c031011d41d602580a2a0df1c541e847ef8df61fba3cbc3010f2e094282ec67f086a184419b8580a08f00fc18d822281ef03d407b809ca05b1bb456b49f5a3962c122aec5a50ab905461a483370279032e07d8151019627d2767d03507d2027270acecf02d63852809c68f06fd01b60c3806ca01311bc07e80b4a0030c24183829505013c1e02b90449d7705ec093848501c52376122804511b9378636391969b670a9c6d94c5382e2314a6edc5a321250b7616e82fe9b6f16a48e44db3860e0c14363817d0785312e80882af0ef71dec1754c4598960abc1588c449927059c103407380e601bc0164c4b98960ab46494ceb853e32ce184830721b132ae12e8f06991714148234c8382ee314a640c63b1061314e27f905c987b03841b380e69317015c20d8087225a081488b438f8ede07420b9c0ab071e05ca4c4c10109551ff62ac85808c530a5c314406580ca01dc69a42cf931245942ad821e835715dc45a86cd035501964c58f8d0ffa0a8c1678f8b116a1ef40428065182b05fc7c342cf887e3e2a032c031063600fc02382cf00ca09040838807900e35ba3fec7fd1dd9262e03b8d351d4e37d46f08f8a8937126c84748b5808e22d2296c1870a5a28aa4b3c18718091ee624b91290d9a14a63dc87d30a511ff603b8d351f161dfe01a877e8faf02ac0b9477f8492404a3b1c43f008e09248b389b08c5313fc0bb876285873aec69a41d98cd6125c60a407780ee0b0c7db85f51f1d01de03b8cbd0bea32a203bc1d900ee097401e862903b2402408e804b205a259a15fc75f13b904d66bc91d280ef04d40ec80771bb617d47bf407783b240047ba8077088e))) (q (q (ReplayFast.packedGroup 6 0xe4c1d483a707aa1ddc02e847316be2ddc2ca86812326100c3e2812b0cf51a06332852719a516562ca8a7307a62b222caca7316062c045648b05028a18bc37689ea89df384c16a447390d207742008a0d082205745bb842e80bb0f543bb83ab074e21a41d4839300ba0774200841102ba2ddc8c9842f8cbe19942938c6d19ba098e7378b0e80bb0f541d583a706ce04dc18d805d0b8a16942d481fa80bb01741ea8367026e0c6c340826307560e9c1c988690fae0364910831f018e04fc3bb83a9060a10bc1a383df0b8a35e470f8d1f1fb2182c5988b3e885f33548c9405d87aa0d9c09b831b0d02098c1d583a71cf62f04118839301b20c7c063813f0eee0c145af84ef10d20d1c1ef8403085e0f7402e442f90d217a42e287fd1af22b7c271847280bb17fc05085a300ba1794351842f0af6403a277c3ab074e2d7c1ea8367026e0c6c13180d907264884063813f0eee0ea48c984190cca198c27785f10b291a061b3813701b20e9c91080c707aa1ddc1d583a907260ffc2fa82fd23262d7c33286631f162b7c2cac44f20563c021eac3a706ce0f542068595063607c434081368b2b0c141b383ab074e0f545ad839305ee352c1d48b5f081a103c3438343165a2ca44c0801301aa0ecc5b6813700ea3efc7e38e2d0b2926061d383a9165a2ca41b383ab07aa2d7c2fa840d0d0e21a473d8bc1072629fc09f813713021f5c5bc8adf089e138c02d843696f33bd43058bc296b70d2c84f4a7f965a0e9c1d48b2907560f54206868706860d2c434839306ce0c144b1807f14fe3bd45e18e150fae182a53fc3d5074e0ea45968b2907260eac5af840d0d0e21a473d8bc114fe26043eb8d9d146d29fe1a1836706960c144b183d500ee0e9c1d48b2d16520eac5af82f70bd617d4206840f0d0e0e4c09d8321088e138c30786110afe1b8c11f80271e010f5634383ab074e2f041d4839306ce2d7c1ea8b5b1652341c06a80c7063629fc5b68a8580aa2de253fcd1f14922a445428a8f151229fc53386330df20f4c0a289ea9a0f2ca4434813703ba10440ae8fc71a0e39f473f8e4504962a4454786f915113f1e5878e6f1c2e292452e85971fbd2d6e1ea83ab074e0d9c06c914d16b604da1eac687074e0f5459681f1007a087a1eac3ab074e0f542d185c49c2f05a470b4e6f96b238e40a28a5b0df2298a71ccacd0df22b225acca730df229da587ca611596051453a4af194b62a6e37c8a6087ab0e9c1d48b2906860d9c1a5830512c60eac5af868717820e4c5ac84190f521bac737812b153640d45ae8fc716d62de419086130c5a02d40a183d51c2a2bc43558b0f162616445484af19042206c2a887571fae38e458a8b0515262ebc5784fd7959629fc5628baf15910f565318a5114ca0f544f54fc7807a01d456f8fbf9dea38545e1ca4914ba08045254a9b9cde04ac1b383ab074e0ea4343834316be2d643d48b2907262f0c0098b6d07662ddc33d8a9b16e23ea25e1ce6f02560eac1d3836706860ea43438b5f16b210642f887a916520d2c182896307262dac03f8321088e138c308857f1e02009c5e1823e9e032db41d98b770a4e309c51b8fca9cdf0eac1d3836706860ea43438b5f16b210642f88b2906960c144b18e7b17820e4c09d80d5018e2de45b689811cde28dc7e34e7b88be17125bcc34306962de2737c8811b3b394c0b38eaa984f3b340b38e7a96b32ca41a18bc103ba1044098914f11c61714231845f08b6169c22290990a762d647e88d9d1fb23d9c7df92131fb52f0e86c82d6978311642e24b79810e42bc81a4b7790d214ea343c3ab074e0d9c3438b2d01b2095c09b813d16b713a45ad4687874e0bf41a183a906ce2ca43438b77083217c47c34b7780f20eac1d38b5a8d0f0eac1d3834307522ca417e83670d0e07742088b7704ce0c6c09e84e30b8a117c22c845b0b4e1b9484c85271f3d2dde1d583a70d0e2d6e2e284630b46453a343c2fd06ce1a1c09b4859813221b4264885896b3147c8fe852687b31a2c29283d921f90e061e98380968314941ec8330946f2d0451b8b7896832d645a0858916852d662c8859716ed2d5e52b863314c12cc65a3852516612d4e28f91fd11d92d465318a650dda29825a7cb5b16b21bcc5ab4b4b85c22922347cb53169e2d545a58b4916a22ce431c86ed0d1e20243fc4bbf917e05325b0c2e116c12ebe1af8c06967b13245304b35967a2cd254dca5d14c2165c524459595362a9c2ca8aa296f7160c56f4b7194b6291c2928a6495f71de40a64a799cfa39bc3358e7e94e31be47eb45278a4e2bec53c852114e12bee291852515f52dbe0ee83df03652db60ee8b44918b235400688c50992232a5b5c1f1043d2d86114824e96bf1c541934527960a2bcc2938a72968b0f7c5a24b3d967a163c2cd8b42967b2cf42c88b6a8eef19841f09192849b0d7c12687770ce52d761ee86630476464a5a2c3b3035d2cd65b68b450b262dea56fcadf175d2cce2be88ad089d2b7e56f858b0b3216545e14adf95be163c2c98bc095bf2efc2cd8c26955b059c5254a3796f616345a249b996ba2d7c3798b6087670ecc0ac4981846e08f4118497d80aa40d2476c8ed12fa2dbc2938b7492fb14942918b7091db2cd45998521166d238e02a809c915b08fc2be8afe885710ac478482f92fa4114258423181aa2b7a116c2310459) (ReplayFast.packedGroup 6 0x2c0c5898af9159a29dc737813a81e307ec5808a89159229cc579865706be1bb4737830307a61a340788b05119e1ddc11387a483f71be45658af7161e04ec53a418d84e22bc4531414580ba0d9c0938cfd03fa0344259841103ba06ec038876b074e0ea41c983ab09d207ec0a28a6314c229445248a59148e292c317865706be0c0c2cd80f107a619d45b08809149a0b645ae822b14bd05160a28ac915962b1c5358e390a46385c73f90b11fb905160a28a6714ea29dc2cd8b5906be18bc34686a6828b05141e9824d031a2c04581820d151109365438af715f208362cd868d041901c6006805d07520e4c1d583670a3a2cb406c914d026e13a420681dd080210440388518841b05141c087a50aa208345808b0315120d7c3178674841b0f4c0c68a8715ee2be41af86f90ced07ee5618adb15ba29b424c8a5482770f4c0c64071a1b613e4231892703f60c146788600801b01741d483ab0276048c098800d0a3a194424784fb0a31003609d812302621234182836707260ea409d81dd0802048c098805d19fa083410c876b081a1044006824d00e23d5c7a58deb04e63da43358a6084e705a472290b102ba249c275424d8cca03fc4b1802d0db642c4804407180ba1dac09d8411024604c41d3836719fa083410c800d01a210040ee83a907260eac2e5824d00e20a3c79c8e131fa901c60388a5b167a295a126c30500fe4814027896302b21ddc0fd407180e209cc537885b15da2bac5628145005a12f453c824d15d109ce1398b0101322b2453984b7028a2bcc1268a7884e712d4264886f15ee00b4804824d88de42c4458400d80420064006848d10b104ee1d483ab06ce10bc18d805d04e609341c9876b042a04ec274851d0dd61a3c138ca571492298c5ab8a6114a2296c4188271175d09ce02e842f04e6086410a807e876737fc0b58eb084e70d9c217831b00ba086410a824d08061dac1d4839307560c1400d804f00e2012c4b1877716da0ecc3328663231609cc59a88ed19b510be1268403081e1dac02e8651074e0d9c1828cfd165a440409584c10d0210bc8fc89628d03022c00687a3125e24c4264893a8983107c2b7442f80ba0d9c67e80c701aa00b42ab82b78ca215ba126c24d06ce0adc18d813b14e201741d4839307560c14260834707be10bc00d81590cf633c44c045959c8e05a46f6442f843210bc03f44c186ce13041d482b7049a0c6c09d805d043229c41c983ab060a09cc1d99205085f13a428e868e84e704ec33d851d09d228bc5ee424d86ce0adc18d813b00ba0864538876b074e0ea41c983ab060a093443084e9098201fc9028b6d009e01440ac87770a7a23b413983ff085e2f72139c41907ba44dc2aa8f571c8e3d646f68d7b1e2a3a8c4dc8b4f006e09cc4ec4555949a2d2c525424d86ce206c1b382b7063604ec25981fd14e2017c3b583a707520eac12644c180ee1a0420c424d949a29245318b5714c2296c52582e104521be412642b780ba19442b78393074e0174328836710362b7c1d48cfd0256031c06a8b2d14e21dac1d583050c32189420f861f0aaa155c0d384c116520f841ff82b700e20144895853d0eda2cd45a985948edb14743d1876c856f0ea41d5851d0ed600b446282b7105e056c6134b29860a464c4b1823e95bf445c142476d8a3a1db46134a7f8cc207ea538c05d06ce085417e841906860992517ca2f02ce05a46284a2f989e05ac62d49eb8f8a2a0a42ec6ed152515c65b4885d0ae126066e38c911c49206e1ee82f7083113361af84cd0b3619d23e3c6ed15551e8e3d18293051e3b623d1cee505223c4a3b6c51f17060f841fe476b80ba1944837418d81e2148c0c644998a4605141e980f1031b06343b6876b0f8e1e8c24c86090701082601e82088fc71be455047c5a1f63e2a0d3c8810fae2db40d3845715091a9e35482710ce91a3e6fc816b1d551a061ef83dd20e913ae2938f6680df2a7c5548a9715421a042758aab103614845df405d80de01747d1445f953e2aa454b8aa7153a2a84534868d0df23fd43f180ce8473117c0fb823905011a1e3bb81fb2325172e5548aa71542172c53846818df21bbc5f5465995522a9c5558a691542172c37683d888bf07dc22f82868b972a8455384c9153913ae5548a97154e18bc418445f88be172a260c3df035e01dc20c447389fe13ec05a43d59db628ba116c22d23260ffc132406f80ba0ea41d583670a3a0364037914d026e13a4208840d08c61802037c3a90756147459683a7007a01bc104c25716d501be1d483ab07260c143bb806f03ba1004506841121b607ee8c5842e80df0ea41d5851d165a00f406c83a706ce218409d847d09d613a40fd845d08ae13fc27e80b500de10148a1919d08662dec65c41fb87520eac28c406f807a01bc104405d874e0ea41d588690a3207ec182836707560e4c1d483a707aa1ddc02e847310d21f5c0af815d00360f7c78891930a6e18340db832100ee384c20c90350bce0b520fdc30506ce0eac1c983a9074e0f543bb805d08e621a434381fb148e2dc45318a5114ba299452d868d07a618dc37786a7098219622cacf6f1e8a0a3c34741fb87560e9c1ea8777060a0d9c434839307520174239868716ee39ec5e085950d021d648c985c508c604ec1ee8b690b4a01c418d81fb04611a1e1ef8f110a6e06ca2cac3050756)) (q (ReplayFast.packedGroup 6 0x5a4727463d8c4e05ac0b48e1d02c6393c02380430966356c84386331cc2399473186c70be21474734898f0c7319ac2a08b008c6702740cc9087206a3b3c04384b3242239642f886e71caa396c3c78e5c8c630a4c22f462782d2394a311cc23184a1bec5fc46158c42183c350848f0a35182637c8c808ba317445e986ed17a1174637a86f117d1172e5f68bd50df62faa12dc25b01c115f62b882a7178115e615390468ae31ad436188a88ad707dc16288f48a630d0c19a826a8a5b151487145098a62262207cc0f9105d070e26581c289d70f2c12944df82ea13fc43e905b036d00be0178eb0820b040c08244d78b660e345044477815a00fc0bf831b0902039a017c28b08ee32cc2d4808b005e0a4c7458e130ace159463b838d115211844aa8eaa899b012c4b544998a02118223bc28f1d2500be147828b08ee00bc74c44799d9e0b52017c28b05260a3c23b8e9105160a3c23b85a905be413c0f98f5d1c26455433d818108f20874111822f007a12641cc90a112f209ac1a8802e898313045b28b670de62d8a260c4c116fa1bdc5b944c18dea1bfc5ba402f94ba294c5308a4f14ca18f437a84dd101600ba24cc22f078a0dac13544798516384c2d48f6488ef3a4c2d491d288bf092c5f3442f85621b342e844259d9e06ca0ecc54103b1103e02d857d20890f863c1901087b31dec16543d3808a43c43a09018879b115489641c383861bbc1ec4273899202f413943bd83ba3b5a0dec35d037a0f3219ec6ff06790e061b783d086fb0f844934357863600fc8b6434183961e8219ec35d039615e4603432187d227ba187c3e922750c2631d83008607139c4c7411581de045217bc64706d20c82174c63109ae19d2081c10322110b66079800c8503132c07681c306ad09ce31c880d0f321c943e1882308f21824354422d8a8208b2138c2bd1031098e2219044849b06e40f1423981a604da116c43d0f71089e5ed81d0841b059c0c28a4683f71b34296418d85120aa209dc0472252125c3de8bb5176e021426a806880bb01741458cbb196603541478c8881ab325c02e8ca70bea035466f86150c4e07f42b583330bee0f4419e86230bde1b8c30e828b06120c1c63f8ce705020bd417b91cb00de2c442c68b0a81ab329c19986150bee0f4419e86230bde1b8c2fa805d05160cfc1a08307060a339c6438cab027630fc17e80d5077a0eec63e86c902fe04dc62c81092396291209dc6270c2a0c142b4821c81ab10343118615060e0c141de83bb02fa1b22068c19f110d01c64de8ff7144d0176653805d0bea32ea02ec0d100ba01c465f40d181a207ec852405d994e118c0688cbb00e20cfc19e805d031a235a02ec45100e2329c0688cbb08720ccc30a85f107a2187464b8627067e1d6413581fb1b6e40d4007820d027601742b7806f067a188c0388ca7197617c43718c97191e035477a413b8276456a106cc9519c233242128c4283f70cfc65d833d00e206320d3cba512421bc437d86fd1845063667582d4828b00c48cf40d181a2325a09dc5bf239d034619f833d00e20b6c65386230c2a0ccc1a08c47034e034467185f10dc60f440fd8ce881a301c4653813b031a32dc0a28abf188e069c19f833d05b6328c30a83330aee2e645e7824701a217c42df83d117e6165c5fa40d181a2321a0a2ccb702760cfc19e807105b6329c3118615066608346248c2d0be236dc12586e307a231340a28b9f17361bcc5cb420d996e04ec19f833d00e20b6c1998341041a092c02280f119c636dc0a28a7c841b0cfc19e807105b6329c31186150666310461f82b10be21b8c1e88c4303f72ad455d86f31579069e1588cbe831b01c430e415d85961e043a4901a828b311464b413b80e2329c1208333067e09ac30e8abf192e32fc6238ca3009203c6158809481ab01c419f833d04de0abc16582d5171e2e7c3be85c10f122e7437882e881a300f48a84071997617a4653406f951e2a342c48a8a80bb485c19f833d06660d0461d824718690036038800d00ba0d9c0688137063601bc09d8ccb01a903665808b030dda2c1206ac30506ce0eac1c983a9074e1dac03880d1001a04dc06a80c700de103c06c8145063601740d380f102ba3cec8ea415d87520e4c1d5818d106a20dc11641459496051466c8ed1034e059c73f413b8bea0502037c3a7001a0d9c068813701aa0c6c06380d9016e04fc25980710ed601741c983ab00de03c43d18a9d15522a5c55381450c6620c441087a708ed03c632883a7072608e48c983dd0ae101be332866119423214149806e81a3104420081dd081a01c4006876b074e0ea41c983ab06ce03448a6813d01aa031c18d88810b961e8c11c868681a30774038876b00ba0d9c259812719fa03c433284df09c603442088401081a0e9c1d483930756063409d826307560e9c1c983a9081a100420880d1031a04ec0a2830503f639140ac815d016614248a98f6a83f70a3c0fd8b1315ca2b345488aef14ee166c1e9837d06be18cc57a867483f707ec71c86f90c5e1a341878a8915d62b7457a84cc83f72b2c576868d061e18e487a86ac828b2aa43f18aa6827706ec7ab8e171cfe463c858815d1e86249c147865881e3017409380d106ce33f4259841103ba10340dd80710ed60e9c1d483930756051422f818d01e23d5c70b828f1cfe463c7a140f181e2) (ReplayFast.packedGroup 6 0x106c20f857f0126093c5128a2d139e247c2258591047e3ecc7be8f251b1626dc02482b50dea0bea127c41b083e15fc049824f1396112c11f89b30dfa282a127c1fd05be024c20d862f0df61e8c22584b3047e26bc485822b0b22093a11fc05d0056007c206881b07fe08fc80a88e08f47007c5fd47998836113c3e2890d139627242c88f8a8efb024c20d825d1c220bf422787c50ec326744e586fb139d0be67628d348127024c7dc85f51f21024e0498d431f721f0c7ab8f910bd23ed40a28fba8127106c7c18f910126007c00b8761083e106c7ce8fb5089201fc2f785c30f45024e3e5879908b200ac3f18283050e0aac1bb80931d6a3644801838b0efa1d0c17c8e5c81273e4441784590f9600ac3f18287060e1e6400b8cc5012520be3b08f9c8fc71d847ce8f571f221e6400b8cc3198a1df479580930fc51d8641184b30ec220b6259841d083621bc26a84bd106644ac42f48238056005c00f80290131024e22480928f971f2c7ab877d1f720a9c14f8efb1e5630bc7dd85e91f2120862c8886e901b007c81a48078f9240a23e7c4570a751df666287991d6a330c0b3816b0f9e3e9c72e8e0311521df42448d528fc7081c6c847cf8f323ad422c816302ce22dc72e47cb854a3ee23c2c0310f091f0e20d8f828f73454c10f47a788361e963e290a88f473eec3d0c57710d51e667d3845702fa14643bec41f083a330c6628b088ec3005c00f87608ef7107420d84d5097a225c89589d68eef356481890dc822703bc1b084c5022619ca3b6c33911291dae04484ff1f891d061c5829f2189036e28a80db0a311cbe01f831b054e05e440346278c4e37e2388c71107011c6e69a84411f091b3e7aa84cf1b1d0bce1b882f28657148445f905906620cac74f46ad8c5e1aae34586a88d4f0dac17e87a88d031bb43458ff48cef07cc14d84a08ceb193c91440af92be1bec4ad404d81120134057466d88d2122a1efc3df07ba0282232c46511250c0631786f90ce503ce35590f7060101ce1b880f300e604f2334c64320dd196602c84368caf485484c45d192ae028a2a4c0670a91172e6ca8a808b2b03d45b74069808e0434034457b9ea20ab479244d991ae08bc5c644cf855a0ac4794430f8ba2172a179c22f061d0b46123813a826b0a9c09a41d989fa146a0d3c4470af62aba033c6570c4e05a40b181a703b2019c72c86c70bd2435425988d30a32147427d84fd0bea118c25484390be2263c3708e5b05e60b447258e8715c639a2179ce611d02484c72342d18a821b346118c170cd6125c731406783b212cc0b581691c3a019c0b18d0b1a1a1b1c7818519232e342427e85f10bd234444c786e11a1e15045c941d9834e05a40338d0503b21d6473a41d9a1aa17a423187590bea10e47398e5f1cee2b8c72141a780ce05a40d38d050eb239420d3c16902d6387403380b702c6076420d842121aa30c46858c331a1a33b433a82f30b2a1b1c781808708c6015c3fa90a504ce340c28c91970bd217c47678199048e13f402083030dc2344423981a70816478a0ecc1691c9a05a472b81691ab605ac0b48e1d00ce000423184cf0966058c36385e90be214648cb84fb09fa0c0c25486e106820b4474181d91d110d062c2899b047a40d2168c5770682344474282d110f10d063358c2918561bbc60f42d18aee125c60e8c191826306c37786cf0cd219b426a8341165607745fb406782d605a470e80b702c6189c03384d90cae196473a8d5f08c6017433b868105a2027c6398687943a047c8c246818c7a17ec8c691968cef0174206882d03ce470c099819d16b6318450e465980be1b1c781851908b613f42fa865918d2319c7388e43228e38ac2f485f104ce091473b86e11cf21b3454946599ab61b1c8cb85190bea116c22b805f08c644f42f484e903c607ac0cc840b08e619646378c6318ba051463a4659833201748a3875500822a1226cc16909b2393a319d0ab217a11f458444d982d205ac70e862709b2196463086328cb336cc638463382c605a40b58e1d0c4e18cc26cc1691c52136471e8293048a2f9c72d85e91cb113662fa8e5882770a4c156871a80cf189c0b581691c3a00dc0b180671c9e136432c8e291c6a01c472d85ef1c7a04ec72b465998be3184319ce590b2b1b1c8a3845b0a3110c6332866308611366045862702d205ac70e8067096600dc05b86590b52136489784fb0d8e0a7c8cb900710d1136608684d91c321ca472689f9137e395226cc43d1c9904ee22088dc80cf05a4727806700ba0434313816b02d2387401b80b702c6136433b8d5b08c6133c09d89f90b2904ee23184cf0bde17dc21084410966017c206882d03ce470c09e91fd132606741b3837119ca18cc15086811d0638c4124813a8d031d8c71781ab1c6519de6ad86758966021c23184cf05e638fc02b87f5214a0664908863d0a32147427d848f0a1218443e7463d8d8e1afc2fd42f388c6133c25985ef0bee0bcc7338e691cc220b4206866b0a821b344c981e71846067437342f380ae288c84b90a50f82104c17981eb06ce18ce1dd90a70d6e0e4226cc1691cad019e313816b02d238740b1863d0cae196472b803704961104033872f0f96356c220810d08c617a42f884cf0cea395426c80570c65136673486c70cd6150428e847509b119d64fc81451d0519660b48e588caf))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9f617e815f196e32e42b8827d03fe2f043348093071a0de21ffc1ff02be32dc65c823f01260b5c2b882fd08ca0e343348379a4121f0a17ec45900560a7c14342e987ba0b520ffc1ff10a50b4e11f815f1ea107fe04981ff10461bf4439424f853e0b5a10fc3ed133d08063678201099e0ad478642019ad60abc6b940af82be32dc65c8571040202bc5e0821f1c220bf210fc7a3012502be10080af06a20ce410f815f0126106c2df82d306e60d941b8824f06f228b450d897f115e18d42a985610fce1f94392880b0f2639ac17489e5098a1d8425689fa86f302bc10082d306e61e6404942d38126242c48f86fd12290806057836b107d02be0af8cb7197215c410f815f196e32e411f883f040202bc1ff83790bba4604117826b1b4a0b4a1bcc3ef08363df47a8880d1b16012412d8f250af6373c83e82ee815f20fc10083790bba057c11f8f5108363df4049825b101a362c024857b012a02bc1458e111781096e22c802b04b50de60af883f0402087c11f8f51196e32e40498b91230208bc13582d3235a3abc1f9885285a70aac20d8f7d1ea232dc65c845908ae10746c58049012a0a2c5e091530d460e241c682d2840308041bc823f0bfe057c7d982011ea2024c8c082670eb2235c8218d8b0562257c4b086ed12b50de60af8379196e32e422c91471f410de60af823f1ea232dc65c809308b2115c20e8eaf07e60de420c834307b6099435191530af90de62c580928403057c7d9823f1ea2024c1bc82011d5e1a9c1f98949055e0ac47928d8b12ea235c1334201847e0de40af8fb31ea213bc100895f136e0abc1718f25053e2502277c15f22ee0fc67818fa086f7081c7924379a4120fac8c0822f0d3a13ba100c01f06f20ac410043798126252437e895284b70a7c141421f883e106c2e181ff0b0608ec480815f196e32e411f8093003e096c1bd84650af6080681a8d8a83ff057c65b8cb90ae1057e11f81ff02be0de42e085bd07e2107c01580170836288450b893d0afe170c2ed891b043e256c10082e11db90fc61bc805d03fe14fc2cb83f10cc215c22c8c5d90afd0fc602e80930b221bcc1f88a068b37088c8c04591883e106c51485c3124514fe2de805d142a0fc6331857086f3057c0ff823f0126107c20d837904820fc42bf85830bb617642f486230b3614fc22785910b2e286c3768a1e8b230d0c19b80930056005c00f8a2d14621bc42c889b28b3716642cd8a168c47106c20f823f03fe057c1bc83f10afe17a42ed85bf0c46256c49e82e11e91188e20d841f047e07fc0af837907e215fc2ed85830bd2176412080930b3614fc322902d0c4628d437e89ba8c8b106c2278343066e00ac00b801f0b2322b420c43f18126288451286f9140d0de60af81ff012621ac12dc41f083615fc20f841b0b86176448d891f0dda248a0afc23f0126116422b841f0056005c014841b064e096c2bf85c30b0642e42ec837b0bd2088419b834304da0f442e2864507e2162c20c9197072a0eb40af80e70b220de431388b88b23005c01480e70c4e23421bcc017083e106c2c185c30afe00ac00f859916660de44b4458b936e26ec37789a687e30c9c00b802b0442024c1f8858b1436257c1728edd040625fa2c5c0930dfa1bc450843f1923e1bc4491425b90d607fe049802b002e01743be81ff04b6162c5e0822307e219342c887191042162437a8a1f105f198434888a890431df40ff858b17820fc44374719936616244d545918efa162c5e0825b0056005c1d582228b170a9c12d430986a60c22232c4590ae20a7c2e2425b8efa096c433858910dd0ffe22c83558d4e0dac40d85e484b708fc0ff826720861d641b982650686460445286450c1e25e42ba85ff17220ff47f68f8683ff1df411f802b002e106c0ff85c104b616342c885931436285c4e28327060608844bb89df06aa18ec1ff844b089e12cc27084ed00be27c423288a287ff115c2f483ff0a2a091c778425b802e007c48b858b0b12243448d8303064e241412d87192431096e4888457002e00a4276851504b621fc05d8df883ff1df402e823f0056005c5e0821f104207fc48b85891236197c2b841ff8b1a164450b832704da25dc1b781ff13560b9c76e4821926a163447e477d8b7e1df417e831488cb02ec23247e39e8e1f2e1478f1a8f8721dc43986ed10dd1e8e439879990de1bec429477d9c2216f4049802b002e007c014887310de1be404c453f9396273c37689d2815f02bc4a443ff88363d542bb8f46862b208441f42fd883e00ac00b90bb0c8615ba17dc4ed00f508fe049823f19720bec2f58cc085f7106c65286610cbe0d343318457005215dc5108a290bea1bb437a86cd144a26bc65a840d07320ec429f8065168908fe152809308b2107c20d805d0bea17ac2b8857f0b8a08fc2b7864305f60bf41278f8b08363e3c2bb8f74849f093c51242fb883617d400b801f05f610e403f87c485f70a9422c805d0ae2171420f856f0c86194420d85eb0afe17d417d844b089e3e2c18a877d07fe3bb23bec93d1272164447e43ff85223c7218ac05d08b200ac00b801f0506352415c901500f50bee496890d139625a44e4859103fe3bd211fc2a508b201742b885c50bd617d40158017083a454c3be90bb04360c5426b841b083e15fc00f8799047e10e45fd424f94421bec4d7423f80ee) (ReplayFast.packedGroup 6 0x204c3ef84eb015e1bac2a7895284fb104405740eb815e104407541c5883a106c08084b0822b1de40e240f9883e18b431786370ad2285a077c8a71166227c15b88aa81d706ec05780f50bda107c02e8329083a007c0f480eb0e2e14d433083ed10be03bc28f90870db24874315862d015e1bac13e81c1022a21bc33988130fbe153443140ef865203d405785ed037603ac38b81e90a6a217c23185f1083e4244307856901f209f408a80ef0c5e18dc50b411586c20d6c4d940ef837609f40e080af0dd603bc088c67310dd03be0e080ef03d214d40dd841d0836204c83381150222017c05b845109e61194248427d9122227c4558885097a13aa07cc0af0be2107c2f681e92122183c2b48b270cc206ec20d85c300ba08bc13e85830eaa482c1a8814d01f2224444f88ab111a12f48ae414d8c7618bc4bd40f98376070413780af0dd603e40a6854f134d070626284bf1415053613781bb015e1bac322811500be099c0fe80f90a9e281c5058a0312e616243f740f9815e1bac3ee87d90aa21d5c339837e81d706ec07a8463015e17c4375805d0652116422b841f083a106c32f83730f3a1c2417e851501f21a8c315862d0cf2191c0758345034223c40e0885b0056005c00f802907fe21dc1e5809881d7118c90c81e903d60174075816f029903ae02f81e9037602bc3758257228a3c440758382838327fc44d89a313ae25bc05d81c087ff12e425a889e879714847e843838056005c00f802910a621dc419809910b6217c1ad84cb0a4242ca0a6c457083a007c20d826523020d2481a88f10a6e06e207cc3730cbe07a40f5805d08b2107c0158017083a0f940a980f90c560e4432391870b360a0a07cc37308c6115c307868508921384135853706920ffa07ac0af0dd6106c0158017003e00a407a86cb029a03e422584b3070606ec38b879d09c2026442d885f0a420f2a1ffc01f20e606e41fcc22f20690f2e19587d90a950e0e07c86350836112c0a680f50d9602bc22b802b002e007c0148717013207343ce84e10a2a217c29b85211d9903e607a841f0836170c02e80f886030b5c1f18e1281f31b2c22c8017003e21ac42b87a700fa0c0407c82f30bca211c2e48f8e81f321ac365841d003e106c41d87cf01f2217c21184928603106c332865f10be21bc211858f198d053607a868b0d9602bc375841f0836170c02e84570056005c00f802906d61c540a687a700fa21ac42b886f013218bc2c7882d0cde202445f8557038a20ec42388f705e6217c29b852119b50536057871506d603d434586eb083e106c2e1805d0056005c00f8029089e112c31a805f096621ac437809910660d841808809102622fc8338557038a20ec42388f710be148408a814d0392213c1cb8836856f18bc05786eb083e0e0c41585510cde1a0c2c488891146085415b43838d1602bc375855710f60714442856311ee171c44d85210da107162e4838281eb02bc31183f9015e107c20d85c307fe21dc384827d039a18d442981bb015e1bac0158017003e00a4435885710de0264423835d0c5e163c0e281cb079619c441d883710120fb407a8757035e050c0a9849f109d18d620d8634839b00ac00b801f0052073231ac079089d0ffe1fc887704fa02bc384802b002e007c014886f10a60264423882d09d50fe602e8017003e40d404e83f907fe1984179807d0f4d0ffe00f809d206a005c20d89d30f8a01f465482f287f30ca431a801f206a08bc04e80af0056005c014841b01ba113c225805f096621dc38485dd0b0614d427985fd04de0ffc709826506a219141fc81cd90a602640e6883287f319344d189f707f22632326c115112222341fc88aa8c8b02bc37587530eb61d5c40a87eb06ff26cc1bf899487ff116420f841d20c6469c1ff4635815e188e38688768c4311e416b437f8d1a0f241bf45e390de213c1ae867107921eac4044563845e474229ac0af083a106c08085350961154e05786eb10e621ac437886710a618bc1ae85530ce2449c2b1458789da01e490c4329815e17cc0004229815e1bac20f841b065208a411585e3108e21ac43b85870b8e428a17dc017003e0bec03f45e3883e106c114822b108e178c4354591896613a4271885b10be033c898883b016e473209fc349066e04fa24dc4fb0935162e22d908e8b070fac357457d89921dea2bdc5a90e810cae377832a89b301dc26c41c782fa071a24cc41d093115c6162897c8ac313e489245578dde2d021dec36d0779037611780dc8a7f223c8d245098c821c4217ac46d0a1109f617a827c8937188424d44ef98a61d72267c557226906566298194839f05940e7446588ae468a1ffc64f0b890e3620e865309210b4e169894286f31984348805d115102f64f480bd13050bf620f86430ad10b4e1698a110dea282a169c6ff0dee28c213ec3eb0bba487212dc6410d221b2211fcf53051e3c9a057c0af000107fe20f841b0b21057e18a886a815f09f42f4809302be07fc12d83dd04fa32dc65c80af048208fc2b888730bba21dc376886f06de0b4c20c425b82be08fc00f825b206a211c2bd8d8a85a7005c00f841b15fe1e9213ec27d05a6057c7d982fd1b160ac442342fd803e40d413ec15f196e32e40ff82d3015e090411f83dd07fe09f416a8f25066e106414782fd1a7a485c153884285fb005c43c81dd1385)) (q (ReplayFast.packedGroup 6 0x11843d8886520c901e61c5816f1ebe0a22015c533124d00a6144839b0505007e043808b05ad005e05788530056005c00f80290132024c03c80f50dfe033a049c0bd012502fe332917e817b01e435f80e1012602f403c870f0e0a03ac03c83a50056005c00f8029013221bc4168877109e02fc4258afb0d0503ae1db807881cb114423140e1815e038442980eb10c5038603c864101ea218a05ec079017a1aec05e80af01ca07340f5805d00f2115c417886310ee038405f886518f5038620f841d0cf902f64318093015e03940f581cd00f2005c01480f90dfe03fc07080cf0dee02bc077805d00f220bc08888db017a3702088c459083e1074182882f0c5622dc33d88da81ff024c03c864b01e903e6057885281df197c33082d281cb01740158029002e007c04c80ef01ea024c0578853106e072c03c8457083e107433e882f0cbe219443b886f105a0f3c05f833d19a231ec42d8127071a039207ac0af10a601e437b837910ed03be057885300f21aec320809301d71bfc43740e5802e1074014849107ea122a067c64110dd02fe07c80ee815f01e438980ae80f301e441f807901ca02fc00b801f00f601fc27680af019e1c5c0ff84e908ae14540af8fa0819f01e400b801f01ca01ec03f80bf09c6048427684b310e602bc375870d001a053407a80eb08ae14dc1af86731012202c3f880ff019e25bc195898281ff1a0450840cf84e61824067898d072e2322067d059019e0cac47c899911b6054c2ca40f580f2005c00f80e500f601fc05f84e910b503ae03c8017003e039403d807f017e13b443740bf80f2005c00f80e500f6017c07f8115022203ac07a80bf0ada18b40898141096a217a0a0c915140625cc115858d04061e5a089c079002e007c072807b01d6470442d40eb81d621ba088cf97022a02bc03c8017003e039403f81130221045603c8017003e039403f80af10d6107c20d857f0bda112a075c07901d620fa089c41b0be2112a075c079002e007c07280af0cce01fc20f841b089617b42bf815f015e03941af88730c5e1bac02f87f91012204445f872701d608a412840eb815e01e400b801f01ca01fc20d844b0be201ec0fe81411f2e218c07f841d097a15f44f886d3040625ba072c0af022a00ac00b801f00521bac43980e50e121c5417e809910ee214c433863701d620a43f886aa81d7155c0c683fa81cb044c03c883f10e6069442381610dd600ac00b801f005221bc1af862f0ce2202c40988150fe21f7c39181c110a6039441b81bd10760fa404c88050e2e20b40e586a90a961a2428f86e881cb218c03c883f0226058443981a5108e070442982e710861bac437862f06be19c440587f1065220141d0882d10a621bc317884f01ca1a341e4826f1fea094c075916310b606ec0e6833704710706375886f10e601e441f870d10ee18bc1af867110161fc435641a58dd600ac00b801f00520b94429870d0e2a21dc04c886f07ae20b41af862f0ce6202445f85570662063607c883a82c3045420f841b02221e9c43581378bda15fa08ac0af0be21e9a089c329083e106c05787a70be217b42bf886b1ea2044603c883f0b1a0c5417e886681f3147c29081c510bd03d63218017003e01ec17d856c81df149441d40eb803e1882072c0af0dd6178c42940dd81ba0ac41578d6c81bb35d415a8f0e80f301e443940bb86720d241354079815e03d42318079017612cc07280dd0e1220b443140e581ca1e74075889b07fe225a075c0eb07fe12fc4ed40eb93da132c4eb40e581ca07044f684d513ed039644f88ab097a226a06ec457083a106c25488f1020214ea05dc079015e03d42f8832901d604440578079022a073407a84630bda17c41948449026e02ec057836b0be21164015918105060f5442140bb80f204540e680af08060ca407a85f10bda03742318449083e106c2e187150e1a04dc02f80f906d61bac02e84570056005c00f802904ae063481a80ef03860ea41cb82230ad2412c306851501ca45140c081611e22069405d88770796217a05dca0b13da276c4b980bb0225070e43181c9106d0636057840306d60ca422c8457002e007c014921d05aa0274504838b11ee0e5c1c985370a32037c33d88db119a0f2c46441378e1a1c541b5805d026e08bc1ee82d50536460209bc45908ae00ac1d683950a321a8c0c6841f002e10740148213041e037c2468cad0ca9045606e80f508c604542248ea8822b03ac03c80f5015e17c41948111815e1bac20f841b0b8621ac429883306d61c54386826b01f221bc43b822f06c219cc3458115108d03ae03c80dd01ea118c05785ed083e106c2e1832908ae00ac00b801f00520fbc0e68111089214c4075879d0e1213841e38537069208bc81a81b710ee20cc04c885b038620ea088c41b1d8e3b243d08eb881d702bc1f780f50be203e420f841b0b860ca413381fd01d621ac425886f042a219c2c4855281d702bc375835306121374405811080f3037407a8463015e17c4194841b06e2161c03c80f904ce114482481fd09660d2409b80b701d613a405786eb0056005c00f80290132216c13e886f06ba301a13ec809101641643df859081d702bc375886f01d6212c006885281d70d64189868281bb03d423180af0be2106c075858701ba01e407c8451096609f4429886f037602bc375835d0ce6) (ReplayFast.packedGroup 6 0x17ac7a4829302760f3c0a0873d0f22015c2f58f4921ae0baa1fecbbb0de22ef20c8c1911399069e713911f1ac9064615590a482e30904031413b9f0e04ec0c8817100ee393c7a48eed1f16059c01c8293048e023c39e879121820ff20b8cf8707ea04ec7538ca7010e3f1427e902b009621e46d29035025e069c0b842ad884a02720b8cfc505ea05c20d3c447034e020c32d837309ed05c688190b9086d04ee09d81711f1504ee09d83f51f0e1dac0b38e4e82e3360c7768f8702e206340e1813b0bd600941238f1d107a0ab4390884482e33bb46c183f51f0e1dac2f58e4f1f123d24407829302e104ee09d8ea6883701443ca440380760f721ffc2ad031216b209dc3f51f0e1dac2f58f031dda360c7c58e4f1e9243e41238293180a04ec83f8df51e3a0aac091829f056e133c47a43fb82fa111c0d384310c650fd605d8f74822f00fc18d8179022e303a098c13121a50c6630691f8861f22f425484fb0a350b0e33584971805064627f81ca817717ac05d41718e6a050604780391dd904162b3862a81f3062438f40bb88423e1c7a480f90282041405d84ff02e206448b384af09fe0b0c147827d1e390b0e210844b1f0a3e247c58f91092e10ec3358bd7180617044c7851a817702ec6c18141061e04160828f8701f2168c02e817d065632a467841058176360c7c380f902820414210830f09fe05c40c884af05850c3e7c28e4f08363e2402483fe8227019c0474105828202ec07c8f491f0e3e246c18f8b022641e413e8df51c9e019c082414181f23c0c7c340bb81763e1c7a480f90282072c27d8daf084221e40cc84b1058710847c2844b1f123e2c21d8c9c8283072c27d8daf084221e40cc84b10306447482681310282070418c91ad191a3154632828f1809050682983fb1c9e30146fa40f981763e1c7a482c3061e07f41fa8ea71b0605047c4804903123c643a187470ebe1dc407c8e4f1b8a37d40b5911107fb179c7c840f99952329c0b38a2b040e03e46fa430f9d4e0ff418782c31b0601247c481891e321d1c3e98c0b1f090ff61618f491f0e05060a08d8287eb0b0c7a48f871d4e3e146c1804902823e2420183d983121ac43a341418b4605040c68e4f19263c72187c2c31e9202ec7c385a31dda360c14980490bce3a9c7c883f3061e3e2420183fd0e8e37d43b88dc5236e393a187c15309f2210442880b9075a1462161cf4901763e1c025830f03820b0a187cea71e9202ec7c3830f07b23e141fa841b88763e2a1fac1cb09fe125c2a187d11c9d0f662d18087083d0c3e0e584ff0b46021c0a98ea71dda3e2472780390526059c0c3808f180a1cd46fa8ffb1fce029477442c3839613f427d85a30d8e0a9c19585e722a60fd418740bb81763d2207ad1b500cd02ee05d81fd07b102ee69a80f51f0e10842d183511d4e1f147c5844f1c9e092c42a8a8302a614c405d81b30c063e22081c103095d03d607a8f870842168c22682c31f0a3e2c4a287290f6644a47c4885502a503d67c3842108363e1c21085a30f8a3e2c7768df5089e251439587290e6e10746c18add10aa03d420fc1531f11107667981cb1e3a13fc14780672105106e2428ffd1d76049c35e8327089e13da20ac2a7072e009c82344039d4e3c647c440f99dda03e478e43ffa37a327a1fec03702d62f1c78c43fb85260a3c76a41139dda3c74149811287eb177481a430f8676197c8b48ccf17fe206c147830e829b3cc41fa40b586920cdc02780b502990fd684e850b0c2615ba1eec089015600b2089c24702250f661e782670842113c4f543d788e202d21e7c3cf1a690f5600d8158879f485c7b082491dc10f2e8b5891322b10f2610185d0878f2c24315834f07120f0a1cdc25d08290e5e18d817918210e366bc812087071cc4033437f88f240d21bcc1790af20c6c091917a86c3048c870435f8912402a0b9c4771f8605cc89f435b89f6454a1acc6c702fe0a9c18d83c3078a0f6c1c843518b460cf604484ff02410cc68a9832b854e474a18ccffd1d76121435e86c106320f4427940f9807a022c14e80f885a7169c16943298b4a45ca190c46d09510c562d4829f229103d67ff87b301ea409a189c4fd02410c260be8632860b084c0db4105814e041217ec4fb0a290bee02782da85b33c0c69d410580920412169c50302410b1e12e9132802f07cc33b90ff002e244a13dc1ed04f509f627f827c856f16a414f91d284fb05dc2bd4273869a0d1c0d7918a84af0abc165878312c9094e360848284a3048424d8d78847b0a5c8af42398b6a0482118c7c9204d08ae1668282809b057c2854017802e0132114c0170b95088e00b865680e7005c0394213802e279a107c0170641080e00b91e283ff005c16c4103802e040a0e6c0170461072e00b9022838b005c52141c3802e376a0e0c0171c4106f600b8d44834b005c2f040c9802e03220c6c01708f5058600b882482bf005c3494153802e424a0a6c017215d050600b8e228243005c23040c5802e0312016c017005904561c282c90509044e0248be4822313ec27e915310d104164508c9e81ff002480c40f9802e25d40f990ed058e4454190810481eb148c86140ef80ca3a92075c2af048a0a341ec40e1802e1eba06bc51f0312035a067c6c7220902f614a821c815f005c11b823d0059026600b8927242a0ff2049c0170116))) (q (q (ReplayFast.packedGroup 6 0x15a6045818d03890c462a083108ac7022427f81c31b7d087e10f85368abb3bac0f78f1a85c30b8489941cd811607cc0e688988aaf0aac4ba82008aa7384c4ba81f3073a09dc10d454f831a3c7a2a5c27d1c99102618d847702fe0f1a182c08906090b76043803d03e60b1433b820e85430a8412e8077066e0cd4204867705b914ee7c080491b1d14d60c291ae8a633bf479781ef848e07ba27bd0471aee35ba277c5df02410a362dd8a9483df07bc1468c4a89d7458c15644dd84961372274c8690a29137601983d2899f06347c344c5853e1312265c29f056e15ac51944c58b52007402d82871ba223d21adc2b701c2135c1ad44c383521fd2219c7f30865128601f83dc834b021c27c8f3d034a0342219d0370865127e0ca8d0487d305f434343db90fa04e218ece9b1b3222620dbc40d036d03ee398827f057603ea0dbc29709dd03ee07d81b6863333d401390de85a3481c18e423d8d3e0b4203cc23d08b601e2168c6a1024107de675829f0b520c541c58287004e07dc0fc82db1b5a0d1c19a83e9237e1b0c8fb85c4816b0d2c05a41c7807a451403d41498316029c8718767029104c67e48f0c819b3d247c3847b019a121c2fe80190d7a01741538f03229e071c88d8b2709fa13ec43487170cbe454a066cf8702620334168413188f61afc208911302fa01746d7813120a207ac604812f23822cb46d283db0e2d0b466c18f8b1e3a0b4477640cd9f1a0c640258f8708f604c40664491848e41fa18cc4871f0e3bb47c782931f1a360c158847b1f161af41238dbf20fe393c0c690f8819b1af4045817d056e0a7c0e3911308220c6459084fb078a123c88380cd007600b2098c17d026211ea243c0191f190c461888db088f7180400c85fe817f183430d8491017d11e62d4829f1ba511964c98db9208626447f0445792ea0c061808b228803102c200834e887b10cc1028464884f10ec483416f82de079a20fc31f08ad107621f90c2882b0c6c0258087007a07cc14d8677005a3a5c8ba4017807a005a207d02b19490c16055919d02e505d643e84ff011200fc0ba905b060905b60b681e287f70ec40ac43f5a04243920e7c109039d0f6e59383be871f0b143aa43898b3e2f2a1aec9d1243612421aac575217d0d4e09183968667488c370869b02410cbe593842d1a950ca688f8311884e438a172c641093d0b8e093841485c325d413bc301243905ce6418172812713e4049426182ce0e3a126c991098501a621e8068828f0cfc0a3422b8b5e08aa10ac5650651084e24291aa8387017435941bf803233ea034c03300d1051e1a48b5a81e72ec45c240bb842606e2030caa70f8e2aa200cc01907e9008e1b1821c80333e1c3638ca70bce3e1c03081c3017617ac0a38871003241ac2d1802304ee214443686fb0c5e0d747ab81fd054e0cac079884110920b9c10a883c828f3e1c781806180ba3e1c36380610bd6051c2f380238032014413080bb007a3e1c2ae85a30b8e0a9c195856708f625547e28023094221c443684190f5218bc1ed8875083a21320a3cf8723460064028826101763e1c2d184fd09f60cc206dc51501b6051a030c5eb0032014413080bb007a3e1c3b5855d0b46171c153832b0d8e179c2b3847b12aa3f140e5806103622144420886d10e223043f6862f1eae2c7430285dd10e9018601e847b00a205f41fd911b078a146c197831b042a40dc18884371eae176c02cc05900c223ec17188fe80c30b9c172892480b324ac48482e1128d006665380611f0e01642f580bb0386006413085a30bce3c0c19981be80b301742f380bb1f0e016403085eb0b460ccc0df833b10362cba0dfc5a30bd60cac2b382a70d8e15744aa824d1f8a206c0df43338eda14c41b58ff106a9018665385e70bd63e1c05d855d0b460a9c19586c70ace0d4c4aa8fc50032018422a83330bb241121a9c65f0cc21094667406183fa103c438885100c20854424863b06a603ca02ccf870176168c02c832a866709dc1888f90849b1574199836312aa3f14008841e80b302ec2b38f870ed615742d186c71b660e24200840b08f2121c02c8455086221544aa912e80b305f402c91970c6613a41a6824c871302ec7c38db302fa1b1c15385670ed6157488d83c5063613141a2834707120f944aa91530a36078423e914c898b05f43638de10a3213ec4aa848f069a40ac21884e9037207a2261c3272086087225fc28f1e5503e607c8d891d5a061472a40f981f2358c0c38d5a881f2104428883d00c20b9c7ab4059881e10c402c4487887210c42434479a056102c907406180c21fb423c44b991e6472c4fa86ff162912d65318a5b0dfa294a24fc327114a0872249ca9b14c5121e21c840f08720164241c71b1f15108e7c48be31c9d016602c842288d311b423484f288f738447658990837f21040df883d05c2211223cce1110d91196804802c88c32a4442e8a8e88b30fb404c4457890e038a130c66504c110968e58e0688473f94219441f8046086a20ec6ed09850ff61fe8ba28283015c8b78f06817702ec776413b87da425205dc0bb1eea04ec7c385eb04ce0f3c3b58d351c9e3d2414981411b0629ec41e8045053e070c78e90f903de27520a0cf870ed6393c6538ca90d8e04ec04381cb038613ec0a0806702ce37d47538ffd08aa452c896895511620c7c2448bcc8283) (ReplayFast.packedGroup 6 0x3e44363840d02fa20e421243f1837602442598079000204742e38f8905423dec2fa8f4f24263ea2150c03d088a01448f48abf135215ec03e411d89a20a8408e803105760fc208ec4d1023a147c269c2d91a711346150811d1a7e00c415d8fb0823b06ec048811c83ef45540fb438988760e2206bc6eb01ad073601f81cc88cb00f423240178382005a20ac1c10829087e4c9821e828f0cdc0a344c98bea0062216c5e900310f06043808901f1035e2e380d685430a849008f4d1e063d4a14ac2ab056a3c744ba8f8c823b01e414a805d078204721e9cfa124263de21e0c2df0781047616f80cd056200f425985c707a617c4232841305ae2aec55a84d5097a132451d8ab3156204748bc4413811607cc2d4818d12ea0a741698499196209dc3dc43d39f62484c7bf4295852a01e218cc12302f63c0c18c429580ba0a8486a829524023d447a3842d1e190a562e382951e9a0c760c6800085433e1c7818f8c816b02d416d429584ba17d401e8295063a1864150439b80620aee125844107a50ae640186e10d361452150c39b0542103412e808b03e6471c107825d05720aec8dd8a0d082607a21aac5770ec903c61588fa11de2091c90982931ef20bac1aa8abe80f303c403c84d10af23e842698d388af33e8490990d51ef1134626880791e99134e0188441034d0256122804505620a4c04a44d181e201e4127c5f51f4504be086878482270114220902481e33e1c03cc24f00f2044c0978eaf01e200c422081a71d3903c67588e8b01e20e0a0dbc051036d03c601d84b30b8e31dc74e8293048e07bc90980f11d263a94021808b036f47a455f84450389044e12780792402044c0db84d100e2134c149921717cd134e7a88031049211044f18f0d0306063443e910e89a300c477a8441034e3b720dbcef71ea60a4c22f8fb0822706dc2688113070734ac69e82930562091c0f78d2720fe06340708d3b09fe062c682411382f612cc2e3803b0246223c82891ed03c617c41f781831e0612a48bb838302263d5a268cef51a3a05ec01d8123111e41448f684d10be212cc2e38edf1eae3c0c254917723ae3b9a0dbc1b71a7e05ec091905103c60fbc0c18f5307070ac414985ac8633234c55b85fa836f349444781b6861f00c43cd424f80f2093c75384b300be120c7768f8d1e063e2c018824913c6060c87c887d1c9d093e7538079049e09a60668d34849f34d40bd8123082e093c7818f891f1612cc0bd8123082e087c31c8f90849f171c2fc421f864e263c071412f8bea3ac2089cf4f23ae3d1a074c0cd1d4d01e60898079025e3bd40748def19fe0a4c8868be681d3087c086807101d23c5c045824f0b5206347b789f917c63d6c6f48e48849f04340748f70843f346469782b10526353c78191b51a9a019c0018d0a825f01e4089812f043e33dc0188441034e3724038877f049237546f289e3011616a40c6912f1bda13fc0c58da6843f340401884411be2069e90b83d2825f044c03c8267096600dc097821f008a110408684dd0e661e143cd8729056a3ffc0d382490af23c0c8da910e834f3b4c0c680e11dce13fc0d3421f822601e4097821f1a2a099c2e3817d236a019c69582b1048e0a4c59c824f1675087e68d8d1305623c0c8da8d2100ce3034681412f825e110426e8f52825f00dc6928d310562091c14981ef20fe0bac69481830f160e0c8854079822604bc0008079043e17d4705421f8bea00e467c8dbd008a01c42208249204a37644f18729030606347ff8e09203a062c15583191b5501e60008113025e01e42fa8ebf1a8e01c479a8f0304fa3f2c5f18e6c80f300042fa8001022604bc25985c700f2345c09c80710492043451c8e9504d206342f986e71d7a3b0c3668a4480f300e469a80710882092408689e30f0a060c1558f0321f23c7403c8e4e825f3bdc2fa8eec822704bc26981131d5e3a741588247005e07bc83f8e931d62063407084ff01f1044e01c80cd0782087c7a882931efa406c6fe87431f621cdc8da8112843f12cc2e3817d0afa0ac49098247052607bc83f8f7f1e36060c3638f030be20a7c187821f1ef515f60be84b30b8e3d4c3638de11e0646d42f88519131e3d5c22e833316a2019c6f144d39dea134c74583c1a1aa03320dbc4d31de904be09791b51d6205dc27f80890966171c28c908b0d6e1b14604848f036e189411c412f8966000409785f51d4d04be15286c7081a05f478190a7078218542be81e1025e2cb467e91dc8afb1b5c1f28cfd056e0e420a4cf891f22052472740e9806a011412280e88af304e451c4559a36a38f2269cedd09a3484c77544c7900e15e21f3c18901fa3db457e42558a86131a114c3490b0243ba05ec4f910ca0a5489b822920be0f9c35c82551fda036c33a80bc88df0ac480d80c5a07e47ea040c4450862014455f91e90376171c2518081004a0314158846f12a1131e1f9866b0d9a1c02237c4c709a613444a68883238225620e2c55b005a07142378080818b171c012801f0562252a040c4f90ab6187409087fd0ab20cdc1a1823320ca020406291e68af747944c24579887623a22b7c57708762f62054c051007a1f847098975053a02a41f18277039a071a216c43b1409021649f88d30c9640dc042421f970210b45c1406980d244a2042c21f0a7101a63de808500d115b60be86c70a31)) (q (ReplayFast.packedGroup 6 0x3c4040810b02d60f9c09880371f52484c7bd8abf23d215d436d80f91e460a3c866873f011d03e604881750fc213fc77980f905261242098c1391a7628ec0c682d6810303c408e809109660004054801f01ba024c2e38cf7026237ec0c682d71bae37f490981ef1be6372c01e80808263007c08e8001015203f43a487d51bfa09542f88e0281e3047404880010152007c06e80930206171c3478d391bf232bc08583e71f3e0f4c0788abf007a15d42f884131f4e3c841f98547219a075c3b98800823b024425980a90002037404985c71a563d3408e8f4f031a0b5c1008f0d1ea2109c7a38abf010215d401e8a011db904760488093003e378c0b5810b1e9a00042e38543031209845f08f731c7a1dbc02484ff1ffe3d1c04b8175040102a67c6801f1bea024c7a482b10b8e0244098816b1f0e0f9c7c4818d02a60b5c78e828f0519007e00080a9023a0ac404985c70122057417082d7003e0f4c0db81c524263c9410381630d8e234a0e2c5f1038909361af8120838b3df42598f8307e6151c3358bef0d4a2fc20dbc11d036e484c80d83d91f5106de08e8001003e0f4c04885c7012605741708f1b0fc63dec1ff82a7063605fc3638b8a803f171c05481b70076047455f8051003e15d42ad83dd20ae394a0aec1b7023a000405480f1003e09ec126818d038a484c77a815d1e4907162ae8f7c803f06dc01d811d01520ac404981030b8e12cc55f844500a247a421881c5003e02041e089a511bd06de08e800101220ac406e80930b8e34e41c18d1d05c20b5c0db8d2684f704740c480fd0e861d1c39b87d304f60aec6058eea857703f43a387d303123f246058f1a84f709ec7788eeb235246c4714427b80720a4c0478167181639348d48f78849b3dec7cf8ef3203600e414987430e6e407c04782cb02ce3c8c8d48e5482eb022c2d4912e8153000408e82b101ba024c2e380911a6a329c6548f8702ea3e2c9098f7501520b5c78e81b7851e0a9c54a41759dda054414991a9053e05fc5568e4e8263007c422411d8126009406e81030b8e12cc04881b7049a34ac64c8f4d007604c42ab8f51084e0472098c09301ba12cc1268d2b00763d3464c80250206171c7a8813102ea38f2098cedd10fa46a40c18130849b024c7a441b781263d4a0bac4c7023b06dc7a340dd8126040c01880dd1d3a0aec75740dd823a024c04880310b8e043c06e91c90f0a0ac47a7831d0401037644581031d4e047401880930122043c0ba87850f360ac406e8183030a1cc4720417580be12cc241411d82063aac049810f023a1e141588f4c823b11047d040d78bea34fa049d201049a34d408e810f01260ad43c28441058102f60ba827b1fdd024e05e84b302060474126810f01263c9422080310f36060c0c291ff08aa38dc1ed8a3e817b3c84049c30f05b6035c08e810f012611043c282ab12e2116c4ba80311c361ca43d988b520021e6c0c1830f03e6040c2e384b310fa0c047bf88870a72129c25180bc81270c3c16d830f012232dc0818092861f047408780d71f4211043c282ab12ea3e8a180c09102ea3eac1d9903285f73cdc0388efe85b70474087824d05b617d472c8fb1030a110418742db821e00c4259848323923e340c68f88812705dc13f80fb0166024a07dc0fb0c51093606b92011f163e1c01e82db1eea01447c6811d19520a842f98f910cd609340b3816b1c9e0c146fa424d9f22151c15184b3049a0bec0bf8b7285f737d408582fb1c9e05dc53042fb830a40e429a42db9f1a0a84213429d9d1e393a0cac16b13c1035e00085f51f0e000406b85f5023a05467768f1d00723f244de8291030606143c08e4f0e7a21f4047816b1be9035e000818d0bea17cc08e8f8901ae3e42097d1d306be488208ec11d02063ac208ec5f502063a9a05dc03d01160a74709897503e60f8c13b838b0176086c1ce839303cd040e000810305f60ca42fa811d025e0b6c7a6412f8b8e024400081bb00f2155c0978031203a1d143db912902a20aec65c8f7d0be206547da83111cad05462e38091000206ec03c855719323d1c2f881951eae0c4471e412f8b8e024400081bb00f2155c61c8d3d1a5617c49098d431a660c4424f411d8b8e024400081bb00f2047408182fb065217d42ab812f05b6054416b830100620aec65c8dfd17c6158c72b43019a4e33dc14782a702fa46d40338b4885b734e41cd8fa082a312cc04585a9053a32cc709897507c60c0416d821506920d2c19b8151056e159c3428955225e477c25784ba825f34ac7a88de3088204ba194c2fb0206000408e8d3b006217d47a782bb1f510bee0818f871a6a00c417d8f4905763e2a17dc1bb012234d408e8f89000201e4150901d0e8a1edc8948f75195212cc241812f1bea17cc7c885410652065472742a185560ad408bc9751e39040e0dd8091096601e400085c709a217d4081812305420a9c1b083530636045c1bc872f02f20c2c0568e9701c615942b3825f09160f1c30b8358854316a414e8e1312ea07cc6e983e305f6209a081c4b3000206ec048807909a204741f885f50b8e0a8401e82a7059e1354158810305ae2a5455c828f0fc615dc7924103854200f404581f71c2625d40f98b2707c6040c05d852689ab3d447a68f471bc610ec3bb855889a306ec04884b300f2000408e85c71f0e033415185f3049a) (ReplayFast.packedGroup 6 0x2ee02481951f5639648b091f11f71025e0388079056205ac04b8207018a00040c68f24812f0ac40b58051006e00040c685f10f963e0c8b2808e80f301e47c08fbb032a47c472d407980e23e040b58049040e01e47d68f29031a3eda03cc0bb1eda3c62038c0791eae01c47aa8f47009245847a74071803e3d2c01284f90242219403c8c97093601c47a9407980a217c47a9407184a635e2028c003006e025c0db8051052601c4753816b011e1cd47ff901b1ee901c60018ea7012e014414981b700e201e4001803702d6023c39a8fff1a6a41ac078405181f6014477640fb812e000c753816b01f63dd41038f1c81f705ac0db809700e201e400180371a6a3c74835828f178e03c2028c0030122025c16f807100f2040c0f98ea701f634d47c68051007a111c23c807e81f73dd47c681950b520a72078cea701fa3e2204bc1031f1e025c0018ea6812f3e347a482591dda025c7ba8049032a03c47278f1d04fa3e1a04bc2591dda01c469a807920d63e240c4809100063f2478e80fb0e86025c155816b0be60c547c88545029103ee7c4875f14563e1c07d8e4e84b301c469a8079054209647ba906b1f1241ec3a1875f14563e1c8da8e4e84b30a847c580c5818a400a038c045000606dc75382591c9e09ec77680711e3a3e2c7c6806305560c5213dcf8b00063a9c0db829500c704240228037203a1e143a487450ffe1c2c03185930b9909660c282bf1ec503c615a90171379000e00180f11f19000e0788f871e0603c400191b5084503c6231800101e20964221843904f617d4081800301220a3426e8f4711d21dfc3de8edd0e96155c80e428d800600dc65c8f7d196e3d444e081a70e8a1edc8748575042a0c2213dc0f10872000c2fa8fa109ba3d32078c5f502063e9412c8443020610e4001805f006e02447c08fb31eaa092c47789e30e523ffc3d989bf200610747d6855701e1096600f825902063e6a130c24b04923b8a12cc4390006007c2fa8f9709ba3d2a001c01f04c20964001875904f60a3421c84451eee3e5c47487bd0e96406c15dc5f51e950a36231825884f7096400181030eb209c600f8f9a8007096413085f5000609ec155810304c202dc04881f700ce3414053827084f709840818d4104b20c542fa80671a0a34ac05382b104e32c94269400384b2040c6a082611a4e0ad42fa8d2b051e34e48da82d900ce000c68242599a6a01e412c80cc84c33e3400f8f990eb234fa077c0ef1d810956815852b205e09c41f281b3067204042ad865884630e846458180808f34d47768f75048a011c69640eb9dda03ac78e41ef810e0f220ebc24b03ae001462541d7855e092c1758c4b0f1a00243964171820e05c20e2d0f31f25065e00f8f928237205c08d84de823b3d344778fa082271d6406640ff890a1582078c523023902ee0c49110816b007c7cc4085803e34da03ccf85003f02d40f780850206007c05d8e011f4a3d5477c8cbf198201e40678fb31cb6110408988eb0e523ca47ff818d223e3eb205dc10303de007c05a80851eaa3be412282931f4a00c4022810d01e2018c794872b0e521cdc7ff9083103e4784033408583de01e40e28103010a007c0488fa50aae03fc170817b05ae17c47dd84b301763eca07fc08500f212cc08840bb843e19ac55d40b58206007c6a081ef03ae00ec0428123038a223c03c8103003e12cc7d28f8102f60c642f881e3043e3ecc07c8fad030610ec07f408b807a022c05d85a91c2625d40cb8499070a02d20ebc103003e3e94081801f1a82071486a81c5010a01e478191b508c610e40eb8103003e3802088c6c7054e36cc0be91970a32302408841ef838a17d403c41d78206007c7d68f810eee396a0e2c01f036f040c7c74079820601e20d7c8cb11aa12f4463415d8c9619b2098cf7513f237d208ec267151103fe07f8f7d0f9a3ed207fc0ff0462437207fc6391f05024e0bc90c6810b007c0428eb3085a3ac4042c103003e3e94000808521e6000408e81030126007c07f8091036217c47dd854714e5037615390ea810b007c0818085023a037404940858002047404281810d8e040c00f8091012604c47f6815d1c02007c72d81951f0105768f48abf00a2111421984a70be2183c308858106861b8c0d788868263040c00f8e010206000408e80850126007c07f80910362058c259810b026247a455f85f501520b5c0ae8201163105768f391f31161021625980010206024c0ae8085003e3e92042c4f90be202120aec11d020602440d8801f01fe291c0b58512809b0134090411d8206007c08e8fa4819f13fc044812106be033a098c01f0122042c7d6853b1ee504768da8000820710b400040ff830a062474140f1808a03c207cc4a923fa47b2078c245118634b206ec46308723504700903d1cb5024e00f8f8e80f33edc00fc001003e0244259807901ba03c401e8093020600bc15885c71d563abc9098ea5088a2afc8f482050aea15a474990cd0fee200480f874b01fe09d206ec01f01ba040c68a40f18206007c7534093803e024c0818e9c81530a7c2d48abf0ab6020647a92031645007e054801f01ba024c08185c709660244000811d056203c4040810b02d60f9c09880f9031a0b5c86a81c500020474078808102d603e40c6921306f503e604884b30b8e040c04980dd003e02a4000811d0562)))) (q (q (q (ReplayFast.packedGroup 6 0x114090407988b616942d385b92371016e32d82fd0cb6454c27440518c4a18442b281348093042406040458b1614dc00fc5030d32048200ac05f1bea3d2408480468007016c042801f000601e400a804500a201241fb8f211f420a3c22f405b803e016c0018015008a000402485f507ee3d32024c049010a007c02d80030002005402280510122118c13984390886023427c90810f5a025405c8f2b1f0628147da409589f2070a046c05b003e110c21c808500a23c840468fa08093021400f805b0006000400a804500a2171c0448d570a0a0b4c7908fa1195e118c0248439011b28147bc408580b6222c02d8015008a00040c6800300f200c402885c7012217d417081a71e99000e03c8001003e016c028800308c6110c6f98dfd028a17d46f140798006005467b80151a72000400a90f30089016e042801f0002018c7c3401f832e005402280010006007c8798df68093110c3f9805b0862127434b853707da1b8c8e2812d09e9005604681031f1e00540468f86802b02cc04a8079083604ac024808d20a637147c58f751c9e3a9c7c68577205205440b381850e860a642d487db0ebe10e40a58015138d02ce04a8079083604ac024808d04ba020c21c8f8b1eea28141638f1c812b000c6fa808d8eb201e600f8f850092007c2974021861600840598507071901260248079003e02d47ca801f000607146fb4079803e01247a58049003e3e6400f804902063e6c7c980791d52000c6fb817b024607ac1f781e303060ac404685ac80f3012403c810304e101e602480b501fa1d0c80f875f0e6e0ac40c481bb0092147c001801f0122023404a8eef1bee3e4c03c8275017a002c8cc8e5080f3007c001804901fa1d0c39b8189012a3bbc2e38078812b000c00f8fc900e2059c6fb8f1f1f2646a4728408d8b8e0124001801f05260a3c7778079803e02440628df680931d640018df500921d640db841b1eea11bc7c5407180722272024c7591e91011603880fb0092011404a8e5880930124022807900e2000c2fa8e3d1bc6355c7a6404980a201c4024804501ba03c407d8d5713821d0c39b8031011a023c149828f02373bc48aa8f20811b01440388049008a037407880fb1aae023422f8fa081f701c402280dd01e246d40018df881e3000c6d480631ca5037672c8095000637fa04acd571f4501160248031008a014400180950e6a1ce47ff870b144e407488f881f20760aac0c180dd01e2377c6e18297081a0bfc0b881e881e3037402480950e6a3ffc81d911f01e201c206ec0dd0092014404a87351ffe046a06ec0510092025439a8fff103e060c81d911f138201c400180dd1bda468475140dd80e2012402880950e6a3ffc81d805d203a0aac88f8a2700060374078c0f11d59037662b8ddf1b860c240fc85b123dd025606e809500f2000c2fa8dfe81bb03740388095028601442e38091090a47ac0bf821301e20ae436381b11d6206140b38b3708523ee2078c12723b1037603c824f012b000c0788df900a2012401880f102361d1438580fb00f201c42e381391f46037404a8ef081bb049c0bc839705c6037400d8d77023a098c7bc413981e23d3208dc9c1223e3d9a07dc0f10092050c02885c7012206c407d8eab02ce420c7d18f4d051e0a4c79082e11de103ee0a180031b82060410640f180f201c402885c7227a03c431e821281e3012402880031bc637cc0a28dfc80f30124038805100063e1c09c80fb00f2414c6f386311f1501e6024811b1f12447c3a1873701f6024409c8f8700f2000c0d880f11b7a379c0b38293210503c60bf80f081f7024408d8f8701f601e403880031b9a414c0d88e8d02fe083209ccf8d1f0e01c400182a50d8e17cc09c8ffd1be904e67c480490236447c3a387d303163e1c03c8051000602440d88a69011a291c0bf8dbd0a5a383a08dc0791c9d03ee0018df51f0e01e47278071090a01e4048918902fe06c4078c20d1d4d025e0bf83590d8e076203cc04900e201440488f8700f202140558485023600fc13f8d9b05f502160018df480f301c40018df509fe121445d40499a6a0124038913d1a65012669f85f51a7601243a487ff00a234ac69e8577085e17c46a1404980f201240388d3b1e3234548298d3880f3000c67b4071810a02d402880710b8e007c0488f9700f23bbc04b8f4b08be0a3c062c2e11e3d025e00f85f51f0901e600f8f851f2e18c415d40718006007c6fb4051803e040c7cd810300a23e947db80638d8e084a028ce01000701e404b816b00a2007c031818900e2042411385451f323e742fb800280e301c4042406380e2007c0788d368007000c0388097021202dc09c801f1f2e018c06240f18206007c0cb80b51f2e3e6c7ca80f10a9d018e0818097003e3e5c7cd806301e20aac4ba8f1e81e3025c15a8062818b09841338a3880e3014486a8070817715140fd40978006007c754807980a244f4038c07900e2000c08180bb1d66025c0018037016e3aac74e901b005e1d0c39b808f236a152205dc05100e217d404bc0031d6101e603880031d4901c6038920100a101c60388f7900f2040c038816b016e02447a68fa3040e07dc790407980e2394c03881951ef101c6081807100f2025c05d8f7f00e201e404b80bb02d600dc7bd80fd0e861cdc3af808f1456152c3f140bb832a11bc05d91b51cad) (ReplayFast.packedGroup 6 0x329c15380291e3a07cc26b802d08d60d748a982b68053037403b8f49022e00dc0b5803d051e023c39e87390f221e043a7814b04ea090400581ed0185005624380dd002a00d46538f8f00ca3dd47c684cf20c2095200ac035002a0aac7a48ea7052601b401c808f0e7a1e4417582471f15005601a80150b523e3200acf491d4e0a4c01a806d0072023c39c870b03fa00540148285053e3e32014cf491d4e0a4c01a806d0072023c39a8ffb01ba0ddc1c58e4f22e2028a00acf4901ba006c007801d00ae012c14182890052011c69a83a1020e037c00a406d82ce05ac7278f87235237d201ac1fd1d4e3c7401a8f4900da37d40b5809680db3c7401a8f4903fa3a9c0368e4f02ce025e24380fa80db32a46538f87019e3e3201acf1d006a393c7c691b51f0d00d606e80771a6a00d400284751d4e01b46fa810902ca26d43a8873b0522420a036c0051d4e0a447c380dd00ee34d40b390830e761dc40438ca9194e12147c2806d1f1213e41268f8c800b3e347c380971d4e0014889847a812f00147a4814902ce05047274005800a34d401880dd036e053c72781511d4e01940b38f751f1a025c776815514463c720aac0dd02ce0a44047873d0f0206420a8cf8d1bc23e1a0a7cf8d0283366c7c340439f0a010c02b91191205025e06e81491e9206ec00c8f8f00ca3dd40638ca9194e00147c38d9b00a2393c04b8df50be63e4405d8f890282051c2c04149800a05241458293051e3bb42438f8d1e3a053626b80dd0ad616a47478f8f03760b7c69a8ca9194e3e2c0a28f7500ae05345199153028210dc25282ac829b16a40df8f868293001469a90830e7a1e442438f8d0292052c07d8f1d053e0b7c1338a7a82970bac08bc4871f1e045c7c64149800a34d41258f8a822f0aac15781168007000c0c741438006356a09cc0031ad504d60018d64823b000c6b341198006358208ac0031aa104160018d7e81fb000c6c840b18006363a056c00319dd02ae0018d7a804f000c6d140178006362a002c487000a03f400b8f8702fe058c06e8077019a329c6548f1d01561cd40388f8d004e3bb2055c17f1bea05dc7278f8f01ba01dc0668ea700be3fec51580ac804f0a7c2b585a90096021c01e81f301e219dc26b802d0b9e014419580b10209005e07e80dd00ee033475380271bea05ac0028f1d0156393c65480171dda0a4c7c6829f149502ae02f8f8f000a3c7405580ad9f1200ac0c68f8c8157009c6fa80dd00ee03347538f8f01763e1c7c891b31f19009e00280dd00ee03340258087007604640b080ab022a009c0568ea719523c747278167026a038c18f88d9023904d607e80dd00ee03347538ca9000a3c7420a8eed00e21cec3b8810702563e1c7c2913922023e4208ec317122600a208ac03b1f0e039c06e804b010e00b405580fd000a01dc0668ea71e3a393c0f981671dda0a4c52583b50a3902ae06e804b010e00ec0b08119000a100c0558c3d1f0e13fc82d8ca91fc63c7207ec0dd00ee3d22002c0dd00ee3d247c780fd1f220abc1478f8701d20fcc176878b0f123e3439b901f0f3e40444b280051f12023c27c81630d8e146a074c0dd00ee03a2061c30d018503f67c68f871b363e1c06e8077019a3e3430380fd1d4e393c0b380fa81fb037403b80cd1d4e3e341478f8704de393c7c48187180a025c6fa40fb9dda30bc7c740f19d1e060206ec0031b05031e5098f48818b04cc05ec40b03d1012600d800f01bd00ce01980488173000c6b140b580063622059c0031b0902a60018d80812b000c6c64091800635ca015c02b1e9a000c69c80771b0d02160cf80f308c63cf44718a0f05aa0ba427190d080c30a3c1f09156805734e40428fa31f0e00ac046804b05be171c46b84d91d9e458c16a823b157e01840488aa51f4215dc29840918b7e171c16f88d700963b3c16a823b157e0cdc26c85f11f4214c42bb8a8d160e165c2cc8b0d15c2112421a406191ae08ec11a833f0696012c7678087007a071c10a802d054e00f419f834b043608242db8651018e048428383d68057023404385c70b5233ac14f81150ad63e1c43c88d70be2048401580911c26025416e83990cbe018466c4091810e048446b88790b8e02443ac8daf21920bd40a6909d153e2a8c2e290b702ba16ac5528a9d154e162425b8fd281233aac43c80910d1e292c0aa81808123012c16f85c7007614fc806834108922a9455080911fbe151c7e940918aee3de2046c0031b0d02160428d3905ce0244046828b05ce024414782931de2171c01e80a91e66136446b89a91e7e466c9068f2e815315ac1f78f87012b19dc043803d03e625d470981c110f217c4107905f19b2197c25c409180060a2c16f85c71b2e0a3c1498d711b4235a48aa80a908ae25d4170803d04ee35746c98d9f1aaa154c0b48577168502160018d391b0e0214046c87911ae3c240e0828f1e82335c16e40859f0e0a4c147804b010e0a2c16f85c710f2235c76780851de200f403d89a900fe03dc8cd8449011a3cfc79782d50aee487c1de8ad2811b16a40f98e13039a0484016815707ad021646b82ab00963b3c43c8293010e0a2c16f85c70482136411782ef0b5232cc3c581210ebe02141328db50be20dcc01584b91e15021604385a90242235c1178879030600f412f81f31c261334107837702ae02940a78c6a808b)) (q (ReplayFast.packedGroup 6 0x15fa02cc337086a1a143088136804f05240088075015e12cc8f380c906920234239832c802312cc06e823300b203148f38003069200444d484af01120d0c0dc833701a6077c0a78435004d053e06e85f10129009e84d815b0336009a069c0890966079c4d08627035d031600880d280b3117400880dd019208cc11d823709660cdc28b851501a6479c0ef83b7029a246404a85f50b7a1704110805901890536320868481a70d0c19b833f0696270a064c0dd029211142598233046e013c0a6803b00f6034c064845d012a052c2bf8fc10a3217d431e414d8966052406e8445028215fc0a5c42d0129052623180dc82831894308848e826b02e400180b4802b023406e801708c610e4058805b025e02540c68139002a0242097c5f50129011e14f8443098a011a08bc09105260472084c19302dd04163839035013a102c1c74009855e15dc0044051854e014401a8309022103ce366810880c3015c030809d055a0bd42658986810b021435e91b881db1b1c2f880870006118c0be83331bc20c0c5a840d18e721c2c47240bd802e410c232905d023a091c5dc40ad815a1d640594003800602f404640c5926604d205ecf030ba90216129805d09f20942001c19f00ba41c479e918b01da000c0628912800703b408b80d1000602f404240ed800603ca068c003017a021c068801f012d03460688f8680070174076819f017a04bc0018f87110e1b6427c81412316021c5d88f3d057a41c420388f10d2a1894303823881db067c0978f87028204140be86bf0822444c78181e5165a1a541e283bf23062062001c141033e462c24e80030d2a101a001c11702821274259812f020a1bac6d7819f0376147c07683cf04ce113c3e28bb316fe2eb45d5854d0fba1f642a88769180e0c8c192800281db045c0a0849d096604bc082819f0dd636bc0dd851f09c213941e782670f8a2dfc58d8bad175603b42a687dd0fb213c43b4828100062e84191824305ed0506097819f129e3e1a097c19f23162ec48388f3d080e04bc8be83eb029214f2097c19f2316238c203811f176236bc0724105833e462c082812f176241c402e8407029206842fb81408293140423184e311e10506843801d001e006c79e9071033e238c05e8087023e0b54101881d00e60d9c14d821a825f329c002810517621a540cf918b080d045e02e908c820b067c8c58daf129e14f436e810500ba421c00d800f00ae015402981ef022e03947c34117823e1fa2082c117020a421a08bc19f129e17dc7c34105833e14e429e86dd0a02140c372894f231602f479e805300aa007400782d505360a1c183840107963c148a989fc817b06947c3819f0bda03cc2318f3d2316017450784e3017a483a07dc6410d9102ae7ab81050d9a02aa032c0650dfa1bdc5e440df82ce00e414980df011d035e04381c30a29029e36680fa80b734fc02d842d1a81016e0158d3f01ae34ac097805b1a4e063469d8d3501c213ec27e80d71a56171c61c8c37053e17c415b8d3d065e350c8a986cd1a3a099c1238b9480b7035c695812f015a021c61c8c370d8e050468a81171a0a059c6178d1d054e014401a8cf7006e029c04787350e723fec3a78fe71a760b4c7f6805b08ea2f7c69b41418d8e035c6958d35187230dc16c85f102fa350c28c825708b613f427d83311a3904be61c8c37051e0a4c69f8d2706b6347208bc0d71a5613fc08b828f1a7e038469341179a7e13fc68a8c39186e033c0708cf71a4e05ac01b808f0e7a1e4406b8d2b055e0bb41f991f11a8504262bb8c2081af035c69a40fb892e14a45e54061859a4504050801d00a62c7c87381b28013018400489ac812f1b8c0d6809681bf1cf439d87910ee20bb484281d2819b110c783406d80da0332063cca5193632e48cf8ccc81330fac04c40a385660e441f280a2818713ac81a40a5a1221ba404bc3eb0141020602b9191086d01b603b80dc80cb2ea43778ba6808f16a410280812089010e2a18547004d00d6028812f08ee159c0de4033810e054a014c1bb0015005614781d68017121c7c780151dda001406e80871952329c014800b051600cc78e828f1e923e340328f751f0e014401a81bd0ca6159c83b403588fa119c1e6403380160a2c7538029090e00547768047029a3e32005cf87005234d40188ea7006a05ac8418739000a11d43a7803313e6393c00580a50e7a1e04021404781ba031c7c6404384fe05dc78e8279211100d675380291a6a00547768ca9194e37d401a8f870086420c0b38f8d1c9e01440b940439bea3a9c0148f8702fe00142448481090a121c7c780151dda03740218f75089a0be40328f49051e29540368f1c80870a2c06e80871952329c04b40359bea00a469a8487002a3bb400280dd010e3a9c6548ca70e721c2c02180350516011c7ba8f87090a12042448097812e07d40de8f8c812f13dc22a8f06808f37d47538005005234d439c870b006208947c284851f0d010e01f8031195203740b38f871c9e12140218304806b00547768035182a292a01ac2a71f1900a624380151dda001475380291bea00d41a28343066a32a46538f8709123e341538051081100d606e80771e923bb401e804b1f1e32a420a8f1d051e0abc7c3817f060a393c7c68167054e487c16a8b4880533a9c00a8eed000a3e3405b803d01ba012c23a80871952) (ReplayFast.packedGroup 6 0x2aa032c06507f900ce27c8320802300cc0618010814b02940084081806602040084015802a08f204bc097002103b60768010818f00cc06340df81be00420d4c03306fe0042066c0cd00210416082801080a3005402840a381460042030c0610021035e06b8010803f005400f41a787ea0042089c033022506961188010834700cc31f404d802a01320d0c03304d1054e00a8152833f00cc174419d899600420cdc015087906660198db4832f005419941959a4600420c9c40f002106461568010831f08ac008418b806608fa0c4c0331bb9061e019876c830b15ac0084181802a088a039c01500e505fe1ef801082ef00540ff4173a19600420b8c571002105be0e5801082d700540e1416991c600420b2c0331ead0586907801081ef03dc008415f9e0e00420adcecf0021055e838801082ab46540084151a25a00420a7d02b002105368a08010829700cc5c48010829328740084129825200420a3c6d50021050e8268010827f429400841398ff6004209bc01502c104d600a815e813f027c0084131921e0042097c9290021049601985fa80ab0154008405380a60042090c0331ea504760198f48823300cc7a5411780663a7208ac033193104460198f4e821b00cc7a6410b8066378a084c0150241040e0198f5481fb00cc16a40f9806638f207ac2c50021026e04d801081df00cc20c40dd80663d42069c033055103461648010819300cc7a340c580660992060c03304d5012e0258010817b00cc133402d802a00b2050c0a10021027604e8010817340d400840b583520042059c193002102c60cc8010815f0674008405780ae004201bc011006e0fd2056c341002101be125806e81330044019809881570d5445a40a9802212b483888bc81332dac202837e81270044019834900a60dfa046c01100aa0fe203bc033066e0d0c20c4075802a004422c8099014101a6019802f1d3900d600a82a7006900ce9008033002201a403a8077010b115404a406981263bb4008807700ea3e2400084c91f0e3e1402d806900163e3c7c58f7502f61d8c1168107082e3e42034c0111f12000426480751f0a01dc02d80691f9a3df411685f31f6901a60088f89000201d42648f8500ee016c12480851f7a01a4706408580223e2400080751f0a01dc02d80851c0a08b42f98e0e810b004403b807508a60be47c4800109923e1402d810d0ec60214796852b0be62c9c2ce8f82810b004404280670002132403a8f871f0a0a4404680ef02fa0a945a640939f12024c008807500ee115404a8f850262016a04ac011002a44b478390a50fea0bd427740939f16004401f80010546132403a807708aa262c167800b00220004264807513163e1403b805b08823e247c3817b012603e42f98fbd1f9e087c161409380220004264807513163e1403b805b08823e247c3817b01f217cc10f8c0115823e0a048c12501250236008807700b61104148824901a2420a022c01509f2011203ad201090e004403a808d028e015c3e0902b00ba0fa47c3408d9f1a3e3c0088075000601dc02d85f31eea3e247c581ab1f21022e19c8fe8811300543748699062502160088085032601d2042c011010a05dc4cb40878fea0042042d2011f0d01d6900800a80d7058c6088e1480b3042400840478022014c0d1809c80870e641fd4037a0e223c2019c0030015009e82a8010804b130c00840178022005401985a505a613e4432805d01090056043801181ba02542f885f5085a00540238017016202cc04880fd0aee0514335805b0022151c2a081348023025421680470166004406e85f5012217c405e8c1e8023005421080110b09005600b8015029602c200ac08d002a011c059802702f603740018095016a17c40238027043e18e407e4015812a0374054803700b217c4035805f0b8e005403a8119004a02ac0218333160901d62e3805f002a092c05c805f008e043c0218a41027e4124544406b808e02ca02cc0dd00b611140a4404f888a016a023c08d012a018c013c027011900de2fa80dc804f025406e85f5012a037401b80b90122009c05a8017008e017c86a80ad085a02a4058843b0aee2f2c3dd87ff0e3a455c09c808b023a091c2d0866b0be203f2023c103012a037401b80b900b6005c08a80f5012202c40a280a9009e045c1478139008e0442027c091002e02c40a280a92106005c048824b01ba1cf439c87910e160bac0358201008e02ca01bc027022a025405a80dd085a02c42f880fd017646d40a1402b8eb2016a013c095004e17a406e4027802a03743ac8017004e0454058801501ba02cc0a48439088a02a4015812f012100ae085803702d613e4015808f0e6a1ce439d87b30e9e1dc46be89b1092a001c29c80c103064012015c28f012a063409c40278a3e04d2008c0dd0022013c1198827017200ec4d480a9046e100c1a1807b0eea050c00b84b30692017c0b3820b016a009c2f680b10afe1894478894f0055009e06e84b300220d0c119803b1352013c41380b9002e08dc20181430152059c10580b500b201ec3ba834901fa19ac01385ef0afe189430f88f10dc614f2013c0fd01720d0c19b809108320fcc56a401181ba12cc0648011011a0224013823300ea020a044c337069210d4342814d0bda184c3088fed0afe12ac8f44075888a12cc1a4865d085612bc31284990ba6))) (q (q (ReplayFast.packedGroup 6 0x5c00280070032018c6fd4019802e10b400380090be2065c002854516ea1b3436382131c01005e0028009005610b400380110be2065c27f80b700ce002c00b80251f6a00647d44025800a0024015842d000e004427f85f1032e02dc033800b002e009400c8fbb1cba037c4b38f8301f206740664025885a0014003801109fe002401580b700ba01e47d680df1ef6015c221819b008233c41954019811e0fcc0e78545219e396a00bc0691d663ad47568eaf01be1b340678ea516aa2d1c02b844300fa08440cd400b823a292453280cf1f6a3ea43668fb280131b1c002805d002213f403c84fb0662023c216800b1f1e03ac03680088023001402e8079021100260908f8a800f005c002c009000e00e40028025002206340304011804a053c02b8005000e10b402e8081002204440434009801600160018007085a0024019801900be00140908151143205041144033808e001a004c009085a3ecc7cb8f8b0be2007c3c78fb48013001c00180471f11001e21680330006037402784630872023c01a80071ef63ea479180091f59001e019804b01ba056c05a842d006a062405680fd069617c4094804f2336050c02e856d02fa378402884fb000e123c033864f01da28dc7da4035806602d4216805d01ea038427d8045010a0adc081803b006e157c03d80350482064c6568cc1071232e2022c0e109f602d407a80330006017465a8051006e0212003c0330006037402781a70096056c21680890be2001c7008e0323ae37da01bc103007605ec03d819903d5001e0478df3000e3baa019c033009e0372019c04b006e01142f891b50065011601b842d011e00a47c28ec11d6e011474a4037885a0adc14f81850f0e00dc04780291f0a3b0401780291d6e3afc225856e806f0a7c0c282b701aa09f40c685a90d8e012c216805d0be202d408480a5013a06440d3899109fa13ec04591f5069a061c8a980c500f6109401d8cfd05a2143c01b8f9c808b3afc21d8008806710b40088033008900de8fa808b086a1972019c665006600dc23380d6810f015c0ad8087027e10b417a810901c205ac06d85b70b76052c0c485190a2a087411a80cb008200b2036c42d033a01b48cb4129816a043c21a412386de042a051cea101463e5a090cf8f01ba037c7ba40bd80aa012c856840506ca02f2085c17f01dd03260bf80c8815b00ec081807a810b378480382b6808f118c023810a80df04040678a89000617c403a8a93227a10b405684630a4214945438a6709c202c403784b10b6e021208ec11906e224da079c577019e1b340798bc517fa0dac08c40d181a202bc0504119811a02f208bc1890439028e21f8f7680ff012c05a8107007a01fc04e4015802a028a08ac1090186175c09240f38d9a15dc07986ff1855044e25090e103e204b2088c4f910ca054c1af80d6821f0cdc19a80fc816b012c05c40998312026203fc07f05e6016a027c04f0129011e001842d016a011a02fc05f08a9042e02f84508183017c09e404180be010205ec05f018101f602f80bc80b701f402d407f80fe016a03dc07b00b5020e041805a820f112402d41058256016a081c12300b50406089805a807700ec02d403d807a016a025c04b00b5018603080e081ff017408240eb81d60372037c06f011d031e0a780c681f312fc047401f803e065a074c70304b50396286815c81bf0514047407d809601f203fc04b00fd01ee025807a81bb068400540d581a22da2067c24b011d03261b580ee816b021c02b82f5086e06740404047885a053c0ba80d70102024c50c4025885a053c27f8025008e05d406b8a190101029605285b30d36042200fc01f012d029e37580a6815302cc0b640a780ea475a047c121021a029c0478111002f10b400b408f885a043408e80a7236a018c085806701ba03e43ac805b011e032408188b50f6a1d7c51581170be203b40b240a7811e032408e8119014e045c00185f10222069c216816500ea125c71d8102814f046408686c7011e047405381111fda10b423185f101520112053c08f0192043408e84970a8617c406e81650876029c3e8810306a203e2047c08f085a0482047c11d227a0464047811100ae040c09085f102ca15043668138811f021c047811d21aa016c89e81190ede1d3405a80f90306000c08b810f021a054c08a80d50062059c0e8854702420594303847506be27cc085408f816a03e40c18ffb0006045c08689dd021643cc090400789fe13e4047805b048a0064003810703fa17c404e8075017a033c0458191034604042318451090a13cc13680651f05033e00c905301c9023e003810703fa012c098808d018a0ce4061845b1ef20cf40a9808f0321030e084816f0b5206a2003c019000e016c025803b026e030c7bc875903263ddc7bf8019019e17c47268f8307e6151c06f40c3800e016c7bc81fd1d4a023e094808d03324142003c0191ef2001c01c90531d4900e602f80e4800f3de412280390526001c6528ca31eee3a84472872b1efe1cdc067808f02ce3932003cf791aae091401c82931c9a059c04787350e723fec3858d2d000e466407f8f7a810b11b4084401980323e1a036c05702be136c21b4019805201b400c8f7480db0214259806c810b03a404240198032002a036c005090a3e1200cc11d00da016c7c58f8d003205147c740ab8496) (ReplayFast.packedGroup 6 0x5e00f84b8802b10b405e81a880230014004808f051e004401783f3002a07f47d18f210236384c6ce83a50732294a008c011002b0014047800905263bc2008c009002205cc059815500360154050818b070e10b407e4011801200540c585bd000a002414586eb002200540c580170172056c00c8003008610b42d58099031200fc10e86270756130200cc3b7085a16f408b40178dd60024008801503161ad400180430516006400e8017076e16f4856401d80960074007801b1ade024408c401980960eac205811911cd005e002862700120a2c3758017015e0e441dd8db90981005e02580530142078415980c106ce0eea00ac0050dd60024008828b00ba05c40f980150036003c00b86c301c2384c4ba866d074a0e7c1cc809b01ce239c03981e0802f001426b80d1008a1b240a4864922d500563758009051600940928005013a02c4375801109ae05c40688003008601740708e130a160e941cc861b08e225b431385ab0981004601486eb00120a2c00a81330022062c0128124802300140088101011e000c145842d08c644f421c85bd0b72042402684690cce0b94149808f1dea3bac0558ef8802b1bac00480150006010c13684b8802b00140088003008601740bf83b10756102c00a81dd0016107c071804908fe005c1a58617008a25740614017800a000c02e80ff031635e4026400b800a017408080030c4e02fc0054015800a000c0b481e30292049c3328cb50c4e23b2008c0b300660162004c6eb0012004400a8041075e005437580290062004400b8127003205e420f8381000a047423080cf1f41004601a80290062005c00c808f001201743758015075a05fc03b801101920e541d78123025a0124015802702261f5c90b837d08c100ae375801f000a2d4423080cf0c15005601a80310056005c00486eb006e00541dc84b909ce13b407140378dd6007c01c403580121bac19383a7076a1bac00f84248057118c0144015802a010a00cc1070069005e00b86eb00ea001401b802b0012006401880290dd610941d6810b01922d441b68461008e033c70a4047820e020a01bc6eb0032048c01580390dd601d400bc0050056002400c86eb002e04bc33d84b514b6042c1b784928057001400480190dd60ebc1dc8037025e19ec5298a5b0dee1bfc5328a61005603a201bc005026a1bac00483af0086170407d84b88033001400c800300121bac02c8627006e010c1dc804714ca1bdc52d404780ba00c40f581e7015e130432f811f00aa02e4155808f008e040201bc01900061bac03a80388033001401881010006002402e86eb006e102c1d783950032189c01d8b510cbe002e0b0800a8077000c330803a8083000c03a4037875a0022018c00900620eb4002803700060104027848d006200247c98f9f1bf215040288627072a0062028c3a700a20db48904051800a000c7cf805d0dd605840cb90cf1f49013e0028cb0808300c40048037075a0102023c91d21050106375817f074e017402081dd06da03dc04e816900360d3c1d7839502b229fa020c0050006038c054904112ba00042dd8108807705840cb4031807600dc00186eb00ea109401b803b0082183c30986eb000600a403a8031008e10d41ba8083012a028c5728ae70de22b3a023c0050006051c21a80b902e60cdc285811480831bac33f403b8012170400040378002002401b803b0dd600ac01c403b800a00ec37583b9076a01040da857301c6012419b904101ca030c07d40418dd600ec02084b9002b00141da83a30772055c02e866100561a4404b86c9013e1b7c00a864b0c920d3c06980e306e20d5a022c0050c1a185c36440418076010400286eb097200e432081b51b7215cc1dc83a30672038c0248191170e122a020c6eb00e900ee01d86eb0082005c03a404180761bac03a8005025e19ec020404383aa04ec0504041800a294c08683f31d5500ee01c83b9000a1bac0868eab07e612e45298ad1036a072451e403980722b6456b86ef15a100e601c8b170dfa2c1201cc6f10dee2c0a01bc0090dd6042c1d7836f003e00dc00280d91ff23aaa01bc0050dd600241d6812f075e042c1b7801f1b3a2d4201ac1050076016a019c09d0036010a018c08d00ba197c8218373023201fc062400980121bac00fc075003e1b7c0c085dd0a660282015c42d003d00a60028f86804b063c00e814c803302cc1ea8172802b00540a64017800a000c0d24015803a0652008c33b068e03ba004caa115561bcc37b86ef154e2a642848aa8800f00541e14005800200142168009002200c400385f1018d0046080802b005231e2003c009000e198432f8663085a32e40c98cc1198a03cc65a40098022005c0028009005617c427f84fb09fa017403c801900c6023c0b18007085a01741989217004a0a4c038873d0e6a1e447fd82f107e63ebc7018a2b1cb900966e58e291df23bcc05d8efa8033005c0be80090be200140158017002214442168007032e13ec27e805d00f201a47598eb51d5a3abc19886cd019e01f45ca83ad00c9005e2168007001217c40cb80050056005c00c8025001601a47598eb51b763ab4366848516aa170428e4025802e0014004802b002213fc00380251bfa37ec2a4811d00dd009603180048033004427f80050376006403185488033005c00485f1000a00640318e028033)) (q (ReplayFast.packedGroup 4 0x1e005800300120a2c02e817101a2003432f800702920dcc10e400d8dd6007c0088425000a00241458003001a42b437581f3003e002c00890470752055400b400d8dd6007c00580031eba0062005c00300120a2c00886eb0016007c212810b0192008a005c6eb0246007c005400380221bac00f80030071002e0088038800f197c1b4814880070014003817100ba1bac0bf800d001603241b580030292185c30d81550a16038465e400b82fe1bac004828b03e6007c0b8802500ba22641b18177021635bc1d48003029205540058cb50326330433280a719590036375801f007a085c00280090516001c0b8800f007e00341b6836f0432004c01280110dd6006423080cf00d604942db80f116a10066002809d002205cc0ed80178c4e2d42006c005013a05fc008805d0dd6042c0b981dd0292076c01d8627017e26445a8400780120a2c00886eb031610b42b3801f002e00340078219017202740d4810f003201dc0ed8173000d006637583d10971005e37580090316007c008842d011a22940d4804b02320dac212400d800a0024145818b085a024c37580190352006c473808f064e005c1b1819f001a042c0508397075202cc3138554802f1bac00b401980120a2c0c5842d012615942b38055069607c4016821b00420c6c1eb85b70211) (ReplayFast.packedGroup 1 0x40018029000a17c47d340038012023c14980051de2002414586eb0006002c003818b085a007c05e80150172056c0468099043a00fc19380190971))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30489 : (runProg 6 (evenMask 217) (s30489,get4 s30489 0) p30489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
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
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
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
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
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
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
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
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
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
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h6 h8 h34 h38 h70 h72 h94 h98 h103 h112 h116 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u38 (R u37 (R u6 Z1909 6) 37) 38)
  have u46 := (R u38 (R u37 (R u6 Z1914 6) 37) 38)
  have u54 := (R u38 (R u37 (R u6 Z1915 6) 37) 38)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30489 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z896,(R Z4650 u112 112),Z896,Z896⟩,⟨(R u94 Z1635 94),Z5763,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u120 (R Z2911 u116 116) 120),(R (R Z7255 u34 34) u98 98),(R u120 (R Z2911 u116 116) 120),(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨Z191,Z4062,Z191,Z191⟩,⟨Z1089,(R (R Z4788 u8 8) u72 72),Z1089,Z1089⟩,⟨Z2150,(R (R Z6362 u34 34) u98 98),Z2150,Z2150⟩,⟨(R Z3100 u116 116),(R Z7388 u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u91 Z557 91),Z4260,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z4886 u8 8) u72 72) u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2313 101),(R Z6761 u54 54),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3289 u56 56),(R Z7546 u46 46),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R Z719 u70 70),Z4466,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1470 u30 30),Z5208,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2642 u116 116),(R (R Z7128 u34 34) u98 98),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3524,(R (R Z7739 u34 34) u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z933,Z4700,Z933,Z933⟩,⟨Z1765,(R Z5846 u112 112),Z1765,Z1765⟩,⟨(R u121 Z2940 121),(R Z7301 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4098,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u94 Z1132 94),(R (R (R Z4806 u8 8) u72 72) u112 112),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2205,(R Z6472 u46 46),Z2205,Z2205⟩,⟨(R u121 Z3150 121),(R Z7428 u46 46),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z600,Z4310,Z600,Z600⟩,⟨Z1357,Z5018,Z1357,Z1357⟩,⟨Z2388,Z6801,Z2388,Z2388⟩,⟨Z3333,(R (R (R Z7591 u34 34) u46 46) u98 98),Z3333,Z3333⟩⟩,⟨⟨Z760,Z4522,Z760,Z760⟩,⟨(R u94 Z1534 94),Z5342,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R Z2672 u56 56),(R (R Z7160 u46 46) u54 54),(R Z2672 u56 56),(R Z2672 u56 56)⟩,⟨Z3589,(R (R (R (R Z7755 u34 34) u46 46) u98 98) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),(R (R Z3990 u8 8) u72 72),(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z989,(R (R (R Z4744 u8 8) u72 72) u112 112),Z989,Z989⟩,⟨Z1838,Z6022,Z1838,Z1838⟩,⟨(R u121 Z2973 121),(R Z7335 u40 40),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z481,Z4142,Z481,Z481⟩,⟨Z1182,(R (R Z4833 u8 8) u72 72),Z1182,Z1182⟩,⟨Z2231,(R (R Z6564 u34 34) u98 98),Z2231,Z2231⟩,⟨Z3201,(R Z7466 u40 40),Z3201,Z3201⟩⟩,⟨⟨Z617,Z4364,Z617,Z617⟩,⟨(R u91 Z1385 91),Z5082,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2441,(R (R Z6846 u34 34) u98 98),Z2441,Z2441⟩,⟨Z3382,(R (R Z7620 u46 46) u54 54),Z3382,Z3382⟩⟩,⟨⟨Z783,(R Z4562 u112 112),Z783,Z783⟩,⟨(R u94 Z1550 94),Z5405,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u120 Z2794 120),(R Z7196 u46 46),(R u120 Z2794 120),(R u120 Z2794 120)⟩,⟨Z3710,(R (R Z7797 u40 40) u46 46),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z4022 u8 8) u72 72) u112 112),Z161,Z161⟩,⟨Z1032,(R (R Z4765 u8 8) u72 72),Z1032,Z1032⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z6256 u34 34) u98 98),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7365,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z507,Z4202,Z507,Z507⟩,⟨Z1202,(R (R Z4863 u8 8) u72 72),Z1202,Z1202⟩,⟨Z2257,(R Z6698 u116 116),Z2257,Z2257⟩,⟨Z3258,(R Z7504 u40 40),Z3258,Z3258⟩⟩,⟨⟨Z670,Z4420,Z670,Z670⟩,⟨(R u27 Z1404 27),Z5137,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2562 u34 34) u54 54),Z7070,(R (R Z2562 u34 34) u54 54),(R (R Z2562 u34 34) u54 54)⟩,⟨Z3445,(R (R Z7663 u40 40) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R Z824 u72 72),Z4602,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1586 91),(R Z5493 u112 112),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2847,(R Z7223 u116 116),Z2847,Z2847⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3858,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z911,(R Z4662 u112 112),Z911,Z911⟩,⟨(R u94 Z1643 94),Z5776,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u57 Z2924 57),(R Z7267 u40 40),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4072,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1094,(R (R (R Z4792 u8 8) u72 72) u112 112),Z1094,Z1094⟩,⟨Z2162,(R (R Z6410 u34 34) u98 98),Z2162,Z2162⟩,⟨Z3105,Z7397,Z3105,Z3105⟩⟩,⟨⟨Z576,Z4270,Z576,Z576⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4891 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2322 101),Z6774,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u120 Z3295 120),(R (R Z7554 u46 46) u54 54),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z733,Z4478,Z733,Z733⟩,⟨(R u94 Z1477 94),(R Z5261 u112 112),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2649,(R (R Z7132 u34 34) u98 98),Z2649,Z2649⟩,⟨Z3545,(R (R (R Z7743 u34 34) u40 40) u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z941 27),Z4708,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5866,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u121 Z2944 121),(R (R Z7310 u34 34) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4110,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1144 u70 70),(R (R Z4811 u8 8) u72 72),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2217,(R (R (R Z6540 u34 34) u40 40) u98 98),Z2217,Z2217⟩,⟨(R (R Z3181 u30 30) u46 46),(R (R Z7446 u34 34) u98 98),(R (R Z3181 u30 30) u46 46),(R (R Z3181 u30 30) u46 46)⟩⟩,⟨⟨Z605,Z4322,Z605,Z605⟩,⟨(R u27 Z1371 27),(R Z5029 u112 112),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2403 u39 39) u45 45),(R Z6815 u54 54),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3351,(R (R Z7595 u34 34) u98 98),Z3351,Z3351⟩⟩,⟨⟨Z765,Z4530,Z765,Z765⟩,⟨(R u94 Z1538 94),Z5372,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u101 Z2736 101),(R (R Z7178 u34 34) u98 98),(R u101 Z2736 101),(R u101 Z2736 101)⟩,⟨Z3614,(R (R (R Z7759 u34 34) u98 98) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3998 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1005,(R (R Z4752 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1862,(R Z6158 u54 54),Z1862,Z1862⟩,⟨(R u121 Z2977 121),(R Z7339 u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z489,Z4160,Z489,Z489⟩,⟨Z1188,(R (R (R Z4842 u8 8) u72 72) u112 112),Z1188,Z1188⟩,⟨Z2235,Z6598,Z2235,Z2235⟩,⟨Z3205,Z7472,Z3205,Z3205⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4380,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1390 91),Z5088,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2457 u40 40) u46 46),(R Z6863 u46 46),(R (R Z2457 u40 40) u46 46),(R (R Z2457 u40 40) u46 46)⟩,⟨Z3388,(R (R (R Z7644 u34 34) u40 40) u98 98),Z3388,Z3388⟩⟩,⟨⟨Z790,Z4572,Z790,Z790⟩,⟨(R u27 Z1554 27),Z5417,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2824,Z7203,Z2824,Z2824⟩,⟨Z3721,(R (R Z7807 u40 40) u46 46),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4030 u8 8) u72 72),Z165,Z165⟩,⟨(R Z1039 u116 116),(R (R Z4769 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u121 Z2096 121),Z6268,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z3066,Z7369,Z3066,Z3066⟩⟩,⟨⟨Z511,Z4218,Z511,Z511⟩,⟨(R Z1223 u56 56),(R (R Z4868 u8 8) u72 72),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2264,Z6710,Z2264,Z2264⟩,⟨Z3263,(R Z7509 u54 54),Z3263,Z3263⟩⟩,⟨⟨(R u6 Z676 6),Z4432,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u91 Z1424 91),Z5149,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z7089 u46 46),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3460,(R (R Z7674 u46 46) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R (R Z828 u72 72) u112 112),Z4620,(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨(R u91 Z1596 91),Z5506,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u120 Z2888 120),Z7231,(R u120 Z2888 120),(R u120 Z2888 120)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z921,(R Z4672 u112 112),Z921,Z921⟩,⟨(R u94 Z1648 94),(R Z5799 u112 112),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u121 Z2932 121),(R Z7272 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z300,Z4080,Z300,Z300⟩,⟨(R u6 Z1101 6),(R (R Z4797 u8 8) u72 72),(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨(R Z2168 u98 98),(R Z6438 u54 54),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z3132 121),(R Z7405 u46 46),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z588,Z4280,Z588,Z588⟩,⟨(R Z1330 u30 30),(R (R Z4897 u8 8) u72 72),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2365,Z6778,Z2365,Z2365⟩,⟨Z3303,Z7571,Z3303,Z3303⟩⟩,⟨⟨Z751,Z4490,Z751,Z751⟩,⟨Z1499,Z5322,Z1499,Z1499⟩,⟨Z2656,(R (R Z7136 u34 34) u98 98),Z2656,Z2656⟩,⟨Z3550,(R (R (R Z7747 u34 34) u40 40) u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3974 u8 8) u72 72),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z970 91),Z4728,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1812 u103 103),Z5966,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u57 Z2948 57),Z7318,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4118,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1158,(R (R Z4817 u8 8) u72 72),Z1158,Z1158⟩,⟨Z2222,(R (R (R Z6548 u34 34) u46 46) u98 98),Z2222,Z2222⟩,⟨(R u94 Z3188 94),(R (R (R Z7450 u34 34) u54 54) u98 98),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z609,(R Z4342 u112 112),Z609,Z609⟩,⟨(R u27 Z1377 27),Z5057,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2421,(R Z6826 u54 54),Z2421,Z2421⟩,⟨Z3357,(R Z7605 u40 40),Z3357,Z3357⟩⟩,⟨⟨Z772,Z4542,Z772,Z772⟩,⟨(R u94 Z1542 94),Z5377,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u101 Z2745 101),(R Z7184 u116 116),(R u101 Z2745 101),(R u101 Z2745 101)⟩,⟨Z3620,(R (R (R (R Z7763 u34 34) u54 54) u98 98) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4006 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1013,(R (R Z4756 u8 8) u72 72),Z1013,Z1013⟩,⟨(R (R Z1868 u98 98) u116 116),Z6176,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u121 Z2981 121),(R (R Z7355 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z497,Z4168,Z497,Z497⟩,⟨Z1194,(R (R (R Z4852 u8 8) u72 72) u112 112),Z1194,Z1194⟩,⟨Z2240,Z6636,Z2240,Z2240⟩,⟨Z3232,(R Z7478 u46 46),Z3232,Z3232⟩⟩,⟨⟨Z645,(R Z4394 u112 112),Z645,Z645⟩,⟨Z1394,Z5099,Z1394,Z1394⟩,⟨Z2488,(R (R Z7043 u34 34) u98 98),Z2488,Z2488⟩,⟨Z3417,(R (R (R Z7648 u34 34) u98 98) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R Z799 u8 8),Z4586,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1564 27),Z5461,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2831 u39 39) u56 56),Z7210,(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩,⟨Z3753,(R Z7818 u46 46),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4042 u8 8) u72 72),Z176,Z176⟩,⟨Z1044,(R (R Z4776 u8 8) u72 72),Z1044,Z1044⟩,⟨(R u121 Z2109 121),(R Z6282 u54 54),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z3074,Z7378,Z3074,Z3074⟩⟩,⟨⟨(R u27 Z531 27),Z4234,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4875 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2271 u112 112),(R Z6744 u116 116),(R Z2271 u112 112),(R Z2271 u112 112)⟩,⟨Z3268,(R (R (R Z7525 u34 34) u46 46) u98 98),Z3268,Z3268⟩⟩,⟨⟨Z701,(R Z4442 u112 112),Z701,Z701⟩,⟨(R u91 Z1428 91),Z5171,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2592 u98 98),(R Z7101 u46 46),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3472,(R (R Z7682 u54 54) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z859 65),Z4628,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1616,(R Z5569 u112 112),Z1616,Z1616⟩,⟨(R u120 Z2899 120),(R Z7235 u54 54),(R u120 Z2899 120),(R u120 Z2899 120)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z929,Z4686,Z929,Z929⟩,⟨Z1657,Z5829,Z1657,Z1657⟩,⟨(R u121 Z2936 121),(R Z7283 u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z4090,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1125,(R (R Z4802 u8 8) u72 72),Z1125,Z1125⟩,⟨Z2193,(R (R Z6456 u34 34) u98 98),Z2193,Z2193⟩,⟨(R u121 Z3142 121),(R Z7417 u46 46),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z593,Z4302,Z593,Z593⟩,⟨Z1347,Z4923,Z1347,Z1347⟩,⟨(R (R Z2379 u102 102) u112 112),(R Z6789 u116 116),(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3319,(R Z7575 u54 54),Z3319,Z3319⟩⟩,⟨⟨Z755,Z4512,Z755,Z755⟩,⟨(R u94 Z1530 94),Z5335,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2663,(R Z7152 u46 46),Z2663,Z2663⟩,⟨Z3569,(R (R (R Z7751 u34 34) u54 54) u98 98),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3982 u8 8) u72 72),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z979 91),(R (R Z4735 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1818,(R (R Z5992 u34 34) u98 98),Z1818,Z1818⟩,⟨(R u57 Z2952 57),Z7325,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z471,Z4128,Z471,Z471⟩,⟨Z1175,(R (R Z4821 u8 8) u72 72),Z1175,Z1175⟩,⟨Z2227,(R (R (R Z6556 u34 34) u98 98) u116 116),Z2227,Z2227⟩,⟨Z3196,Z7454,Z3196,Z3196⟩⟩,⟨⟨Z613,Z4352,Z613,Z613⟩,⟨(R u91 Z1381 91),Z5073,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2430 u103 103) u112 112),(R (R (R Z6842 u34 34) u46 46) u98 98),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨Z3375,(R Z7612 u46 46),Z3375,Z3375⟩⟩,⟨⟨Z776,Z4550,Z776,Z776⟩,⟨(R u94 Z1546 94),(R Z5398 u112 112),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u120 Z2781 120),Z7189,(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3647,(R (R (R Z7767 u34 34) u54 54) u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4014 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1021,(R (R Z4760 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u101 Z1899 101),(R Z6222 u54 54),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7359 u34 34) u54 54) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z501,Z4186,Z501,Z501⟩,⟨Z1198,(R (R Z4858 u8 8) u72 72),Z1198,Z1198⟩,⟨Z2249,(R Z6672 u46 46),Z2249,Z2249⟩,⟨Z3240,(R Z7495 u46 46),Z3240,Z3240⟩⟩,⟨⟨Z665,Z4410,Z665,Z665⟩,⟨(R u27 Z1398 27),Z5112,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 Z2525 121),Z7056,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3437,Z7655,Z3437,Z3437⟩⟩,⟨⟨Z804,(R Z4594 u112 112),Z804,Z804⟩,⟨(R u27 Z1572 27),Z5468,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u120 Z2837 120),(R Z7219 u40 40),(R u120 Z2837 120),(R u120 Z2837 120)⟩,⟨Z3758,(R (R Z7833 u46 46) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z187,Z4054,Z187,Z187⟩,⟨(R (R Z1067 u5 5) u53 53),(R (R Z4783 u8 8) u72 72),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R Z2140 u46 46),(R Z6320 u40 40),(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨Z3090,Z7382,Z3090,Z3090⟩⟩,⟨⟨(R u91 Z548 91),Z4252,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u120 Z1240 120),(R (R Z4881 u8 8) u72 72),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u101 Z2304 101),(R Z6756 u40 40),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3276,(R (R Z7529 u34 34) u98 98),Z3276,Z3276⟩⟩,⟨⟨(R u94 Z709 94),Z4450,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1461,Z5180,Z1461,Z1461⟩,⟨Z2616,(R Z7112 u46 46),Z2616,Z2616⟩,⟨Z3512,(R (R (R Z7735 u34 34) u46 46) u98 98),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z875 65),Z4642,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R Z1629 u30 30),(R Z5737 u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u120 (R Z2906 u116 116) 120),(R (R (R Z7251 u34 34) u46 46) u98 98),(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z898,(R Z4652 u112 112),Z898,Z898⟩,⟨(R u94 Z1636 94),Z5765,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R u57 Z2915 57),(R (R Z7256 u34 34) u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z192 u72 72),Z4066,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1091,(R (R Z4789 u8 8) u72 72),Z1091,Z1091⟩,⟨Z2155,(R (R Z6364 u34 34) u98 98),Z2155,Z2155⟩,⟨Z3101,Z7390,Z3101,Z3101⟩⟩,⟨⟨(R u91 Z558 91),Z4262,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z4887 u8 8) u72 72) u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2316 101),Z6765,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3291,(R Z7549 u54 54),Z3291,Z3291⟩⟩,⟨⟨Z724,Z4468,Z724,Z724⟩,⟨(R Z1472 u30 30),Z5214,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2644 u116 116),(R (R (R Z7129 u34 34) u40 40) u98 98),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3525,(R (R Z7740 u34 34) u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z934,Z4702,Z934,Z934⟩,⟨Z1773,(R Z5851 u112 112),Z1773,Z1773⟩,⟨(R u121 Z2941 121),(R Z7303 u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z352 u103 103),Z4100,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1134,(R (R Z4807 u8 8) u72 72),Z1134,Z1134⟩,⟨Z2207,(R (R Z6534 u34 34) u98 98),Z2207,Z2207⟩,⟨Z3155,Z7429,Z3155,Z3155⟩⟩,⟨⟨Z602,Z4312,Z602,Z602⟩,⟨(R u27 Z1363 27),Z5021,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2389,(R Z6802 u116 116),Z2389,Z2389⟩,⟨Z3337,(R (R Z7592 u34 34) u98 98),Z3337,Z3337⟩⟩,⟨⟨Z761,Z4524,Z761,Z761⟩,⟨(R u94 Z1535 94),(R Z5366 u112 112),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u101 Z2729 101),Z7166,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3591,(R (R (R (R Z7756 u34 34) u46 46) u54 54) u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3992 u8 8) u72 72),Z88,Z88⟩,⟨Z999,(R (R Z4748 u8 8) u72 72),Z999,Z999⟩,⟨Z1849,Z6026,Z1849,Z1849⟩,⟨(R u121 Z2974 121),Z7336,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z484,Z4146,Z484,Z484⟩,⟨Z1184,(R (R Z4839 u8 8) u72 72),Z1184,Z1184⟩,⟨Z2232,(R (R Z6566 u34 34) u98 98),Z2232,Z2232⟩,⟨(R u94 Z3202 94),(R Z7467 u40 40),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z618,Z4366,Z618,Z618⟩,⟨(R u91 Z1387 91),Z5083,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2442,(R (R Z6847 u34 34) u98 98),Z2442,Z2442⟩,⟨Z3384,(R Z7622 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z784,Z4566,Z784,Z784⟩,⟨(R u94 Z1551 94),Z5409,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2797,Z7197,Z2797,Z2797⟩,⟨Z3713,(R (R Z7800 u40 40) u54 54),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z4024 u8 8) u72 72) u112 112),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1036,(R (R Z4766 u8 8) u72 72),Z1036,Z1036⟩,⟨(R (R (R (R Z2059 u72 72) u102 102) u103 103) u112 112),Z6260,(R (R (R (R Z2059 u72 72) u102 102) u103 103) u112 112),(R (R (R (R Z2059 u72 72) u102 102) u103 103) u112 112)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7366 u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z508,Z4206,Z508,Z508⟩,⟨Z1203,(R (R Z4865 u8 8) u72 72),Z1203,Z1203⟩,⟨Z2258,(R Z6702 u54 54),Z2258,Z2258⟩,⟨Z3259,Z7505,Z3259,Z3259⟩⟩,⟨⟨Z671,Z4422,Z671,Z671⟩,⟨(R u91 Z1421 91),(R Z5141 u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2563 u54 54),(R (R Z7072 u34 34) u98 98),(R Z2563 u54 54),(R Z2563 u54 54)⟩,⟨Z3446,Z7668,Z3446,Z3446⟩⟩,⟨⟨(R (R Z825 u72 72) u112 112),Z4614,(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨(R u91 Z1590 91),Z5494,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2850,(R (R Z7228 u34 34) u98 98),Z2850,Z2850⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z913,(R Z4664 u112 112),Z913,Z913⟩,⟨(R u94 Z1644 94),Z5780,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u57 Z2929 57),(R (R Z7268 u40 40) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z4074,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1095,(R (R Z4793 u8 8) u72 72),Z1095,Z1095⟩,⟨(R Z2164 u98 98),(R (R Z6412 u34 34) u98 98),(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u57 Z3106 57),(R (R Z7401 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z578,Z4272,Z578,Z578⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4893 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2325,(R Z6775 u116 116),Z2325,Z2325⟩,⟨Z3297,(R Z7556 u46 46),Z3297,Z3297⟩⟩,⟨⟨Z739,Z4482,Z739,Z739⟩,⟨(R u94 Z1481 94),(R Z5297 u112 112),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2650,(R (R (R Z7133 u34 34) u98 98) u116 116),Z2650,Z2650⟩,⟨Z3546,(R (R (R (R Z7744 u34 34) u40 40) u98 98) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z945 27),Z4722,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1799,Z5867,Z1799,Z1799⟩,⟨(R u121 Z2945 121),Z7313,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4112,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1148,(R (R Z4812 u8 8) u72 72),Z1148,Z1148⟩,⟨Z2219,(R (R Z6542 u34 34) u98 98),Z2219,Z2219⟩,⟨(R (R (R Z3182 u30 30) u46 46) u54 54),(R (R (R Z7447 u34 34) u46 46) u98 98),(R (R (R Z3182 u30 30) u46 46) u54 54),(R (R (R Z3182 u30 30) u46 46) u54 54)⟩⟩,⟨⟨Z606,Z4326,Z606,Z606⟩,⟨(R u27 Z1372 27),Z5031,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z6819 u34 34) u98 98),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3352,(R (R Z7596 u34 34) u98 98),Z3352,Z3352⟩⟩,⟨⟨Z768,Z4532,Z768,Z768⟩,⟨(R u94 Z1539 94),Z5373,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u101 Z2738 101),(R Z7180 u40 40),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3615,(R (R (R Z7760 u34 34) u54 54) u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4000 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1008,(R (R Z4753 u8 8) u72 72),Z1008,Z1008⟩,⟨(R (R Z1865 u98 98) u116 116),Z6162,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u121 Z2978 121),Z7342,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z492,(R Z4162 u112 112),Z492,Z492⟩,⟨Z1189,(R (R Z4846 u8 8) u72 72),Z1189,Z1189⟩,⟨Z2236,(R (R Z6608 u40 40) u46 46),Z2236,Z2236⟩,⟨Z3211,Z7473,Z3211,Z3211⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4382,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1391 91),Z5090,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2458 u46 46),(R (R Z6870 u46 46) u116 116),(R Z2458 u46 46),(R Z2458 u46 46)⟩,⟨Z3390,(R (R Z7645 u34 34) u98 98),Z3390,Z3390⟩⟩,⟨⟨Z793,Z4580,Z793,Z793⟩,⟨(R u27 Z1558 27),Z5423,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R Z7205 u34 34) u98 98),(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R (R Z2827 u39 39) u53 53) u56 56)⟩,⟨Z3729,(R (R Z7808 u40 40) u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4032 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1040 u116 116),(R (R Z4772 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u121 Z2100 121),(R Z6272 u46 46),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3069,(R Z7370 u40 40),Z3069,Z3069⟩⟩,⟨⟨Z512,Z4222,Z512,Z512⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R (R Z4869 u8 8) u72 72) u112 112),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2265,Z6731,Z2265,Z2265⟩,⟨Z3264,(R (R Z7522 u34 34) u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u6 Z682 6),Z4434,(R u6 Z682 6),(R u6 Z682 6)⟩,⟨(R u91 Z1425 91),Z5152,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2589 u116 116),(R (R Z7097 u34 34) u98 98),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3462,(R (R Z7675 u46 46) u54 54),Z3462,Z3462⟩⟩,⟨⟨(R (R Z829 u72 72) u112 112),(R Z4622 u112 112),(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨(R u91 Z1597 91),Z5507,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u120 Z2889 120),(R Z7232 u46 46),(R u120 Z2889 120),(R u120 Z2889 120)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,Z4674,Z922,Z922⟩,⟨Z1649,(R Z5818 u112 112),Z1649,Z1649⟩,⟨(R u121 Z2933 121),Z7273,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z4082,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u6 Z1107 6),(R (R Z4798 u8 8) u72 72),(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R Z2169 u98 98),Z6442,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u121 Z3136 121),(R (R Z7413 u34 34) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z589,(R Z4286 u112 112),Z589,Z589⟩,⟨Z1331,(R (R Z4901 u8 8) u72 72),Z1331,Z1331⟩,⟨Z2374,Z6779,Z2374,Z2374⟩,⟨(R u120 Z3305 120),(R Z7572 u46 46),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z752,Z4494,Z752,Z752⟩,⟨(R u94 Z1527 94),Z5324,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2657,(R Z7139 u46 46),Z2657,Z2657⟩,⟨Z3563,(R (R (R Z7748 u34 34) u46 46) u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3976 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z971 91),Z4730,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1813 u103 103),Z5968,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u57 Z2949 57),Z7319,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4120,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1160,(R (R Z4818 u8 8) u72 72),Z1160,Z1160⟩,⟨Z2223,(R (R Z6550 u34 34) u98 98),Z2223,Z2223⟩,⟨Z3192,(R (R Z7451 u34 34) u98 98),Z3192,Z3192⟩⟩,⟨⟨Z610,Z4346,Z610,Z610⟩,⟨(R u91 Z1378 91),Z5065,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2424,(R (R Z6839 u34 34) u98 98),Z2424,Z2424⟩,⟨Z3359,(R (R Z7606 u40 40) u46 46),Z3359,Z3359⟩⟩,⟨⟨Z773,Z4544,Z773,Z773⟩,⟨(R u94 Z1543 94),Z5379,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u101 Z2746 101),(R Z7185 u54 54),(R u101 Z2746 101),(R u101 Z2746 101)⟩,⟨Z3642,(R (R (R Z7764 u34 34) u98 98) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4008 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1014,(R (R Z4757 u8 8) u72 72),Z1014,Z1014⟩,⟨(R Z1869 u116 116),Z6182,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2982 121),(R (R (R Z7356 u34 34) u46 46) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z498,Z4170,Z498,Z498⟩,⟨Z1195,(R (R Z4854 u8 8) u72 72),Z1195,Z1195⟩,⟨Z2241,(R Z6656 u46 46),Z2241,Z2241⟩,⟨Z3233,Z7489,Z3233,Z3233⟩⟩,⟨⟨Z647,(R Z4396 u112 112),Z647,Z647⟩,⟨(R u27 Z1395 27),Z5100,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u57 Z2490 57),Z7046,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3432,(R (R (R Z7649 u34 34) u54 54) u98 98),Z3432,Z3432⟩⟩,⟨⟨(R Z801 u8 8),Z4588,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1565 27),Z5462,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u120 Z2833 120),(R Z7211 u116 116),(R u120 Z2833 120),(R u120 Z2833 120)⟩,⟨Z3754,(R (R Z7819 u46 46) u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z181,(R (R Z4044 u8 8) u72 72),Z181,Z181⟩,⟨Z1053,(R (R (R Z4777 u8 8) u72 72) u112 112),Z1053,Z1053⟩,⟨Z2112,(R Z6284 u54 54),Z2112,Z2112⟩,⟨Z3075,(R Z7379 u116 116),Z3075,Z3075⟩⟩,⟨⟨(R u91 Z541 91),Z4242,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u120 Z1231 120),(R (R (R Z4876 u8 8) u72 72) u112 112),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R Z2272 u112 112),Z6748,(R Z2272 u112 112),(R Z2272 u112 112)⟩,⟨Z3270,(R (R Z7526 u34 34) u98 98),Z3270,Z3270⟩⟩,⟨⟨(R u94 Z703 94),(R Z4444 u112 112),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1429 91),(R Z5175 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R Z7108 u34 34) u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3475,(R Z7683 u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z862 65),Z4630,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1626,Z5572,Z1626,Z1626⟩,⟨(R u120 Z2900 120),(R (R Z7248 u34 34) u98 98),(R u120 Z2900 120),(R u120 Z2900 120)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z930,Z4688,Z930,Z930⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5830,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2937 121),Z7294,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z343,Z4092,Z343,Z343⟩,⟨(R u94 Z1126 94),(R (R Z4803 u8 8) u72 72),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2197,(R Z6464 u40 40),Z2197,Z2197⟩,⟨(R u121 Z3143 121),(R Z7420 u54 54),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z595,Z4304,Z595,Z595⟩,⟨(R u94 Z1350 94),Z4942,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R Z2380 u102 102),Z6794,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3320,(R (R Z7588 u34 34) u98 98),Z3320,Z3320⟩⟩,⟨⟨Z757,Z4514,Z757,Z757⟩,⟨(R u94 Z1531 94),Z5337,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2667,(R Z7155 u54 54),Z2667,Z2667⟩,⟨Z3570,(R (R Z7752 u34 34) u98 98),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3984 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z980 91),(R (R Z4737 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1826,(R Z6014 u116 116),Z1826,Z1826⟩,⟨(R u57 Z2953 57),(R Z7326 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z475,Z4130,Z475,Z475⟩,⟨Z1176,(R (R Z4823 u8 8) u72 72),Z1176,Z1176⟩,⟨Z2228,(R (R (R Z6558 u34 34) u54 54) u98 98),Z2228,Z2228⟩,⟨(R u94 Z3197 94),(R Z7461 u40 40),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z614,Z4358,Z614,Z614⟩,⟨(R u91 Z1382 91),Z5074,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2432 u103 103) u112 112),(R (R Z6843 u34 34) u98 98),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3376,(R Z7615 u54 54),Z3376,Z3376⟩⟩,⟨⟨Z777,Z4552,Z777,Z777⟩,⟨(R u94 Z1547 94),(R Z5401 u112 112),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u120 Z2783 120),(R (R Z7192 u34 34) u98 98),(R u120 Z2783 120),(R u120 Z2783 120)⟩,⟨Z3649,(R (R Z7768 u34 34) u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4016 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1026,(R (R (R Z4761 u8 8) u72 72) u112 112),Z1026,Z1026⟩,⟨(R u101 Z1901 101),Z6236,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7360 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z504,Z4188,Z504,Z504⟩,⟨Z1199,(R (R Z4860 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2251,(R Z6676 u116 116),Z2251,Z2251⟩,⟨Z3245,(R Z7498 u54 54),Z3245,Z3245⟩⟩,⟨⟨Z666,Z4412,Z666,Z666⟩,⟨(R u27 Z1400 27),Z5114,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u121 Z2529 121),(R (R Z7058 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3439,(R Z7656 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z806,(R Z4596 u112 112),Z806,Z806⟩,⟨(R u91 Z1580 91),Z5470,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u120 Z2839 120),Z7220,(R u120 Z2839 120),(R u120 Z2839 120)⟩,⟨Z3759,(R Z7835 u46 46),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4056,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1068 u5 5) u53 53),(R (R Z4784 u8 8) u72 72),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R (R Z2143 u34 34) u46 46),Z6332,(R (R Z2143 u34 34) u46 46),(R (R Z2143 u34 34) u46 46)⟩,⟨Z3094,(R Z7383 u46 46),Z3094,Z3094⟩⟩,⟨⟨(R u91 Z550 91),Z4254,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u120 Z1242 120),(R (R Z4882 u8 8) u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u101 Z2307 101),(R Z6758 u46 46),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3277,(R (R Z7530 u34 34) u98 98),Z3277,Z3277⟩⟩,⟨⟨Z710,Z4460,Z710,Z710⟩,⟨Z1467,Z5184,Z1467,Z1467⟩,⟨Z2632,Z7113,Z2632,Z2632⟩,⟨Z3517,(R (R Z7736 u34 34) u98 98),Z3517,Z3517⟩⟩,⟨⟨Z878,Z4644,Z878,Z878⟩,⟨(R Z1630 u30 30),Z5744,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u120 (R Z2907 u116 116) 120),(R (R Z7252 u34 34) u98 98),(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z901,(R Z4654 u112 112),Z901,Z901⟩,⟨Z1640,(R Z5771 u112 112),Z1640,Z1640⟩,⟨(R u57 Z2916 57),(R Z7257 u40 40),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z193 u72 72),Z4068,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1092,(R (R Z4790 u8 8) u72 72),Z1092,Z1092⟩,⟨Z2156,(R Z6380 u46 46),Z2156,Z2156⟩,⟨(R Z3102 u116 116),Z7391,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨Z560,Z4264,Z560,Z560⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z4888 u8 8) u72 72) u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2317 101),(R (R Z6769 u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u120 Z3292 120),Z7551,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z726,Z4470,Z726,Z726⟩,⟨(R u94 Z1475 94),(R Z5215 u112 112),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2645 u116 116),(R (R Z7130 u34 34) u98 98),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3536,(R (R (R Z7741 u34 34) u40 40) u98 98),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,Z4704,Z935,Z935⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z5852 u112 112),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u121 Z2942 121),(R Z7304 u54 54),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z406,Z4102,Z406,Z406⟩,⟨(R u94 Z1136 94),(R (R Z4808 u8 8) u72 72),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2211,(R (R Z6536 u34 34) u98 98),Z2211,Z2211⟩,⟨Z3158,(R (R Z7444 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z603,Z4314,Z603,Z603⟩,⟨(R u27 Z1365 27),(R Z5022 u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2392,(R Z6803 u54 54),Z2392,Z2392⟩,⟨Z3339,(R (R (R Z7593 u34 34) u98 98) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z763,(R Z4526 u112 112),Z763,Z763⟩,⟨(R u94 Z1536 94),Z5370,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u101 Z2732 101),Z7173,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3593,(R (R (R Z7757 u34 34) u46 46) u98 98),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3994 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1001,(R (R Z4750 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1851,Z6118,Z1851,Z1851⟩,⟨(R u121 Z2975 121),(R Z7337 u46 46),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z486,Z4154,Z486,Z486⟩,⟨Z1186,(R (R Z4840 u8 8) u72 72),Z1186,Z1186⟩,⟨Z2233,(R (R Z6568 u34 34) u98 98),Z2233,Z2233⟩,⟨(R u94 Z3203 94),(R Z7468 u46 46),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z621,Z4370,Z621,Z621⟩,⟨(R u91 Z1388 91),Z5085,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2445,(R Z6852 u116 116),Z2445,Z2445⟩,⟨Z3385,(R Z7623 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z787,Z4568,Z787,Z787⟩,⟨(R u94 Z1552 94),Z5411,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R Z2804 u102 102),(R Z7198 u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3716,(R (R Z7803 u40 40) u46 46),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4026 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1037 u116 116),(R (R Z4767 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u57 Z2067 57),(R Z6264 u40 40),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7367 u54 54),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z509,Z4210,Z509,Z509⟩,⟨Z1206,(R (R Z4866 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2259,(R Z6704 u54 54),Z2259,Z2259⟩,⟨Z3260,(R Z7506 u46 46),Z3260,Z3260⟩⟩,⟨⟨Z672,Z4426,Z672,Z672⟩,⟨(R u91 Z1422 91),Z5145,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2574,Z7083,Z2574,Z2574⟩,⟨Z3447,Z7671,Z3447,Z3447⟩⟩,⟨⟨(R Z826 u112 112),Z4616,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u91 Z1591 91),Z5496,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2858 u103 103),Z7229,(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3860,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z918,(R Z4666 u112 112),Z918,Z918⟩,⟨(R u94 Z1646 94),(R Z5789 u112 112),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u121 Z2930 121),(R Z7270 u40 40),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u38 (R u6 Z267 6) 38),Z4076,(R u38 (R u6 Z267 6) 38),(R u38 (R u6 Z267 6) 38)⟩,⟨Z1096,(R (R Z4794 u8 8) u72 72),Z1096,Z1096⟩,⟨(R Z2165 u98 98),(R Z6420 u40 40),(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R u57 Z3112 57),(R Z7403 u40 40),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z580,Z4276,Z580,Z580⟩,⟨Z1307,(R (R Z4895 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2361,(R Z6776 u54 54),Z2361,Z2361⟩,⟨(R u120 Z3299 120),(R (R Z7568 u34 34) u98 98),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z747,Z4484,Z747,Z747⟩,⟨(R u94 Z1482 94),Z5304,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2651,(R (R (R Z7134 u34 34) u54 54) u98 98),Z2651,Z2651⟩,⟨Z3547,(R (R (R (R Z7745 u34 34) u40 40) u54 54) u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z964 91),Z4724,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1800,Z5958,Z1800,Z1800⟩,⟨Z2946,(R Z7314 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z441 65),Z4114,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1151,(R (R Z4814 u8 8) u72 72),Z1151,Z1151⟩,⟨Z2220,(R (R Z6544 u34 34) u98 98),Z2220,Z2220⟩,⟨(R (R (R Z3183 u30 30) u46 46) u54 54),(R (R Z7448 u34 34) u98 98),(R (R (R Z3183 u30 30) u46 46) u54 54),(R (R (R Z3183 u30 30) u46 46) u54 54)⟩⟩,⟨⟨Z607,Z4332,Z607,Z607⟩,⟨(R u27 Z1374 27),Z5033,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z6823 u46 46),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3353,(R Z7597 u40 40),Z3353,Z3353⟩⟩,⟨⟨Z770,Z4534,Z770,Z770⟩,⟨(R u94 Z1540 94),(R Z5375 u112 112),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u101 Z2740 101),Z7181,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3616,(R (R Z7761 u34 34) u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4002 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1010,(R (R Z4754 u8 8) u72 72),Z1010,Z1010⟩,⟨(R Z1866 u98 98),Z6166,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u121 Z2979 121),(R (R Z7353 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z495,(R Z4164 u112 112),Z495,Z495⟩,⟨Z1190,(R (R Z4847 u8 8) u72 72),Z1190,Z1190⟩,⟨Z2237,(R Z6624 u40 40),Z2237,Z2237⟩,⟨Z3219,(R Z7474 u46 46),Z3219,Z3219⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4386,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1392 91),Z5092,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2460 u40 40),(R Z6874 u116 116),(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3412,(R (R (R Z7646 u34 34) u46 46) u98 98),Z3412,Z3412⟩⟩,⟨⟨Z796,Z4582,Z796,Z796⟩,⟨(R u27 Z1559 27),(R Z5424 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),(R Z7207 u40 40),(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩,⟨Z3750,(R (R Z7813 u40 40) u116 116),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4038 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1041 u116 116),(R (R Z4774 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u121 Z2102 121),Z6276,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3072,(R (R Z7373 u40 40) u116 116),Z3072,Z3072⟩⟩,⟨⟨(R u27 Z518 27),(R Z4226 u112 112),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4873 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2269,Z6732,Z2269,Z2269⟩,⟨Z3265,(R (R (R Z7523 u34 34) u40 40) u98 98),Z3265,Z3265⟩⟩,⟨⟨Z698,Z4438,Z698,Z698⟩,⟨(R u91 Z1426 91),Z5154,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2590 u98 98) u116 116),(R Z7099 u40 40),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3463,(R Z7676 u46 46),Z3463,Z3463⟩⟩,⟨⟨Z830,(R Z4624 u112 112),Z830,Z830⟩,⟨(R u91 Z1598 91),Z5508,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u120 Z2893 120),Z7233,(R u120 Z2893 120),(R u120 Z2893 120)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,Z4676,Z924,Z924⟩,⟨Z1651,(R Z5820 u112 112),Z1651,Z1651⟩,⟨(R u121 Z2934 121),(R (R Z7279 u46 46) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4086,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1122,(R (R Z4799 u8 8) u72 72),Z1122,Z1122⟩,⟨Z2170,Z6446,Z2170,Z2170⟩,⟨(R u121 Z3137 121),(R Z7415 u40 40),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z590,(R Z4288 u112 112),Z590,Z590⟩,⟨(R u94 Z1344 94),(R (R Z4902 u8 8) u72 72),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R (R Z2376 u102 102) u112 112),(R (R Z6783 u34 34) u98 98),(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨(R u120 Z3308 120),Z7573,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z753,Z4504,Z753,Z753⟩,⟨(R u94 Z1528 94),Z5326,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2661,(R Z7145 u40 40),Z2661,Z2661⟩,⟨Z3564,(R (R Z7749 u34 34) u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3978 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z973 91),Z4732,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1814 u103 103),Z5974,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u57 Z2950 57),(R (R Z7322 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z455,Z4122,Z455,Z455⟩,⟨Z1164,(R (R (R Z4819 u8 8) u72 72) u112 112),Z1164,Z1164⟩,⟨Z2224,(R (R Z6552 u34 34) u98 98),Z2224,Z2224⟩,⟨(R u94 Z3193 94),(R (R Z7452 u34 34) u98 98),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z611,Z4348,Z611,Z611⟩,⟨(R u91 Z1379 91),(R Z5066 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2427,(R (R (R Z6840 u34 34) u40 40) u98 98),Z2427,Z2427⟩,⟨Z3372,(R (R Z7608 u40 40) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z774,Z4546,Z774,Z774⟩,⟨(R u94 Z1544 94),(R Z5390 u112 112),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2748,Z7186,Z2748,Z2748⟩,⟨Z3644,(R (R (R Z7765 u34 34) u98 98) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4010 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1016,(R (R Z4758 u8 8) u72 72),Z1016,Z1016⟩,⟨(R (R Z1870 u98 98) u116 116),(R Z6204 u40 40),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2998,(R (R Z7357 u34 34) u98 98),Z2998,Z2998⟩⟩,⟨⟨Z499,Z4178,Z499,Z499⟩,⟨Z1196,(R (R Z4856 u8 8) u72 72),Z1196,Z1196⟩,⟨Z2242,(R (R Z6660 u46 46) u116 116),Z2242,Z2242⟩,⟨Z3234,(R Z7493 u40 40),Z3234,Z3234⟩⟩,⟨⟨Z648,Z4398,Z648,Z648⟩,⟨(R u27 Z1396 27),Z5101,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u121 Z2516 121),(R Z7047 u46 46),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3433,(R (R Z7650 u34 34) u98 98),Z3433,Z3433⟩⟩,⟨⟨(R Z802 u8 8),Z4590,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1566 27),Z5463,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u120 Z2834 120),Z7215,(R u120 Z2834 120),(R u120 Z2834 120)⟩,⟨Z3756,(R (R Z7820 u46 46) u54 54),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4046 u8 8) u72 72),Z182,Z182⟩,⟨(R (R Z1065 u5 5) u53 53),(R (R Z4781 u8 8) u72 72),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z2117,Z6288,Z2117,Z2117⟩,⟨Z3076,(R Z7380 u54 54),Z3076,Z3076⟩⟩,⟨⟨(R u91 Z544 91),Z4246,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u120 Z1234 120),(R (R Z4878 u8 8) u72 72),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R Z2274 u112 112),Z6750,(R Z2274 u112 112),(R Z2274 u112 112)⟩,⟨Z3271,(R (R (R Z7527 u34 34) u98 98) u116 116),Z3271,Z3271⟩⟩,⟨⟨Z704,Z4446,Z704,Z704⟩,⟨(R u91 Z1430 91),(R Z5177 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2594,(R Z7110 u40 40),Z2594,Z2594⟩,⟨Z3489,(R (R (R Z7733 u34 34) u40 40) u98 98),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z866 65),Z4638,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1627 u30 30),Z5578,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u120 Z2901 120),(R (R (R Z7249 u34 34) u40 40) u98 98),(R u120 Z2901 120),(R u120 Z2901 120)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z4690,Z931,Z931⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5831,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2938 121),(R (R Z7297 u34 34) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4094 u112 112),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1128,(R (R Z4804 u8 8) u72 72),Z1128,Z1128⟩,⟨Z2201,(R Z6469 u46 46),Z2201,Z2201⟩,⟨(R u121 Z3144 121),(R (R Z7424 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z596,Z4306,Z596,Z596⟩,⟨(R u94 Z1351 94),Z5013,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R (R Z2381 u102 102) u112 112),(R (R Z6796 u34 34) u98 98),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3326,(R (R (R Z7589 u34 34) u40 40) u98 98),Z3326,Z3326⟩⟩,⟨⟨Z758,Z4516,Z758,Z758⟩,⟨(R u94 Z1532 94),Z5338,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R Z2668 u56 56),(R Z7158 u46 46),(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3572,(R (R Z7753 u34 34) u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3986 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z982 91),(R (R Z4740 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1827,(R Z6016 u116 116),Z1827,Z1827⟩,⟨(R u57 Z2955 57),(R (R Z7333 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z478,Z4134,Z478,Z478⟩,⟨Z1177,(R (R Z4825 u8 8) u72 72),Z1177,Z1177⟩,⟨Z2229,(R (R (R Z6560 u34 34) u54 54) u98 98),Z2229,Z2229⟩,⟨Z3198,(R Z7463 u40 40),Z3198,Z3198⟩⟩,⟨⟨Z615,Z4360,Z615,Z615⟩,⟨(R u91 Z1383 91),Z5078,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2433 u103 103) u112 112),(R (R (R Z6844 u34 34) u98 98) u116 116),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3378,Z7617,Z3378,Z3378⟩⟩,⟨⟨Z780,Z4554,Z780,Z780⟩,⟨(R u94 Z1548 94),(R Z5402 u112 112),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u120 Z2790 120),(R Z7194 u40 40),(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3651,(R Z7774 u40 40),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4018 u8 8) u72 72),Z139,Z139⟩,⟨Z1027,(R (R Z4762 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u101 Z1902 101),Z6248,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7361 u34 34) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z505,Z4190,Z505,Z505⟩,⟨Z1200,(R (R (R Z4861 u8 8) u72 72) u112 112),Z1200,Z1200⟩,⟨Z2252,Z6688,Z2252,Z2252⟩,⟨Z3247,(R (R Z7502 u34 34) u98 98),Z3247,Z3247⟩⟩,⟨⟨Z668,Z4414,Z668,Z668⟩,⟨(R u27 Z1401 27),(R Z5131 u112 112),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2537,(R Z7062 u46 46),Z2537,Z2537⟩,⟨Z3441,(R Z7660 u40 40),Z3441,Z3441⟩⟩,⟨⟨Z809,Z4598,Z809,Z809⟩,⟨(R u91 Z1584 91),(R Z5481 u112 112),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u120 Z2841 120),(R Z7221 u46 46),(R u120 Z2841 120),(R u120 Z2841 120)⟩,⟨Z3760,(R Z7836 u46 46),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4058,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1070,(R (R Z4785 u8 8) u72 72),Z1070,Z1070⟩,⟨Z2144,(R Z6338 u54 54),Z2144,Z2144⟩,⟨Z3097,(R (R Z7384 u46 46) u116 116),Z3097,Z3097⟩⟩,⟨⟨(R u91 Z554 91),Z4256,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u120 Z1245 120),(R (R (R Z4883 u8 8) u72 72) u112 112),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u101 Z2310 101),Z6759,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3280,(R Z7533 u46 46),Z3280,Z3280⟩⟩,⟨⟨(R u94 Z713 94),Z4462,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1468 u30 30),Z5191,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2639,(R Z7114 u116 116),Z2639,Z2639⟩,⟨Z3519,(R (R (R Z7737 u34 34) u98 98) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z883,Z4646,Z883,Z883⟩,⟨Z1631,Z5746,Z1631,Z1631⟩,⟨(R u120 (R Z2908 u116 116) 120),(R (R (R Z7253 u34 34) u98 98) u116 116),(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z904,(R Z4656 u112 112),Z904,Z904⟩,⟨Z1642,Z5774,Z1642,Z1642⟩,⟨(R u57 Z2917 57),(R Z7265 u40 40),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4070,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1093,(R (R Z4791 u8 8) u72 72),Z1093,Z1093⟩,⟨Z2159,(R Z6390 u54 54),Z2159,Z2159⟩,⟨(R Z3103 u116 116),(R Z7394 u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z565,Z4266,Z565,Z565⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4889 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2320 101),(R Z6773 u46 46),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3294,(R (R Z7553 u46 46) u116 116),Z3294,Z3294⟩⟩,⟨⟨Z728,Z4474,Z728,Z728⟩,⟨(R u94 Z1476 94),Z5221,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2646,(R (R (R Z7131 u34 34) u46 46) u98 98),Z2646,Z2646⟩,⟨Z3539,(R (R (R (R Z7742 u34 34) u40 40) u46 46) u98 98),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,Z4706,Z936,Z936⟩,⟨(R (R Z1787 u33 33) u39 39),Z5854,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u121 Z2943 121),Z7308,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4104,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1139 94),(R (R Z4810 u8 8) u72 72),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2214,(R (R (R Z6538 u34 34) u40 40) u98 98),Z2214,Z2214⟩,⟨(R (R Z3180 u30 30) u54 54),(R (R (R Z7445 u34 34) u40 40) u98 98),(R (R Z3180 u30 30) u54 54),(R (R Z3180 u30 30) u54 54)⟩⟩,⟨⟨Z604,Z4318,Z604,Z604⟩,⟨(R u27 Z1369 27),Z5026,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2401,(R (R Z6808 u34 34) u98 98),Z2401,Z2401⟩,⟨Z3341,(R (R (R Z7594 u34 34) u54 54) u98 98),Z3341,Z3341⟩⟩,⟨⟨Z764,(R Z4528 u112 112),Z764,Z764⟩,⟨(R u94 Z1537 94),Z5371,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u101 Z2734 101),Z7176,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3613,(R (R (R Z7758 u34 34) u46 46) u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3996 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1002,(R (R Z4751 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1853,(R (R Z6130 u34 34) u98 98),Z1853,Z1853⟩,⟨(R u121 Z2976 121),Z7338,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z488,Z4158,Z488,Z488⟩,⟨Z1187,(R (R Z4841 u8 8) u72 72),Z1187,Z1187⟩,⟨Z2234,(R Z6588 u116 116),Z2234,Z2234⟩,⟨(R u94 Z3204 94),(R Z7470 u116 116),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z624,Z4378,Z624,Z624⟩,⟨(R u91 Z1389 91),Z5087,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2454,(R (R Z6859 u40 40) u116 116),Z2454,Z2454⟩,⟨Z3386,(R (R Z7643 u34 34) u98 98),Z3386,Z3386⟩⟩,⟨⟨Z789,Z4570,Z789,Z789⟩,⟨Z1553,Z5415,Z1553,Z1553⟩,⟨Z2806,(R Z7199 u54 54),Z2806,Z2806⟩,⟨Z3719,(R (R (R Z7804 u40 40) u46 46) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4028 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1038 u116 116),(R (R Z4768 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u121 Z2093 121),Z6266,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3052,Z7368,Z3052,Z3052⟩⟩,⟨⟨Z510,Z4214,Z510,Z510⟩,⟨Z1212,(R (R Z4867 u8 8) u72 72),Z1212,Z1212⟩,⟨Z2263,(R Z6706 u54 54),Z2263,Z2263⟩,⟨Z3262,Z7507,Z3262,Z3262⟩⟩,⟨⟨(R u6 Z673 6),Z4430,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u91 Z1423 91),Z5147,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2585,(R (R Z7085 u34 34) u98 98),Z2585,Z2585⟩,⟨Z3449,(R Z7673 u46 46),Z3449,Z3449⟩⟩,⟨⟨(R (R Z827 u72 72) u112 112),Z4618,(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨(R u91 Z1592 91),Z5500,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u120 Z2887 120),(R Z7230 u40 40),(R u120 Z2887 120),(R u120 Z2887 120)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z920,(R Z4670 u112 112),Z920,Z920⟩,⟨(R u94 Z1647 94),Z5793,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u121 Z2931 121),(R Z7271 u40 40),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R u6 (R Z268 u5 5) 6) u8 8),Z4078,(R (R u6 (R Z268 u5 5) 6) u8 8),(R (R u6 (R Z268 u5 5) 6) u8 8)⟩,⟨(R u6 Z1098 6),(R (R Z4796 u8 8) u72 72),(R u6 Z1098 6),(R u6 Z1098 6)⟩,⟨(R Z2167 u98 98),(R Z6434 u116 116),(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u57 Z3118 57),Z7404,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z583,Z4278,Z583,Z583⟩,⟨(R Z1329 u30 30),(R (R Z4896 u8 8) u72 72),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2362,Z6777,Z2362,Z2362⟩,⟨(R u120 Z3301 120),(R Z7570 u40 40),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z749,(R Z4486 u112 112),Z749,Z749⟩,⟨(R u94 Z1483 94),Z5313,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2655,(R (R Z7135 u34 34) u98 98),Z2655,Z2655⟩,⟨Z3548,(R (R (R Z7746 u34 34) u40 40) u98 98),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z35,Z3891,Z35,Z35⟩,⟨(R u91 Z967 91),Z4726,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1811,Z5963,Z1811,Z1811⟩,⟨(R u57 Z2947 57),Z7315,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4116,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1152,(R (R Z4816 u8 8) u72 72),Z1152,Z1152⟩,⟨Z2221,(R (R (R Z6546 u34 34) u46 46) u98 98),Z2221,Z2221⟩,⟨(R (R (R Z3184 u30 30) u46 46) u54 54),(R (R (R Z7449 u34 34) u98 98) u116 116),(R (R (R Z3184 u30 30) u46 46) u54 54),(R (R (R Z3184 u30 30) u46 46) u54 54)⟩⟩,⟨⟨Z608,Z4334,Z608,Z608⟩,⟨(R u27 Z1376 27),(R Z5039 u112 112),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R Z2407 u39 39),(R Z6825 u116 116),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3355,(R Z7599 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z771,Z4536,Z771,Z771⟩,⟨(R u94 Z1541 94),Z5376,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u101 Z2742 101),(R Z7182 u46 46),(R u101 Z2742 101),(R u101 Z2742 101)⟩,⟨Z3619,(R (R Z7762 u34 34) u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4004 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1011,(R (R Z4755 u8 8) u72 72),Z1011,Z1011⟩,⟨(R (R Z1867 u98 98) u116 116),Z6172,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u121 Z2980 121),(R (R (R Z7354 u34 34) u40 40) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z496,Z4166,Z496,Z496⟩,⟨Z1193,(R (R Z4849 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2239,(R Z6628 u40 40),Z2239,Z2239⟩,⟨Z3225,(R (R Z7475 u46 46) u116 116),Z3225,Z3225⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4390,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1393 91),Z5093,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2461 u40 40) u46 46),(R (R Z6878 u54 54) u116 116),(R (R Z2461 u40 40) u46 46),(R (R Z2461 u40 40) u46 46)⟩,⟨Z3415,(R (R Z7647 u34 34) u98 98),Z3415,Z3415⟩⟩,⟨⟨(R Z798 u8 8),Z4584,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1560 27),Z5426,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),(R Z7209 u46 46),(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩,⟨Z3752,(R Z7817 u40 40),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4040 u8 8) u72 72),Z175,Z175⟩,⟨Z1042,(R (R Z4775 u8 8) u72 72),Z1042,Z1042⟩,⟨(R u121 Z2106 121),(R Z6280 u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3073,(R Z7377 u46 46),Z3073,Z3073⟩⟩,⟨⟨(R u27 Z522 27),Z4230,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4874 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2270 u112 112),(R (R Z6738 u34 34) u98 98),(R Z2270 u112 112),(R Z2270 u112 112)⟩,⟨Z3267,(R (R Z7524 u34 34) u98 98),Z3267,Z3267⟩⟩,⟨⟨(R u94 Z700 94),Z4440,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1427 91),(R Z5165 u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2591 u98 98) u116 116),Z7100,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3469,(R Z7678 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z836 1),Z4626,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1606,(R Z5535 u112 112),Z1606,Z1606⟩,⟨(R u120 Z2895 120),(R Z7234 u116 116),(R u120 Z2895 120),(R u120 Z2895 120)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z925,Z4684,Z925,Z925⟩,⟨Z1652,(R Z5822 u112 112),Z1652,Z1652⟩,⟨(R u121 Z2935 121),(R Z7282 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4088,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u94 Z1123 94),(R (R Z4801 u8 8) u72 72),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z2175,(R (R Z6454 u34 34) u98 98),Z2175,Z2175⟩,⟨(R u121 Z3138 121),Z7416,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z592,Z4292,Z592,Z592⟩,⟨(R u94 Z1345 94),(R (R Z4903 u8 8) u72 72),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R (R Z2377 u102 102) u112 112),(R Z6785 u40 40),(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨(R Z3313 u112 112),(R Z7574 u116 116),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨Z754,Z4506,Z754,Z754⟩,⟨(R u94 Z1529 94),(R Z5333 u112 112),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2662,(R (R Z7146 u40 40) u46 46),Z2662,Z2662⟩,⟨Z3568,(R (R (R Z7750 u34 34) u98 98) u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3980 u8 8) u72 72),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z977 91),(R (R Z4733 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1817 u103 103),(R (R Z5990 u34 34) u98 98),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2951 57),(R Z7324 u40 40),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z459,Z4126,Z459,Z459⟩,⟨Z1170,(R (R Z4820 u8 8) u72 72),Z1170,Z1170⟩,⟨Z2226,(R (R (R Z6554 u34 34) u98 98) u116 116),Z2226,Z2226⟩,⟨(R u94 Z3194 94),(R Z7453 u40 40),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z612,Z4350,Z612,Z612⟩,⟨(R u91 Z1380 91),Z5072,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2429 u103 103) u112 112),(R (R Z6841 u34 34) u98 98),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3373,(R (R Z7609 u40 40) u54 54),Z3373,Z3373⟩⟩,⟨⟨Z775,Z4548,Z775,Z775⟩,⟨(R u94 Z1545 94),Z5394,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u120 Z2780 120),Z7188,(R u120 Z2780 120),(R u120 Z2780 120)⟩,⟨Z3645,(R (R (R Z7766 u34 34) u54 54) u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4012 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1018,(R (R Z4759 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u101 Z1898 101),Z6216,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7358 u34 34) u98 98) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z500,Z4182,Z500,Z500⟩,⟨Z1197,(R (R Z4857 u8 8) u72 72),Z1197,Z1197⟩,⟨Z2243,(R (R Z6664 u46 46) u54 54),Z2243,Z2243⟩,⟨Z3237,Z7494,Z3237,Z3237⟩⟩,⟨⟨Z660,Z4402,Z660,Z660⟩,⟨(R u27 Z1397 27),(R Z5108 u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2523 121),(R Z7049 u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3434,(R (R Z7651 u34 34) u98 98),Z3434,Z3434⟩⟩,⟨⟨(R Z803 u8 8),Z4592,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1571 27),Z5465,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u120 Z2836 120),(R (R Z7217 u34 34) u98 98),(R u120 Z2836 120),(R u120 Z2836 120)⟩,⟨Z3757,(R Z7822 u46 46),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z183,(R (R Z4048 u8 8) u72 72),Z183,Z183⟩,⟨(R (R Z1066 u5 5) u53 53),(R (R Z4782 u8 8) u72 72),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R (R Z2139 u34 34) u46 46),(R (R Z6312 u34 34) u98 98),(R (R Z2139 u34 34) u46 46),(R (R Z2139 u34 34) u46 46)⟩,⟨Z3077,Z7381,Z3077,Z3077⟩⟩,⟨⟨(R u91 Z546 91),Z4250,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u120 Z1236 120),(R (R Z4880 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R Z2275 u112 112),(R (R Z6754 u34 34) u98 98),(R Z2275 u112 112),(R Z2275 u112 112)⟩,⟨Z3274,(R (R (R Z7528 u34 34) u54 54) u98 98),Z3274,Z3274⟩⟩,⟨⟨(R u94 Z707 94),Z4448,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1447,Z5178,Z1447,Z1447⟩,⟨Z2600,Z7111,Z2600,Z2600⟩,⟨Z3510,(R (R Z7734 u34 34) u98 98),Z3510,Z3510⟩⟩,⟨⟨(R u65 Z868 65),Z4640,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R Z1628 u30 30),Z5727,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u120 Z2905 120),(R (R Z7250 u34 34) u98 98),(R u120 Z2905 120),(R u120 Z2905 120)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z932,Z4692,Z932,Z932⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5844 u112 112),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2939 121),Z7300,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4096 u112 112),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u94 Z1130 94),(R (R Z4805 u8 8) u72 72),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2203,(R Z6471 u46 46),Z2203,Z2203⟩,⟨(R u121 Z3149 121),Z7427,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z598,Z4308,Z598,Z598⟩,⟨(R u94 Z1352 94),(R Z5014 u112 112),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2382,(R Z6800 u46 46),Z2382,Z2382⟩,⟨Z3331,(R (R Z7590 u34 34) u98 98),Z3331,Z3331⟩⟩,⟨⟨Z759,Z4518,Z759,Z759⟩,⟨(R u94 Z1533 94),Z5339,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2670 u56 56),(R (R Z7159 u46 46) u116 116),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3575,(R (R (R Z7754 u34 34) u46 46) u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3988 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z985,(R (R Z4741 u8 8) u72 72),Z985,Z985⟩,⟨Z1828,(R Z6018 u54 54),Z1828,Z1828⟩,⟨(R u57 Z2956 57),Z7334,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z480,Z4138,Z480,Z480⟩,⟨Z1180,(R (R Z4828 u8 8) u72 72),Z1180,Z1180⟩,⟨Z2230,(R (R Z6562 u34 34) u98 98),Z2230,Z2230⟩,⟨(R u94 Z3200 94),(R (R Z7464 u40 40) u116 116),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z616,Z4362,Z616,Z616⟩,⟨(R u91 Z1384 91),(R Z5081 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2434 u103 103),(R (R (R Z6845 u34 34) u54 54) u98 98),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3380,(R (R Z7619 u46 46) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z781,Z4558,Z781,Z781⟩,⟨(R u94 Z1549 94),Z5403,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u120 Z2792 120),Z7195,(R u120 Z2792 120),(R u120 Z2792 120)⟩,⟨Z3708,(R Z7782 u46 46),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4020 u8 8) u72 72),Z141,Z141⟩,⟨Z1029,(R (R Z4763 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u101 Z1903 101),(R (R Z6254 u34 34) u98 98),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7363,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z506,Z4198,Z506,Z506⟩,⟨Z1201,(R (R Z4862 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2253,(R (R Z6690 u54 54) u116 116),Z2253,Z2253⟩,⟨Z3257,Z7503,Z3257,Z3257⟩⟩,⟨⟨Z669,Z4416,Z669,Z669⟩,⟨(R u27 Z1403 27),Z5135,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2541,(R Z7065 u54 54),Z2541,Z2541⟩,⟨Z3443,(R (R Z7661 u40 40) u46 46),Z3443,Z3443⟩⟩,⟨⟨Z815,Z4600,Z815,Z815⟩,⟨(R u91 Z1585 91),Z5487,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2845,Z7222,Z2845,Z2845⟩,⟨Z3762,(R (R Z7839 u46 46) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4060,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1083,(R (R Z4787 u8 8) u72 72),Z1083,Z1083⟩,⟨Z2147,(R Z6340 u54 54),Z2147,Z2147⟩,⟨(R Z3099 u116 116),(R Z7387 u46 46),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u91 Z555 91),Z4258,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1248 u72 72),(R (R (R Z4884 u8 8) u72 72) u112 112),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2311 101),(R Z6760 u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3283,(R (R Z7543 u40 40) u54 54),Z3283,Z3283⟩⟩,⟨⟨(R u94 Z716 94),Z4464,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1469 u30 30),Z5198,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2641 u116 116),Z7116,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3522,(R (R (R Z7738 u34 34) u54 54) u98 98),Z3522,Z3522⟩⟩,⟨⟨Z894,Z4648,Z894,Z894⟩,⟨(R u94 Z1634 94),(R Z5761 u112 112),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u120 (R Z2910 u116 116) 120),(R (R (R Z7254 u34 34) u54 54) u98 98),(R u120 (R Z2910 u116 116) 120),(R u120 (R Z2910 u116 116) 120)⟩,Z3824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30489 ok30489)
