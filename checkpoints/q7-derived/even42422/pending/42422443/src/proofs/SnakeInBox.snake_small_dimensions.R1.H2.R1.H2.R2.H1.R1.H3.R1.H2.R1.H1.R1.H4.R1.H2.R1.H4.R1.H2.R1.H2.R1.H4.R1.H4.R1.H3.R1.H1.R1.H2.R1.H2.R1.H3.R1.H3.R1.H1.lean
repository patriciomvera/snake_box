import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s26252 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1143997877564981272) (lf 57349) (lf 57349)) (node (lf 99517413531813) (lf 7084360455804573614104) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687899719) (lf 8707836055084459556872) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121131093) (lf 1062946280089419812) (lf 8121131093) (lf 8121131093))) (node (node (lf 148437157003279) (lf 92368305455144) (lf 148437157003279) (lf 148437157003279)) (node (lf 59927477723179) (lf 954848888547246108) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311441748167) (lf 999895883695505420) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658419804) (lf 127550328897596) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 48930482233365) (lf 954870335466537012) (lf 48930482233365) (lf 48930482233365)) (node (lf 93091568025198314593337364) (lf 139646433361992) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8634112179769926238370) (lf 7969885230639977381902) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244303)) (node (node (lf 18144022454295) (lf 139651063988296) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723839311931) (lf 7305541231908302716936) (lf 68723839311931) (lf 68723839311931)) (node (lf 136355080077480) (lf 1071953478673088538) (lf 136355080077480) (lf 136355080077480)) (lf 3318163))) (node (node (node (lf 1597587) (lf 107212853280796) (lf 1597587) (lf 1597587)) (node (lf 6912598055) (lf 6346436651858344083484) (lf 6912598055) (lf 6912598055)) (node (lf 57729259986953) (lf 666609716838957068) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547829) (lf 96768432504874) (lf 16443547829) (lf 16443547829))) (node (node (lf 1450121) (lf 1144021519011135528) (lf 1450121) (lf 1450121)) (node (lf 792728653582860428) (lf 1134992876326748188) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972287513) (lf 1152998479011282956) (lf 48933972287513) (lf 48933972287513)) (node (lf 115457138711701987074490430) (lf 1062968266563715140) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 119309428072601) (lf 878307492936286266) (lf 119309428072601) (lf 119309428072601)) (node (lf 1515687) (lf 98415686483980) (lf 1515687) (lf 1515687)) (node (lf 1099008067021611234) (lf 720657308266528788) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3277089)) (node (node (lf 8191210140627843104910) (lf 1026938375871692886) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570745373) (lf 8191020976244990836744) (lf 68723570745373) (lf 68723570745373)) (node (lf 139104127639781) (lf 972862188082102298) (lf 139104127639781) (lf 139104127639781)) (lf 3252619))) (node (node (node (lf 4764803079) (lf 1144021518205829148) (lf 4764803079) (lf 4764803079)) (node (lf 97318121824421) (lf 7822194192156302082076) (lf 97318121824421) (lf 97318121824421)) (node (lf 893021) (lf 9445426597056309575692) (lf 893021) (lf 893021)) (node (lf 113643749955258445145505848) (lf 118759067680828) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 83418980840616371656237060) (lf 1116999921515298860) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131403519221931) (lf 1026913081534218280) (lf 131403519221931) (lf 131403519221931)) (node (lf 14967070875) (lf 1071933684510851084) (lf 14967070875) (lf 14967070875)) (node (lf 70927023808625) (lf 8560262136579375169606) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 8043618172539877081226) (lf 105562444988480) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639541) (lf 891811143516471332) (lf 8120639541) (lf 8120639541)) (node (lf 9076843046387410583718) (lf 972858889278619668) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473717)) (node (node (lf 10805829785) (lf 1135032459752079460) (lf 10805829785) (lf 10805829785)) (node (lf 17114341567) (lf 765686708007419912) (lf 17114341567) (lf 17114341567)) (node (lf 139654017630382) (lf 96767761416224) (lf 139654017630382) (lf 139654017630382)) (lf 3408255))) (node (node (node (lf 10268778631) (lf 1026907585788018718) (lf 10268778631) (lf 10268778631)) (node (lf 32438747504683) (lf 7084360458003596869660) (lf 32438747504683) (lf 32438747504683)) (node (lf 102762974726248130400632900) (lf 738667310877016076) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114833147) (lf 122057602613340) (lf 17114833147) (lf 17114833147))) (node (node (lf 1237015) (lf 1026927929101942830) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 7084387492795500675124) (lf 106114751766697) (lf 106114751766697)) (node (lf 140202699579551) (lf 7969714093854136991758) (lf 140202699579551) (lf 140202699579551)) (node (lf 17249018049) (lf 8781713147352444665944) (lf 17249018049) (lf 17249018049))) (node (node (lf 51129505521677) (lf 1144019867797536832) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622809) (lf 16576643140) (lf 16711622809) (lf 16711622809)) (node (lf 62129454227497) (lf 720660606801412122) (lf 62129454227497) (lf 62129454227497)) (lf 3522881)) (node (node (lf 11208532131) (lf 139651063988336) (lf 11208532131) (lf 11208532131)) (node (lf 141300197695665) (lf 891787497708224520) (lf 141300197695665) (lf 141300197695665)) (node (lf 2023669) (lf 972865486616985632) (lf 2023669) (lf 2023669)) (lf 878307490654584856)))) (node (node (node (node (lf 1106053) (lf 878294296783290396) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 6346391615862070296604) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468229558448218118) (lf 8781650052977196253192) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 8389566517) (lf 972867685371641892) (lf 8389566517) (lf 8389566517))) (node (node (lf 783713206178758790) (lf 963862688562855976) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 59926403915789) (lf 1116978477548503068) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798002144061571222) (lf 891789696731414540) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224719085) (lf 1153043558988234812) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84628054252200188107210772) (lf 1026927929504596020) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 828761849185206420) (lf 1117019159479058534) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 57731139018789) (lf 8560262105793049591822) (lf 57731139018789) (lf 57731139018789)) (lf 3195157)) (node (node (lf 34636831121423) (lf 1026937276360065108) (lf 34636831121423) (lf 34636831121423)) (node (lf 33539064438813) (lf 8559919828922833928200) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906726059) (lf 1153006175592611866) (lf 15906726059) (lf 15906726059)) (lf 3391845))) (node (node (node (lf 1409359877) (lf 963877533110681628) (lf 1409359877) (lf 1409359877)) (node (lf 15503515811) (lf 7822176177757792567324) (lf 15503515811) (lf 15503515811)) (node (lf 57730333745161) (lf 9445399575458545303564) (lf 57730333745161) (lf 57730333745161)) (node (lf 974951) (lf 1153014971685634090) (lf 974951) (lf 974951))) (node (node (lf 10134659219) (lf 878300894926897196) (lf 10134659219) (lf 10134659219)) (node (lf 1062944631225090188) (lf 9372080982320913285148) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136903762043093) (lf 8560181039900245147660) (lf 136903762043093) (lf 136903762043093)) (node (lf 141304358887647) (lf 129749620588612) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 7969822190145161576584) (lf 963872584167505978) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1466535) (lf 972854493312647180) (lf 1466535) (lf 1466535)) (node (lf 1099008067021611172) (lf 8781370836397368541204) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3408169)) (node (node (lf 18144022470681) (lf 1117010364661170262) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592315) (lf 693629113969360904) (lf 4362592315) (lf 4362592315)) (node (lf 138554371817644) (lf 1062934181703286810) (lf 138554371817644) (lf 138554371817644)) (lf 3449251))) (node (node (node (lf 13355786375) (lf 783713205909569566) (lf 13355786375) (lf 13355786375)) (node (lf 97318121808009) (lf 9297933718055750565916) (lf 97318121808009) (lf 97318121808009)) (node (lf 5839167571) (lf 720652910756888588) (lf 5839167571) (lf 5839167571)) (node (lf 141303956185305) (lf 118759067680836) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 99516339658901) (lf 1144021519279570988) (lf 99516339658901) (lf 99516339658901)) (node (lf 131403384971407) (lf 1116985074618597416) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725718556701) (lf 8781713105571002810380) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889590849) (lf 1044943972181180486) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 33537319477275) (lf 963875882702389312) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825541145) (lf 16577331268) (lf 3825541145) (lf 3825541145)) (node (lf 62129454243941) (lf 1062930883168206868) (lf 62129454243941) (lf 62129454243941)) (lf 3424567)) (node (node (lf 10805813401) (lf 126453166243942) (lf 10805813401) (lf 10805813401)) (node (lf 12819226783) (lf 8707628889501600137224) (lf 12819226783) (lf 12819226783)) (node (lf 13577380161132323242088) (lf 87967104729120) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539327))) (node (node (node (lf 756688309476966532) (lf 1116979578335592478) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 102816082665643) (lf 837755297430192156) (lf 102816082665643) (lf 102816082665643)) (node (lf 134704738771093) (lf 765688906493804556) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114816747) (lf 140749300564060) (lf 17114816747) (lf 17114816747))) (node (node (lf 10268893331) (lf 1116988374428614702) (lf 10268893331) (lf 10268893331)) (node (lf 864788446912544936) (lf 1144019866925006912) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14967054497) (lf 7969759129850410778638) (lf 14967054497) (lf 14967054497)) (node (lf 3449251) (lf 8781713156148537688168) (lf 3449251) (lf 3449251))) (node (node (lf 51131384569877) (lf 117657073008712) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550665770) (lf 129754385449028) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66528037642313) (lf 8560009910810986151962) (lf 66528037642313) (lf 66528037642313)) (lf 3227975)) (node (node (lf 15235113123) (lf 1144050657881211000) (lf 15235113123) (lf 15235113123)) (node (lf 1153027620231119008) (lf 1062924286098440200) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2007219) (lf 9445705831228323332128) (lf 2007219) (lf 2007219)) (lf 954870333587488792)))) (node (node (node (node (lf 1597573) (lf 878297595318222876) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855906) (lf 711654507863588892) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117661100425350) (lf 7969633027961332547596) (lf 117661100425350) (lf 117661100425350)) (node (lf 16980582645) (lf 1071946878650187812) (lf 16980582645) (lf 16980582645))) (node (node (lf 1319055) (lf 1035935127954047016) (lf 1319055) (lf 1319055)) (node (lf 130304007577771) (lf 9298122869240100470812) (lf 130304007577771) (lf 130304007577771)) (node (lf 1777753) (lf 1152998479011217420) (lf 1777753) (lf 1777753)) (node (lf 140754468946156) (lf 999907975236206660) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 84122774184073) (lf 107214464221236) (lf 84122774184073) (lf 84122774184073)) (node (lf 1098977826827436180) (lf 1144052852273938544) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 107598382910851810972958756) (lf 792718206744870932) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3473689)) (node (node (lf 34636696870927) (lf 116561319690324) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738221977629) (lf 5682263782215928414216) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772442795) (lf 999883785980379162) (lf 15772442795) (lf 15772442795)) (lf 3408231))) (node (node (node (lf 4630814725) (lf 1035935127148740636) (lf 4630814725) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 9150341751067296202780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925315) (lf 693631312455745548) (lf 1925315) (lf 1925315)) (node (lf 2023655) (lf 1071950177185071146) (lf 2023655) (lf 2023655))) (node (node (lf 7748434236364146507923) (lf 107213927022636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61026049810447) (lf 1116979577060130846) (lf 61026049810447) (lf 61026049810447)) (node (lf 136903762043033) (lf 8191327223218675843084) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445881521099734106302) (lf 1062971565098647620) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1270031589472165906) (lf 102263910432826) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 2023615) (lf 135799216046094) (lf 2023615) (lf 2023615)) (node (lf 108203214782563847118569510) (lf 96766955913236) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3522857)) (node (node (lf 1297054836638056472) (lf 1144031962425442390) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 4228341807) (lf 792721504474497032) (lf 4228341807) (lf 4228341807)) (node (lf 69826572574823) (lf 6272631663363885400096) (lf 69826572574823) (lf 69826572574823)) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 864777999202385950) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447385737) (lf 7895990175650529263644) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430134419) (lf 8191075021639542636556) (lf 14430134419) (lf 14430134419)) (node (lf 9445854497302812360888) (lf 129754184122436) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 117110136348821) (lf 864786795295408174) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715618958) (lf 9297969755648862617644) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 192422991355934) (lf 666610814739972110) (lf 192422991355934) (lf 192422991355934)) (node (lf 17249067261) (lf 8781713137456840015942) (lf 17249067261) (lf 17249067261))) (node (node (lf 51129237069845) (lf 1035933476740448320) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416622761) (lf 12013043772) (lf 12416622761) (lf 12416622761)) (node (lf 66528037642343) (lf 972858889547218964) (lf 66528037642343) (lf 66528037642343)) (lf 3391803)) (node (node (lf 1319069) (lf 1135033563021803622) (lf 1319069) (lf 1319069)) (node (lf 70922862567457) (lf 972874285662797832) (lf 70922862567457) (lf 70922862567457)) (node (lf 1657395039200723048) (lf 972865486348386336) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 878288798956634136))) (node (node (node (lf 1400971) (lf 1144001176099864606) (lf 1400971) (lf 1400971)) (node (lf 8633859947400709554314) (lf 9150422815860589019164) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1098997070630109332) (lf 8560054939110678544396) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16846119099) (lf 6174572604) (lf 16846119099) (lf 16846119099))) (node (node (lf 10671546515) (lf 1144009972192886830) (lf 10671546515) (lf 10671546515)) (node (lf 1482931) (lf 1035944469373550664) (lf 1482931) (lf 1482931)) (node (lf 2105561) (lf 96766553456654) (lf 2105561) (lf 2105561)) (lf 3383707)) (node (node (lf 88521223348365) (lf 126456924258376) (lf 88521223348365) (lf 88521223348365)) (node (lf 855786745484361882) (lf 1112516665805701208) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136904835916005) (lf 8707601877799440515098) (lf 136904835916005) (lf 136904835916005)) (lf 3391829)) (node (node (lf 55528357437477) (lf 7084252369413516525592) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630403) (lf 891787499184635912) (lf 1630403) (lf 1630403)) (node (lf 2056403) (lf 8707908125872637149216) (lf 2056403) (lf 2056403)) (lf 1026927927625547800)))) (node (node (node (node (lf 1204363) (lf 878304192388087836) (lf 1204363) (lf 1204363)) (node (lf 8412526040113757855876) (lf 711654510547943452) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 57729259987013) (lf 792714907673067532) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980549861) (lf 9445795905419894161444) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155209) (lf 1116999921246863400) (lf 1155209) (lf 1155209)) (node (lf 97318390243469) (lf 9298185919634883772444) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426882121) (lf 999876089398984716) (lf 66526426882121) (lf 66526426882121)) (node (lf 70927023726687) (lf 1153030364848504900) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 101715094446217) (lf 1135014320561684532) (lf 101715094446217) (lf 101715094446217)) (node (lf 319511) (lf 135798813392904) (lf 319511) (lf 319511)) (node (lf 134706081112293) (lf 8191048004439824875540) (lf 134706081112293) (lf 134706081112293)) (lf 3195163)) (node (node (lf 105014032031887) (lf 1135023667417153620) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311901) (lf 666607515668217864) (lf 68723839311901) (lf 68723839311901)) (node (lf 62129722662957) (lf 891797394789285914) (lf 62129722662957) (lf 62129722662957)) (lf 3441009))) (node (node (node (lf 11074117765) (lf 1116999920441557020) (lf 11074117765) (lf 11074117765)) (node (lf 10920940896786378440740) (lf 6641602571436743295004) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128657491771530) (lf 693631314603229196) (lf 128657491771530) (lf 128657491771530)) (node (lf 113643749955258445950943320) (lf 1062942977796309034) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 46732801155093) (lf 1035935128222482476) (lf 46732801155093) (lf 46732801155093)) (node (lf 11142328850567594819598) (lf 1026913080728682536) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16711884953) (lf 9445705820233207054348) (lf 16711884953) (lf 16711884953)) (node (lf 2105473) (lf 1071986461069115460) (lf 2105473) (lf 2105473))) (node (node (lf 6862900449933387776138) (lf 1135009370007896122) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653869361316282518) (lf 135800423940128) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 131407143526599) (lf 81368424349716) (lf 131407143526599) (lf 131407143526599)) (lf 3440943)) (node (node (lf 10805829789) (lf 125353654616164) (lf 10805829789) (lf 10805829789)) (node (lf 8523341855) (lf 8560009900915381501960) (lf 8523341855) (lf 8523341855)) (node (lf 140203773452463) (lf 8560054950105794822176) (lf 140203773452463) (lf 140203773452463)) (lf 3416479))) (node (node (node (lf 9740205143286557491204) (lf 954849991749959710) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8560081976655523119240) (lf 9150368772665060474908) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 51133264076869) (lf 792723703766220812) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056315) (lf 108863463063622) (lf 2056315) (lf 2056315))) (node (node (lf 7822230220957885309074) (lf 954858787842981934) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879702701) (lf 8486367060699206123566) (lf 11879702701) (lf 11879702701)) (node (lf 17114587351) (lf 693632412504244238) (lf 17114587351) (lf 17114587351)) (node (lf 17249067201) (lf 8560289168072744091736) (lf 17249067201) (lf 17249067201))) (node (node (lf 18143888187405) (lf 1116998270033264704) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526425) (lf 108863664209988) (lf 12953526425) (lf 12953526425)) (node (lf 66527500754985) (lf 1153002877057990676) (lf 66527500754985) (lf 66527500754985)) (lf 3375425)) (node (node (lf 12953329817) (lf 136352529055856) (lf 12953329817) (lf 12953329817)) (node (lf 11806492703664705568800) (lf 74771354583048) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 958547) (lf 1071944679626932256) (lf 958547) (lf 958547)) (lf 878296495538143256))) (node (node (node (lf 774704907278172292) (lf 837761898996252712) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538124898341) (lf 7822284264148849655836) (lf 33538124898341) (lf 33538124898341)) (node (lf 52232775721031) (lf 96766419042316) (lf 52232775721031) (lf 52232775721031)) (node (lf 70926889492573) (lf 140746078847036) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14429642887) (lf 878307492533633076) (lf 14429642887) (lf 14429642887)) (node (lf 1482805) (lf 1117018059967332424) (lf 1482805) (lf 1482805)) (node (lf 6913040483) (lf 972855590743736334) (lf 6913040483) (lf 6913040483)) (lf 3195149)) (node (node (lf 87971467575436) (lf 136352529055816) (lf 87971467575436) (lf 87971467575436)) (node (lf 9224227823600260169882) (lf 5460866824533992112136) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136355080093924) (lf 96767358566426) (lf 136355080093924) (lf 136355080093924)) (lf 3473751)) (node (node (lf 99517145063587) (lf 7895918115857467949080) (lf 99517145063587) (lf 99517145063587)) (node (lf 6778593349) (lf 8781541966586139164680) (lf 6778593349) (lf 6778593349)) (node (lf 9224480056518695862450) (lf 8707628904894762926116) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1116976279800709144))))) (node (node (node (node (node (lf 155653) (lf 711654512359882780) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 810731500642664472) (lf 125905692598437) (lf 125905692598437)) (node (lf 47833655336967) (lf 1044909887320719368) (lf 47833655336967) (lf 47833655336967)) (node (lf 8121131061) (lf 90164517371940) (lf 8121131061) (lf 8121131061))) (node (node (lf 1215997190170861574) (lf 107213658587176) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 59926403964941) (lf 1026906483658915868) (lf 59926403964941) (lf 59926403964941)) (node (lf 122610110881991) (lf 1062946278478807052) (lf 122610110881991) (lf 122610110881991)) (node (lf 114852675792889672658419772) (lf 129749620588604) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 48929945329673) (lf 963869285632622644) (lf 48929945329673) (lf 48929945329673)) (node (lf 93091568007182266614972436) (lf 1035953266137808996) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1876069) (lf 8560181040999756775438) (lf 1876069) (lf 1876069)) (lf 3260687)) (node (node (lf 18144022454287) (lf 963886877818667092) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064504365) (lf 7969624018563054534664) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040960235) (lf 84666959233050) (lf 16040960235) (lf 16040960235)) (lf 3342687))) (node (node (node (lf 1597603) (lf 954848892238331932) (lf 1597603) (lf 1597603)) (node (lf 11745435815) (lf 6420223628153316507676) (lf 11745435815) (lf 11745435815)) (node (lf 57730333745221) (lf 8191020978444014092300) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443416757) (lf 1062946280492073002) (lf 16443416757) (lf 16443416757))) (node (node (lf 1450145) (lf 783720902490964012) (lf 1450145) (lf 1450145)) (node (lf 1062946280693907620) (lf 1144000075715706908) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426865689) (lf 7969885229540465754124) (lf 66526426865689) (lf 66526426865689)) (node (lf 141304358985967) (lf 1071975465952673860) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 6789122479188201341064) (lf 107214866546746) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515671) (lf 135799081828364) (lf 1515671) (lf 1515671)) (node (lf 1062977070778040484) (lf 720657308803399700) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3326241)) (node (node (lf 8191210140627843072142) (lf 1035945575126450262) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 95507501207548606221221916) (lf 8559955857719852957704) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 139104127590573) (lf 8191327230915257237530) (lf 139104127590573) (lf 139104127590573)) (lf 3375481))) (node (node (node (lf 4764852231) (lf 756691608145297438) (lf 4764852231) (lf 4764852231)) (node (lf 128104447402149) (lf 8412490002516081475612) (lf 128104447402149) (lf 128104447402149)) (node (lf 761869) (lf 6051252709085342334988) (lf 761869) (lf 761869)) (node (lf 141303956283625) (lf 11811913788) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 99516071190675) (lf 1135001673426501676) (lf 99516071190675) (lf 99516071190675)) (node (lf 131403519221927) (lf 9150611973642008690728) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698569883) (lf 1152998479011479564) (lf 14698569883) (lf 14698569883)) (node (lf 70927023808577) (lf 8707836089169320017990) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1286173) (lf 107215269199936) (lf 1286173) (lf 1286173)) (node (lf 4362543145) (lf 135801095094314) (lf 4362543145) (lf 4362543145)) (node (lf 9076870068535266164902) (lf 81370035027988) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506485)) (node (node (lf 12953329823) (lf 1135032463510175844) (lf 12953329823) (lf 12953329823)) (node (lf 12819325103) (lf 7305676339897124077576) (lf 12819325103) (lf 12819325103)) (node (lf 70926084202605) (lf 999895885037682720) (lf 70926084202605) (lf 70926084202605)) (lf 3441023))) (node (node (node (lf 92919001325703) (lf 1026927928028200990) (lf 92919001325703) (lf 92919001325703)) (node (lf 1342097980676988962) (lf 810733699665920028) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 102762974726248130400632852) (lf 8707601870102859120652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980599019) (lf 127555160834140) (lf 16980599019) (lf 16980599019))) (node (node (lf 2080579607) (lf 1035923581135798318) (lf 2080579607) (lf 2080579607)) (node (lf 11879686313) (lf 7822284277342989189172) (lf 11879686313) (lf 11879686313)) (node (lf 1144036915530088606) (lf 720654011879129102) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 1157564759124410560) (lf 1044957166320730204) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 51131384602653) (lf 1144021520621748288) (lf 51131384602653) (lf 51131384602653)) (node (lf 1531963) (lf 122057803939908) (lf 1531963) (lf 1531963)) (node (lf 66527500738633) (lf 720660607338283034) (lf 66527500738633) (lf 66527500738633)) (lf 3547567)) (node (node (lf 11476967587) (lf 1135043454868357240) (lf 11476967587) (lf 11476967587)) (node (lf 141300197695649) (lf 74772965261320) (lf 141300197695649) (lf 141300197695649)) (node (lf 2056437) (lf 8191327234213792120864) (lf 2056437) (lf 2056437)) (lf 83572212432920)))) (node (node (node (node (lf 1138821) (lf 774704907143184412) (lf 1138821) (lf 1138821)) (node (lf 125905692565637) (lf 6420178592157042720796) (lf 125905692565637) (lf 125905692565637)) (node (lf 1468229559387742214) (lf 8781713103371979554824) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7852564565) (lf 90166128050212) (lf 7852564565) (lf 7852564565))) (node (node (lf 1171597) (lf 963877533915988008) (lf 1171597) (lf 1171597)) (node (lf 59927477723149) (lf 1134992876326420508) (lf 59927477723149) (lf 59927477723149)) (node (lf 9076770979996205891734) (lf 972854491232043020) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609606975724) (lf 1153051255569743932) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 84628054252196339615170568) (lf 1035926879670681652) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1098979476296319140) (lf 1144040757645934694) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 59930162274341) (lf 8781623034677966864398) (lf 59930162274341) (lf 59930162274341)) (lf 3375385)) (node (node (lf 52229017165839) (lf 1035944471856726100) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570860077) (lf 8781280757807751200776) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040943843) (lf 891797393312874522) (lf 16040943843) (lf 16040943843)) (lf 3457381))) (node (node (node (lf 2483101701) (lf 1026906486276390940) (lf 2483101701) (lf 2483101701)) (node (lf 11745419399) (lf 8412471988117571960860) (lf 11745419399) (lf 11745419399)) (node (lf 12101532535098123534344) (lf 5903651734897633214476) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 974935) (lf 93464662933546) (lf 974935) (lf 974935))) (node (node (lf 10403094675) (lf 837764098019508268) (lf 10403094675) (lf 10403094675)) (node (lf 1062946280693858444) (lf 7084306415907579953182) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311441764505) (lf 8781541968785162420236) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304358887615) (lf 130849266434116) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 7969822190145161560200) (lf 1026922978950807610) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1466519) (lf 98415686680588) (lf 1466519) (lf 1466519)) (node (lf 1892455) (lf 738671707312914452) (lf 1892455) (lf 1892455)) (lf 3424553)) (node (node (lf 35736342749213) (lf 1117010368419266646) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592303) (lf 693629115579973640) (lf 4362592303) (lf 4362592303)) (node (lf 1135037413930598572) (lf 1071941381092245530) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3473785))) (node (node (node (lf 11208351879) (lf 810734803673841694) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289445) (lf 9371720694350722990108) (lf 128104984289445) (lf 128104984289445)) (node (lf 14430150867) (lf 7305631306099873546252) (lf 14430150867) (lf 14430150867)) (node (lf 141303956185273) (lf 11811913796) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 117108525703317) (lf 878300895061114926) (lf 117108525703317) (lf 117108525703317)) (node (lf 7010555477762724118670) (lf 1144006672785473576) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1826911) (lf 9445795892225754628108) (lf 1826911) (lf 1826911)) (node (lf 70926889525313) (lf 8560289158177139441734) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 51129505521691) (lf 963877535526600768) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639529) (lf 135802975027270) (lf 8120639529) (lf 8120639529)) (node (lf 66527500755045) (lf 1071938082557165588) (lf 66527500755045) (lf 66527500755045)) (lf 3473719)) (node (node (lf 106113677893785) (lf 126456924340326) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325167) (lf 8781415865796572561416) (lf 17114325167) (lf 17114325167)) (node (lf 13577380161132323242088) (lf 1044923081459990560) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 702645114081869848))) (node (node (node (lf 1155211) (lf 1116999920575774750) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 7822257242551085383708) (lf 102815948431523) (lf 102815948431523)) (node (lf 134154915848402) (lf 765688907030675468) (lf 134154915848402) (lf 134154915848402)) (node (lf 17114816731) (lf 1062977067220303976) (lf 17114816731) (lf 17114816731))) (node (node (lf 10671562903) (lf 1116999921649516590) (lf 10671562903) (lf 10671562903)) (node (lf 434227) (lf 9298276011418640646208) (lf 434227) (lf 434227)) (node (lf 2105567) (lf 8707628892800135020558) (lf 2105567) (lf 2105567)) (node (lf 3482023) (lf 9445804952201567518828) (lf 3482023) (lf 3482023))) (node (node (lf 51131384569869) (lf 117660831105096) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 130853897093188) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642281) (lf 8707583863400931000346) (lf 66528037642281) (lf 66528037642281)) (lf 3260743)) (node (node (lf 8338730055520019054755) (lf 1144052853146370172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1153027620231053472) (lf 1071931485487398920) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 2056439) (lf 999887084515459104) (lf 2056439) (lf 2056439)) (lf 963853892469833752)))) (node (node (node (node (lf 1138823) (lf 810733704162213916) (lf 1138823) (lf 1138823)) (node (lf 8412490009117514285188) (lf 7822131141761518780444) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 126457193447558) (lf 639588119074684940) (lf 126457193447558) (lf 126457193447558)) (node (lf 16712114405) (lf 8707836070477622345764) (lf 16712114405) (lf 16712114405))) (node (node (lf 1450127) (lf 92368305782824) (lf 1450127) (lf 1450127)) (node (lf 95119232770189) (lf 9371909845535072895004) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106603593) (lf 891789696731480076) (lf 48934106603593) (lf 48934106603593)) (node (lf 139105000128748) (lf 1044943972181000260) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 119307280507029) (lf 1116991672963498036) (lf 119307280507029) (lf 119307280507029)) (node (lf 466983) (lf 9372081032898448162936) (lf 466983) (lf 466983)) (node (lf 107598678076773038304034852) (lf 693635710502256660) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3490073)) (node (node (lf 52228882915343) (lf 1117009265149542484) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311925) (lf 5903624711100845686792) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846250155) (lf 1044919782925172762) (lf 16846250155) (lf 16846250155)) (lf 3457383))) (node (node (node (lf 10000343173) (lf 85771236016156) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 9297915703657241051164) (lf 1384489) (lf 1384489)) (node (lf 1925339) (lf 693631312992616460) (lf 1925339) (lf 1925339)) (node (lf 2023639) (lf 1153014971685699626) (lf 2023639) (lf 2023639))) (node (node (lf 1220629) (lf 954870334929666092) (lf 1220629) (lf 1220629)) (node (lf 11142112669538808283150) (lf 9150539910550412492830) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16711885013) (lf 8560262104693537964044) (lf 16711885013) (lf 16711885013)) (node (lf 9445881521099733975230) (lf 1071978764487606340) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1270046982634954770) (lf 107214866874426) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1368215) (lf 1153019920830693396) (lf 1368215) (lf 1368215)) (node (lf 131407277777123) (lf 972874286468104212) (lf 131407277777123) (lf 131407277777123)) (lf 3162411)) (node (node (lf 1297071879269629980) (lf 1144031966183538774) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 4228341791) (lf 720650711196762120) (lf 4228341791) (lf 4228341791)) (node (lf 62129856897071) (lf 8707601881097975398432) (lf 62129856897071) (lf 62129856897071)) (lf 3219847))) (node (node (node (lf 1122313) (lf 878307491057238046) (lf 1122313) (lf 1122313)) (node (lf 128105521160329) (lf 8412499009715336232988) (lf 128105521160329) (lf 128105521160329)) (node (lf 14698569875) (lf 8560009903114404757516) (lf 14698569875) (lf 14698569875)) (node (lf 9445854497302812229816) (lf 130853695766596) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 117110136283269) (lf 878307492130979886) (lf 117110136283269) (lf 117110136283269)) (node (lf 8781505959233624260750) (lf 7084387488397454164012) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14967070935) (lf 8559955861018387841038) (lf 14967070935) (lf 14967070935)) (node (lf 141304359002305) (lf 999917870841036888) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 33537051025421) (lf 1035935129564659776) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622745) (lf 16576446524) (lf 12416622745) (lf 12416622745)) (node (lf 62129454243913) (lf 8781623037976501747732) (lf 62129454243913) (lf 62129454243913)) (lf 3178813)) (node (node (lf 12953329821) (lf 1144040758518464614) (lf 12953329821) (lf 12953329821)) (node (lf 11806208975238779568160) (lf 96766150803464) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1657395039200706664) (lf 87967104794656) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 756688309610414104))) (node (node (node (lf 1155085) (lf 878296496611885096) (lf 1155085) (lf 1155085)) (node (lf 8633913990596238000266) (lf 9297996768450533867548) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134154714497172) (lf 8707628891700623392780) (lf 134154714497172) (lf 134154714497172)) (node (lf 9372081034554964132026) (lf 122052099473468) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14429642899) (lf 1144021519413788718) (lf 14429642899) (lf 14429642899)) (node (lf 1532083) (lf 116555749425224) (lf 1532083) (lf 1532083)) (node (lf 1777825) (lf 999895883829723150) (lf 1777825) (lf 1777825)) (lf 3178761)) (node (node (lf 720662262378037388) (lf 9329049672) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1126004372998078634) (lf 135805256138844) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 128108608659625) (lf 765696603075199002) (lf 128108608659625) (lf 128108608659625)) (lf 3490133)) (node (node (lf 55528894308389) (lf 702645109585575960) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728707) (lf 8191246156226359771144) (lf 1728707) (lf 1728707)) (node (lf 2056371) (lf 792727003911766052) (lf 2056371) (lf 2056371)) (lf 1035911486507892760)))) (node (node (node (node (lf 1335435) (lf 864776899690758172) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 9150296715071022415900) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 666609714691473420) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980549845) (lf 96768432242730) (lf 16980549845) (lf 16980549845))) (node (node (lf 1319053) (lf 1134999474403246120) (lf 1319053) (lf 1319053)) (node (lf 130304007577765) (lf 9371972895929856196636) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106505241) (lf 1044912086343778316) (lf 48934106505241) (lf 48934106505241)) (node (lf 115457138711704186634747998) (lf 118753430536260) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 119307280490633) (lf 1144013270727770164) (lf 119307280490633) (lf 119307280490633)) (node (lf 93696104730989123072213014) (lf 1112516660436992008) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 130307766132901) (lf 8559982885914686996500) (lf 130307766132901) (lf 130307766132901)) (lf 3277083)) (node (node (lf 7010483411371519295630) (lf 1144030862913814612) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33538661785629) (lf 666607516205088776) (lf 33538661785629) (lf 33538661785629)) (node (lf 68727060930605) (lf 8191246166121964421146) (lf 68727060930605) (lf 68727060930605)) (lf 3457393))) (node (node (node (lf 11074183301) (lf 1134992877333479452) (lf 11074183301) (lf 11074183301)) (node (lf 10920940888539839889416) (lf 6862963500321660567580) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 761925) (lf 8191048000041778364428) (lf 761925) (lf 761925)) (node (lf 113643749955258445950943288) (lf 8781713122063677227050) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 46732801187861) (lf 94567329038380) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524510375) (lf 1035920280117641256) (lf 97318524510375) (lf 97318524510375)) (node (lf 1117012018962530456) (lf 999876089399181324) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 70927023841401) (lf 1153051255569743940) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8043492070650799079562) (lf 1135014320964337722) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543157) (lf 98417028661280) (lf 4362543157) (lf 4362543157)) (node (lf 131407143297191) (lf 81370034962452) (lf 131407143297191) (lf 131407143297191)) (lf 3375413)) (node (node (lf 10805829789) (lf 125357412712548) (lf 10805829789) (lf 10805829789)) (node (lf 12953575611) (lf 7305649318299359805448) (lf 12953575611) (lf 12953575611)) (node (lf 139654017663206) (lf 8707628902695739670560) (lf 139654017663206) (lf 139654017663206)) (lf 3539325))) (node (node (node (lf 9740205152082650513412) (lf 954870333990141982) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8560118009301034123400) (lf 9297942725255005323292) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 51133264076821) (lf 738667308729532428) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523849851) (lf 118759067713624) (lf 8523849851) (lf 8523849851))) (node (node (lf 7822230218758660702340) (lf 954870335063883822) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751783081) (lf 95665028399150) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038111) (lf 7969687072256372719630) (lf 14967038111) (lf 14967038111)) (node (lf 17249050873) (lf 8707863120662688940120) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537319477269) (lf 1116999922857476160) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711688377) (lf 135802974158916) (lf 16711688377) (lf 16711688377)) (node (lf 57731273269289) (lf 8560289130689348747284) (lf 57731273269289) (lf 57731273269289)) (lf 3408193)) (node (node (lf 1581217) (lf 138547794247792) (lf 1581217) (lf 1581217)) (node (lf 106115691323553) (lf 891787497708158984) (lf 106115691323553) (lf 106115691323553)) (node (lf 1007715) (lf 1153009474127560736) (lf 1007715) (lf 1007715)) (lf 783709907374686232))) (node (node (node (lf 1171471) (lf 878304193193394216) (lf 1171471) (lf 1171471)) (node (lf 24741897609229) (lf 7896071240443822080028) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151174) (lf 891809492638416908) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 70926889492541) (lf 1044943972181000252) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 7895918115861830975622) (lf 98965375221812) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661720085) (lf 126451354222664) (lf 33538661720085) (lf 33538661720085)) (node (lf 15504023779) (lf 78071500144654) (lf 15504023779) (lf 15504023779)) (lf 3293453)) (node (node (lf 86321998758028) (lf 138547794247752) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738222026805) (lf 5682227753418909384712) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117020816129425576) (lf 972874286870757402) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3490135)) (node (node (lf 99517413499043) (lf 9150296712871999160344) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042054213) (lf 972852292477452296) (lf 55531042054213) (lf 55531042054213)) (node (lf 2007157) (lf 9445498667844487168036) (lf 2007157) (lf 2007157)) (lf 1116999920173121560))))) (node (node (node (node (node (lf 286725) (lf 878288799225069596) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 7822284261949826400280) (lf 125906229469349) (lf 125906229469349)) (node (lf 56629748359175) (lf 1062924286098636808) (lf 56629748359175) (lf 56629748359175)) (node (lf 8389566565) (lf 1062939679261163556) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671480967) (lf 954855489308098600) (lf 10671480967) (lf 10671480967)) (node (lf 33538124849165) (lf 1035913683047874588) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609976533143) (lf 1153018271026380812) (lf 122609976533143) (lf 122609976533143)) (node (lf 114852675792889672658288700) (lf 130849266434108) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 48930482233353) (lf 963877534721294388) (lf 48930482233353) (lf 48930482233353)) (node (lf 101716973625493) (lf 9150621013826612281444) (lf 101716973625493) (lf 101716973625493)) (node (lf 59930430971973) (lf 972855591012335630) (lf 59930430971973) (lf 59930430971973)) (lf 3326223)) (node (node (lf 52229017165851) (lf 963886881576763476) (lf 52229017165851) (lf 52229017165851)) (node (lf 33539064504349) (lf 630578720796672008) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906726115) (lf 84668569845786) (lf 15906726115) (lf 15906726115)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 954870333855924252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503532199) (lf 6862945485923151052828) (lf 15503532199) (lf 15503532199)) (node (lf 48933166948361) (lf 8559955859918876213260) (lf 48933166948361) (lf 48933166948361)) (node (lf 991351) (lf 93463052255274) (lf 991351) (lf 991351))) (node (node (lf 792721504878035080) (lf 878297596391964716) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 8707655931444491223180) (lf 9298275991627431346204) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526426767385) (lf 891789698207891468) (lf 66526426767385) (lf 66526426767385)) (node (lf 141304358985951) (lf 122052099670084) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 7969714099905612644488) (lf 954865384912748602) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 2023609) (lf 891811141905858572) (lf 2023609) (lf 2023609)) (node (lf 1099005867797004452) (lf 720657310414012436) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3178789)) (node (node (lf 8191210140077751713934) (lf 117657073221718) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 95509714830349899516968988) (lf 8781316786604770230280) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 138554371817700) (lf 999883785980575770) (lf 138554371817700) (lf 138554371817700)) (lf 3408249))) (node (node (node (lf 10134560903) (lf 878294296917508126) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402121) (lf 774704905331245084) (lf 128104447402121) (lf 128104447402121)) (node (lf 892941) (lf 6272613637970259607564) (lf 892941) (lf 892941)) (node (lf 136905641238745) (lf 129754184122428) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 99516339626131) (lf 1135014320024813612) (lf 99516339626131) (lf 99516339626131)) (node (lf 131404458762415) (lf 1035920280788975656) (lf 131404458762415) (lf 131404458762415)) (node (lf 16846119067) (lf 8707908114877520871436) (lf 16846119067) (lf 16846119067)) (node (lf 70927023743041) (lf 8781623065464292442182) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 18143888236565) (lf 954868683447631936) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362543129) (lf 891811143919124522) (lf 4362543129) (lf 4362543129)) (node (lf 9076870067985174806694) (lf 999880487445495828) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522869)) (node (node (lf 1319071) (lf 1144039659006836836) (lf 1319071) (lf 1319071)) (node (lf 12819325087) (lf 8191120055436793167880) (lf 12819325087) (lf 12819325087)) (node (lf 70926084202601) (lf 87965494116384) (lf 70926084202601) (lf 70926084202601)) (lf 3473791))) (node (node (node (lf 92919001325701) (lf 86870747643934) (lf 92919001325701) (lf 92919001325701)) (node (lf 1342104577880981547) (lf 9297969746852769595420) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 102762974708232082422267924) (lf 9445471633052583362572) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980599003) (lf 129754184122460) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838675991) (lf 95666840666158) (lf 5838675991) (lf 5838675991)) (node (lf 12953460909) (lf 1116998268758130752) (lf 12953460909) (lf 12953460909)) (node (lf 1827033) (lf 6272631653468280750094) (lf 1827033) (lf 1827033)) (node (lf 3219847) (lf 1071978764487606364) (lf 3219847) (lf 3219847))) (node (node (lf 33537050976269) (lf 116557561364552) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064422427) (lf 127555362160708) (lf 33539064422427) (lf 33539064422427)) (node (lf 66527500738601) (lf 7969714100451206758426) (lf 66527500738601) (lf 66527500738601)) (lf 3195205)) (node (node (lf 15235063971) (lf 1135043458626453624) (lf 15235063971) (lf 15235063971)) (node (lf 869299194036617376) (lf 999873890375729160) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2007267) (lf 8560262115688654241824) (lf 2007267) (lf 2007267)) (lf 107212584845336)))) (node (node (node (node (lf 1204357) (lf 878296495806578716) (lf 1204357) (lf 1204357)) (node (lf 125906229436549) (lf 6862900449926877265948) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023044231) (lf 6051171644292049518604) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564533) (lf 1044925280483311652) (lf 7852564533) (lf 7852564533))) (node (node (lf 11879440521) (lf 1026913083346157608) (lf 11879440521) (lf 11879440521)) (node (lf 97318390292645) (lf 8412670146501176623132) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798002144061472918) (lf 76971988451340) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060609606975724) (lf 972886377069330500) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 84628054252200188107210760) (lf 1035935128759353396) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1098979476296319124) (lf 1135043453861691504) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 107598678076773038304280644) (lf 9445705821332718682126) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408153)) (node (node (lf 17044242358287) (lf 1035944475614822484) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860061) (lf 5460875831733246869512) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846282987) (lf 972862187813503002) (lf 16846282987) (lf 16846282987)) (lf 3539301))) (node (node (node (lf 4630585349) (lf 1026927927893983260) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 8486258964412544385052) (lf 15503581351) (lf 15503581351)) (node (lf 12101532535098123517960) (lf 6051225687487578062860) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2040055) (lf 1044928579018194986) (lf 2040055) (lf 2040055))) (node (node (lf 14161191059) (lf 878304193461829676) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 864777994706092062) (lf 1433647) (lf 1433647)) (node (lf 16711885015) (lf 9445624755439914237964) (lf 16711885015) (lf 16711885015)) (node (lf 140204578824415) (lf 140746079043652) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1269787) (lf 1026927929907249210) (lf 1269787) (lf 1269787)) (node (lf 1564839) (lf 135799082024972) (lf 1564839) (lf 1564839)) (node (lf 61029942616135) (lf 8560027921910960783380) (lf 61029942616135) (lf 61029942616135)) (lf 3457321)) (node (node (lf 35736342749209) (lf 1135024763170685014) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592287) (lf 8191047997842755108872) (lf 4362592287) (lf 4362592287)) (node (lf 138554371768492) (lf 8560289133987883630618) (lf 138554371768492) (lf 138554371768492)) (lf 3506553))) (node (node (node (lf 13355901063) (lf 878300893987373086) (lf 13355901063) (lf 13355901063)) (node (lf 101716168319113) (lf 6862972507520915324956) (lf 101716168319113) (lf 101716168319113)) (node (lf 14698586323) (lf 7969714092754625363980) (lf 14698586323) (lf 14698586323)) (node (lf 136904835801273) (lf 122057602613316) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 99516071190661) (lf 837765197531136046) (lf 99516071190661) (lf 99516071190661)) (node (lf 8781442908838841073806) (lf 6862999537914772619308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 69825364418591) (lf 5682263785514463297550) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926621089857) (lf 8707863110767084290118) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 15944730714125) (lf 1026926277485690944) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639513) (lf 12013928540) (lf 8120639513) (lf 8120639513)) (node (lf 57731273498697) (lf 891794096254402580) (lf 57731273498697) (lf 57731273498697)) (lf 3506487)) (node (node (lf 10805813401) (lf 1117019160754192486) (lf 10805813401) (lf 10805813401)) (node (lf 17114325151) (lf 96766150606856) (lf 17114325151) (lf 17114325151)) (node (lf 1657386792662171752) (lf 1153009474127495200) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 878287699444989976))) (node (node (node (lf 1171595) (lf 1134993976845107230) (lf 1171595) (lf 1171595)) (node (lf 129204227498147) (lf 8412553052910864777244) (lf 129204227498147) (lf 129204227498147)) (node (lf 118761551708308) (lf 7969759128750899150860) (lf 118761551708308) (lf 118761551708308)) (node (lf 17114816699) (lf 1071984266475061352) (lf 17114816699) (lf 17114816699))) (node (node (lf 10268893319) (lf 1135002772938129454) (lf 10268893319) (lf 10268893319)) (node (lf 483379) (lf 9372062987713613070400) (lf 483379) (lf 483379)) (node (lf 1826977) (lf 96766553260046) (lf 1826977) (lf 1826977)) (lf 3514795)) (node (node (lf 88521223397525) (lf 125353654517832) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911211163) (lf 135805658841156) (lf 105015911211163) (lf 105015911211163)) (node (lf 62129453998121) (lf 6272631660065350516762) (lf 62129453998121) (lf 62129453998121)) (lf 3342663)) (node (node (lf 1351717) (lf 1144052856904466556) (lf 1351717) (lf 1351717)) (node (lf 9445602264933327044768) (lf 1152996279988027400) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2023635) (lf 1044923081460252704) (lf 2023635) (lf 2023635)) (lf 963877532842246168)))) (node (node (node (node (lf 1335431) (lf 878300893853155356) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 7895918118056491204636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 5682263784414951669772) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712114389) (lf 1044925280483508260) (lf 16712114389) (lf 16712114389))) (node (node (lf 10805682313) (lf 107213658914856) (lf 10805682313) (lf 10805682313)) (node (lf 130303739125925) (lf 1026906484464451612) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526426882133) (lf 972854491232108556) (lf 66526426882133) (lf 66526426882133)) (node (lf 140754468897004) (lf 1062958370958917700) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 119307817394327) (lf 1116999922052169780) (lf 119307817394327) (lf 119307817394327)) (node (lf 466967) (lf 806221308240166920) (lf 466967) (lf 466967)) (node (lf 130307766132963) (lf 693635711039127572) (lf 130307766132963) (lf 130307766132963)) (lf 3522841)) (node (node (lf 122606352326811) (lf 1117009268907638868) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738221912093) (lf 6051198663690790535176) (lf 35738221912093) (lf 35738221912093)) (node (lf 1941613) (lf 1062934181703090202) (lf 1941613) (lf 1941613)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 107212853608476) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 9371702679952213475356) (lf 57727112241161) (lf 57727112241161)) (node (lf 1794187) (lf 7305604284502109274124) (lf 1794187) (lf 1794187)) (node (lf 2039929) (lf 8560181056392919564330) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 1026915282369413164) (lf 29139004497941) (lf 29139004497941)) (node (lf 11142328850567594852390) (lf 7084360464600666636328) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14564368537) (lf 8707836057283482812428) (lf 14564368537) (lf 14564368537)) (node (lf 9445881518900173848766) (lf 1062977062656868420) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 102815008792731) (lf 1116994971498381370) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023591) (lf 98416626008090) (lf 2023591) (lf 2023591)) (node (lf 131407277777095) (lf 96766956109844) (lf 131407277777095) (lf 131407277777095)) (lf 3195179)) (node (node (lf 1297071879269629976) (lf 1035953267949748324) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 8523341883) (lf 720650711733633032) (lf 8523341883) (lf 8523341883)) (node (lf 69826572574767) (lf 765699902146953248) (lf 69826572574767) (lf 69826572574767)) (lf 3375485))) (node (node (node (lf 40134926082057) (lf 86870747316254) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 8486285986010308657180) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8043744303020015894674) (lf 8707583855704349605900) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9187586568371679461560) (lf 140749300564036) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6641530511650192507012) (lf 95666840338478) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318524526761) (lf 9297996777246626889772) (lf 97318524526761) (lf 97318524526761)) (node (lf 17114587355) (lf 8781316789903305113614) (lf 17114587355) (lf 17114587355)) (node (lf 17249067257) (lf 1044953867785830488) (lf 17249067257) (lf 17249067257))) (node (node (lf 51129237069837) (lf 105562445316160) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622837) (lf 135802974158908) (lf 16711622837) (lf 16711622837)) (node (lf 62129454243881) (lf 1044916484390486036) (lf 62129454243881) (lf 62129454243881)) (lf 3309885)) (node (node (lf 12953329817) (lf 1144040762276560998) (lf 12953329817) (lf 12953329817)) (node (lf 11806492703664705601592) (lf 999895883427069960) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1007733) (lf 999887084515262496) (lf 1007733) (lf 1007733)) (lf 878294296514854936))) (node (node (node (lf 1206988891270258692) (lf 878297596123529256) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 8633913991695749628042) (lf 9371783744745506291740) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134154915848340) (lf 9445498654650347634700) (lf 134154915848340) (lf 134154915848340)) (node (lf 2072701) (lf 127550328700988) (lf 2072701) (lf 2072701))) (node (node (lf 10671546503) (lf 878304193998700596) (lf 10671546503) (lf 10671546503)) (node (lf 1466531) (lf 1035953265466703944) (lf 1466531) (lf 1466531)) (node (lf 2105505) (lf 972855590743670798) (lf 2105505) (lf 2105505)) (lf 3227913)) (node (node (lf 720662262378037388) (lf 13087146056) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1126004372998078618) (lf 1112518865902731368) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136904835915945) (lf 7969759136447480545306) (lf 136904835915945) (lf 136904835915945)) (lf 3539285)) (node (node (lf 55528894341157) (lf 7822122132363240767512) (lf 55528894341157) (lf 55528894341157)) (node (lf 1859779) (lf 8560181037701221892104) (lf 1859779) (lf 1859779)) (node (lf 1859795) (lf 765702100633337892) (lf 1859795) (lf 1859795)) (lf 83572212760600)))) (node (node (node (node (lf 1597579) (lf 878307490923020316) (lf 1597579) (lf 1597579)) (node (lf 3154452519) (lf 9297870667660967264284) (lf 3154452519) (lf 3154452519)) (node (lf 57730333745223) (lf 666609715228344332) (lf 57730333745223) (lf 57730333745223)) (node (lf 16980549813) (lf 96768432308266) (lf 16980549813) (lf 16980549813))) (node (node (lf 1450125) (lf 1135014319756378152) (lf 1450125) (lf 1450125)) (node (lf 130304007577741) (lf 9150620974244193681436) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426882073) (lf 1062926485121695756) (lf 66526426882073) (lf 66526426882073)) (node (lf 115457138711704186634747966) (lf 999917870841004100) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 119309428007061) (lf 1144021519816441908) (lf 119309428007061) (lf 119309428007061)) (node (lf 1515699) (lf 1112477078286237708) (lf 1515699) (lf 1515699)) (node (lf 134705812644005) (lf 8781343814799604269076) (lf 134705812644005) (lf 134705812644005)) (lf 3178785)) (node (node (lf 8191075032088930599054) (lf 1144030866671910996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570810925) (lf 7305577260705321746440) (lf 68723570810925) (lf 68723570810925)) (node (lf 68726792429613) (lf 8560181047596826542106) (lf 68726792429613) (lf 68726792429613)) (lf 3482023))) (node (node (node (lf 738671712145571973) (lf 1135014318951071772) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 10920940896786378440712) (lf 7084324429206577840156) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 892997) (lf 8559982881516640485388) (lf 892997) (lf 892997)) (node (lf 113643749955258445950812216) (lf 9445795908718429044778) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 83418980732527781374738436) (lf 107213927350316) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015240155307) (lf 92366493515816) (lf 105015240155307) (lf 105015240155307)) (node (lf 14967070931) (lf 1044912086343974924) (lf 14967070931) (lf 14967070931)) (node (lf 70927023841393) (lf 972886377337913414) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 8043618172539944263818) (lf 1144016569262653498) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3825639465) (lf 135800424202272) (lf 3825639465) (lf 3825639465)) (node (lf 9076870068535266394310) (lf 1044916484390223892) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391797)) (node (node (lf 10805829785) (lf 1117018061242564708) (lf 10805829785) (lf 10805829785)) (node (lf 12953575599) (lf 8560027915313891016712) (lf 12953575599) (lf 12953575599)) (node (lf 131407344877742) (lf 96767761219616) (lf 131407344877742) (lf 131407344877742)) (lf 3359103))) (node (node (node (lf 9740205152083657170950) (lf 963857191004717086) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8560118009301034107016) (lf 9371729701549977747484) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 48933972254741) (lf 738667309266403340) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389615675) (lf 1044953872617767000) (lf 8389615675) (lf 8389615675))) (node (node (lf 7822230220957683957892) (lf 963877534318641198) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702697) (lf 9150620984139798331438) (lf 11879702697) (lf 11879702697)) (node (lf 17114587295) (lf 9445426598155821203470) (lf 17114587295) (lf 17114587295)) (node (lf 141304224751809) (lf 8781650096957661364312) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 51129505521685) (lf 1135012668542779456) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416524441) (lf 118759269007428) (lf 12416524441) (lf 12416524441)) (node (lf 66528037642341) (lf 8781650059574266019860) (lf 66528037642341) (lf 66528037642341)) (lf 3440961)) (node (node (lf 1335331) (lf 138551552344176) (lf 1335331) (lf 1335331)) (node (lf 141300197744817) (lf 74772965195784) (lf 141300197744817) (lf 141300197744817)) (node (lf 1007699) (lf 891800693324169248) (lf 1007699) (lf 1007699)) (lf 810731505138958360))) (node (node (node (lf 148436083138566) (lf 864783496760524840) (lf 148436083138566) (lf 148436083138566)) (node (lf 59926403964965) (lf 9150449837458353291292) (lf 59926403964965) (lf 59926403964965)) (node (lf 103367511432038939215151126) (lf 972874285931233292) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926889361469) (lf 118753430536252) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1253401) (lf 107214463893556) (lf 1253401) (lf 1253401)) (node (lf 93089501971846011145191444) (lf 1117019159478976584) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15504007331) (lf 999877188910612494) (lf 15504007331) (lf 15504007331)) (lf 3162383)) (node (node (lf 87971467526284) (lf 138551552344136) (lf 87971467526284) (lf 87971467526284)) (node (lf 35738222026797) (lf 792710509358055432) (lf 35738222026797) (lf 35738222026797)) (node (lf 128108541542568) (lf 96767358763034) (lf 128108541542568) (lf 128108541542568)) (lf 3162463)) (node (node (lf 125905692565667) (lf 7822194189957278826520) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940565910847266820) (lf 8191327221019652587528) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 8389599349) (lf 96768029655076) (lf 8389599349) (lf 8389599349)) (lf 1134990678310223896))))) (node (node (node (node (node (lf 155655) (lf 756690508633669660) (lf 155655) (lf 155655)) (node (lf 125905424130181) (lf 954846689523990552) (lf 125905424130181) (lf 125905424130181)) (node (lf 1468220762355195910) (lf 1071931485487595528) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 8389566549) (lf 1153011673150750756) (lf 8389566549) (lf 8389566549))) (node (node (lf 11745353871) (lf 954870334661230632) (lf 11745353871) (lf 11745353871)) (node (lf 59927477723173) (lf 85769423749148) (lf 59927477723173) (lf 59927477723173)) (node (lf 9076798002144061571270) (lf 76970377838604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224768237) (lf 140746079043644) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 84628054144109948558278664) (lf 1026919680415924276) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 134702322458773) (lf 1117018059967430756) (lf 134702322458773) (lf 134702322458773)) (node (lf 59930430971941) (lf 8191327224318187470862) (lf 59930430971941) (lf 59930430971941)) (lf 3178773)) (node (node (lf 52229017165847) (lf 1026937272601968724) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570860085) (lf 8190984947447971807240) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846266603) (lf 1044919782925107226) (lf 16846266603) (lf 16846266603)) (lf 3375461))) (node (node (node (lf 872488965) (lf 963856091493089308) (lf 872488965) (lf 872488965)) (node (lf 11745419427) (lf 756690504137375772) (lf 11745419427) (lf 11745419427)) (node (lf 57729259970569) (lf 8781316788803793485836) (lf 57729259970569) (lf 57729259970569)) (node (lf 1040503) (lf 1062942977796046890) (lf 1040503) (lf 1040503))) (node (node (lf 1812111379) (lf 810742500255236140) (lf 1812111379) (lf 1812111379)) (node (lf 1062946280693907596) (lf 9372062967922403770396) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564384981) (lf 8191246158425383026700) (lf 14564384981) (lf 14564384981)) (node (lf 141304358985919) (lf 127550328897604) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 7969822190145161576596) (lf 954870335869190202) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564851) (lf 972854491231969292) (lf 1564851) (lf 1564851)) (node (lf 1099008066820260004) (lf 8191075026037589147668) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375401)) (node (node (lf 1318945) (lf 117660831318102) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 693629113432489992) (lf 1564735) (lf 1564735)) (node (lf 130307833233580) (lf 1044919782925369370) (lf 130307833233580) (lf 130307833233580)) (lf 3424633))) (node (node (node (lf 11208302727) (lf 774706006654812190) (lf 11208302727) (lf 11208302727)) (node (lf 101716705222821) (lf 9150359765465805717532) (lf 101716705222821) (lf 101716705222821)) (node (lf 1728595) (lf 720652910220017676) (lf 1728595) (lf 1728595)) (node (lf 136905641107641) (lf 108863462883396) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 117110136283283) (lf 1144008872681259052) (lf 117110136283283) (lf 117110136283283)) (node (lf 131404458746027) (lf 9150620980841263448104) (lf 131404458746027) (lf 131404458746027)) (node (lf 1126021967331868826) (lf 9445777877827245113356) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 70926889590897) (lf 999907975236386886) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 18143888236557) (lf 954870336271843392) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120705081) (lf 12013928516) (lf 8120705081) (lf 8120705081)) (node (lf 1908841) (lf 1044916484390289428) (lf 1908841) (lf 1908841)) (lf 3359031)) (node (node (lf 12953329823) (lf 1144039662764933220) (lf 12953329823) (lf 12953329823)) (node (lf 17114325179) (lf 8560054936911655288840) (lf 17114325179) (lf 17114325179)) (node (lf 70926084186217) (lf 972865486348320800) (lf 70926084186217) (lf 70926084186217)) (lf 3506559))) (node (node (node (lf 11342651529) (lf 107212987826206) (lf 11342651529) (lf 11342651529)) (node (lf 1342104577880973346) (lf 7084387479601361141788) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 119311307530389) (lf 792727002301153292) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980598971) (lf 130853695766620) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838725143) (lf 107214061568046) (lf 5838725143) (lf 5838725143)) (node (lf 12953460905) (lf 1135012667536048192) (lf 12953460905) (lf 12953460905)) (node (lf 17248805081) (lf 8707601871202370748430) (lf 17248805081) (lf 17248805081)) (node (lf 3416479) (lf 1153049056546455644) (lf 3416479) (lf 3416479))) (node (node (lf 51129237020685) (lf 116561319460936) (lf 51129237020685) (lf 51129237020685)) (node (lf 34638576050203) (lf 135805256138820) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731139051561) (lf 720660608948895770) (lf 57731139051561) (lf 57731139051561)) (lf 3162439)) (node (node (lf 11476983971) (lf 1144050654123114616) (lf 11476983971) (lf 11476983971)) (node (lf 1153027620231119024) (lf 1044909887320522760) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2007251) (lf 8781623044573571514400) (lf 2007251) (lf 2007251)) (lf 954846693215076376)))) (node (node (node (node (lf 1335429) (lf 783712106397941788) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 7084261378811794538524) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 126458200121538) (lf 639588117464072204) (lf 126458200121538) (lf 126458200121538)) (node (lf 7852433461) (lf 1062939679261229092) (lf 7852433461) (lf 7852433461))) (node (node (lf 1171593) (lf 1026927928699289640) (lf 1171593) (lf 1171593)) (node (lf 97318390292621) (lf 9298113862040845713436) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076798001593970114710) (lf 1044912086343712780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754468946164) (lf 108857825738820) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 84628054252200188107194376) (lf 98965375549492) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9002839869819446395028) (lf 1144050653250650224) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 107598678076773038304280612) (lf 5903651739295679725588) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424537)) (node (node (lf 52228882915351) (lf 116557561593940) (lf 52228882915351) (lf 52228882915351)) (node (lf 35738221977645) (lf 639585918440816648) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040943787) (lf 84668569911322) (lf 16040943787) (lf 16040943787)) (lf 3359079))) (node (node (node (lf 2483134469) (lf 1035913685531148316) (lf 2483134469) (lf 2483134469)) (node (lf 15503515783) (lf 756690506821730332) (lf 15503515783) (lf 15503515783)) (node (lf 1794243) (lf 792718206208000012) (lf 1794243) (lf 1794243)) (node (lf 2089207) (lf 1062942977796112426) (lf 2089207) (lf 2089207))) (node (node (lf 14161240211) (lf 878307491996762156) (lf 14161240211) (lf 14161240211)) (node (lf 25841409253391) (lf 963857187447832606) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564384921) (lf 972854491500707852) (lf 14564384921) (lf 14564384921)) (node (lf 9445881521099734106334) (lf 1044957166320730180) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 32437673631771) (lf 1035935129162006586) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564823) (lf 1112516660705427468) (lf 1564823) (lf 1564823)) (node (lf 108203214782563847118798886) (lf 8781415872393642328084) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506473)) (node (node (lf 35736342732825) (lf 1135024766928781398) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523358271) (lf 8559982879317617229832) (lf 8523358271) (lf 8523358271)) (node (lf 1957999) (lf 9445795899922336022554) (lf 1957999) (lf 1957999)) (lf 3539321))) (node (node (node (lf 13356032135) (lf 837756401438113822) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160357) (lf 7822203199355556839452) (lf 128105521160357) (lf 128105521160357)) (node (lf 14698602707) (lf 720652912367501324) (lf 14698602707) (lf 14698602707)) (node (lf 9445854497302812360920) (lf 127555160834116) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 117110136316053) (lf 878304193596047406) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715651726) (lf 7084360466799689891884) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 192420910907422) (lf 5903624714399380570126) (lf 192420910907422) (lf 192420910907422)) (node (lf 141304359002361) (lf 8707908146763358076998) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 33537051025429) (lf 1026927930309902400) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953526453) (lf 135805256728680) (lf 12953526453) (lf 12953526453)) (node (lf 57731273498665) (lf 8781541973183208931348) (lf 57731273498665) (lf 57731273498665)) (lf 3359035)) (node (node (lf 12953329821) (lf 1117019164512288870) (lf 12953329821) (lf 12953329821)) (node (lf 1581121) (lf 891809492369981448) (lf 1581121) (lf 1581121)) (node (lf 1657395039200723052) (lf 891800691847757856) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 711652313336627224))) (node (node (node (lf 1269899) (lf 1135014319085289502) (lf 1269899) (lf 1269899)) (node (lf 6862972516324592599178) (lf 837755300114546716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1098997070630109332) (lf 765688908641288204) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16846250171) (lf 118753161936956) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429659287) (lf 1135014320159031342) (lf 14429659287) (lf 14429659287)) (node (lf 417811) (lf 9372081002112122585152) (lf 417811) (lf 417811)) (node (lf 17248805025) (lf 972874286065451022) (lf 17248805025) (lf 17248805025)) (lf 3547567)) (node (node (lf 86322065875085) (lf 125357412614216) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001260044443) (lf 1112516664597741638) (lf 138001260044443) (lf 138001260044443)) (node (lf 66527500509225) (lf 738675005847797786) (lf 66527500509225) (lf 66527500509225)) (lf 3490121)) (node (node (lf 29140078370853) (lf 5829873772398985314328) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027619828400288) (lf 7969885227341442498568) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 2056419) (lf 1062937480238170144) (lf 2056419) (lf 2056419)) (lf 1026904287253135384)))) (node (node (node (node (lf 1597575) (lf 837755301926486044) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 8412426952121298173980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 5903624713299868942348) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712114357) (lf 8781713118765142343716) (lf 16712114357) (lf 16712114357))) (node (node (lf 11879424137) (lf 1116985075893731368) (lf 11879424137) (lf 11879424137)) (node (lf 130303739125901) (lf 9150611967044938924060) (lf 130303739125901) (lf 130303739125901)) (node (lf 48934106603545) (lf 76971988516876) (lf 48934106603545) (lf 48934106603545)) (node (lf 2089087) (lf 1071965570347876420) (lf 2089087) (lf 2089087))) (node (node (lf 119307817394325) (lf 1135006071473012788) (lf 119307817394325) (lf 119307817394325)) (node (lf 516135) (lf 98415418048520) (lf 516135) (lf 516135)) (node (lf 130307497681061) (lf 693635712649740308) (lf 130307497681061) (lf 130307497681061)) (lf 3162395)) (node (node (lf 87421577519247) (lf 1135023663659057236) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311917) (lf 792714907404632072) (lf 68723839311917) (lf 68723839311917)) (node (lf 68727060930661) (lf 1071941381092048922) (lf 68727060930661) (lf 68727060930661)) (lf 3375473))) (node (node (node (lf 10000375941) (lf 1116978478823964700) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 6420241642551826022428) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925259) (lf 7969687071156861091852) (lf 1925259) (lf 1925259)) (node (lf 70926621024345) (lf 1044928579018391594) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 46731190542357) (lf 1026927928967725100) (lf 46731190542357) (lf 46731190542357)) (node (lf 11142328850567594852366) (lf 954855485617012776) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 136903762026649) (lf 8781623033578455236620) (lf 136903762026649) (lf 136903762026649)) (node (lf 9408965512754617893054) (lf 1071984262045827140) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 102815008776339) (lf 1116999922454822970) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023575) (lf 135800021352474) (lf 2023575) (lf 2023575)) (node (lf 131407277777063) (lf 1071953478270435348) (lf 131407277777063) (lf 131407277777063)) (lf 3359023)) (node (node (lf 1297071879269613592) (lf 1035953271707844708) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 8523341871) (lf 720650713344245768) (lf 8523341871) (lf 8523341871)) (node (lf 69826438291503) (lf 7969759139746015428640) (lf 69826438291503) (lf 69826438291503)) (lf 3391869))) (node (node (node (lf 9740061028098481635332) (lf 107212987498526) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8560118009301034123428) (lf 783712104586002460) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1744981) (lf 6272631652368769122316) (lf 1744981) (lf 1744981)) (node (lf 9445854497302006923448) (lf 972886382975057990) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7822122132367603810436) (lf 107214061240366) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783085) (lf 9298023798844391161900) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967070879) (lf 792718206342217742) (lf 14967070879) (lf 14967070879)) (node (lf 141304358969537) (lf 1062968266563747928) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 51131384569883) (lf 107215269527616) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526441) (lf 16576643132) (lf 12953526441) (lf 12953526441)) (node (lf 66527500755017) (lf 1071938082557362196) (lf 66527500755017) (lf 66527500755017)) (lf 3350935)) (node (node (lf 1319065) (lf 136348770959472) (lf 1319065) (lf 1319065)) (node (lf 96718788228421268288241696) (lf 1062946278210371592) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 958563) (lf 1062937480237973536) (lf 958563) (lf 958563)) (lf 774702708119928856))) (node (node (node (lf 11611119757) (lf 878300894658461736) (lf 11611119757) (lf 11611119757)) (node (lf 1417261) (lf 864776895194464284) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 96766418976780) (lf 1761367) (lf 1761367)) (node (lf 68727732019293) (lf 129749620391996) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14429708439) (lf 864790093830291508) (lf 14429708439) (lf 14429708439)) (node (lf 1466515) (lf 125351842578504) (lf 1466515) (lf 1466515)) (node (lf 140752388292768) (lf 1152999578522845198) (lf 140752388292768) (lf 140752388292768)) (lf 3178765)) (node (node (lf 87971467575444) (lf 136348770959432) (lf 87971467575444) (lf 87971467575444)) (node (lf 1126002723126591642) (lf 1112519965414375528) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136904835899561) (lf 8707628899397204787226) (lf 136904835899561) (lf 136904835899561)) (lf 3359063)) (node (node (lf 88255274414894044026257412) (lf 7822131139562495524888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5704851525) (lf 8707754990291166740488) (lf 5704851525) (lf 5704851525)) (node (lf 1728691) (lf 765702101170208804) (lf 1728691) (lf 1728691)) (lf 107212585173016)))) (node (node (node (node (lf 1335443) (lf 85771235688476) (lf 1335443) (lf 1335443)) (node (lf 6912548903) (lf 9371657643955939688476) (lf 6912548903) (lf 6912548903)) (node (lf 48933166964745) (lf 7969660049559096819724) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547861) (lf 972874287944499242) (lf 16443547861) (lf 16443547861))) (node (node (lf 1319049) (lf 1144006673658003496) (lf 1319049) (lf 1319049)) (node (lf 130303739076749) (lf 1116978477548830748) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426865737) (lf 1071933684510654476) (lf 66526426865737) (lf 66526426865737)) (node (lf 115457138711704186634616894) (lf 1044953867785797700) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 119307817394313) (lf 864793392365174842) (lf 119307817394313) (lf 119307817394313)) (node (lf 1564857) (lf 135799081762828) (lf 1564857) (lf 1564857)) (node (lf 134706081079461) (lf 792721505279803412) (lf 134706081079461) (lf 134706081079461)) (lf 3211553)) (node (node (lf 8191210140627843104918) (lf 1026938372113596502) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570810909) (lf 666607517815701512) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693613) (lf 8781541976481743814682) (lf 7315693613) (lf 7315693613)) (lf 3539313))) (node (node (node (lf 1006706695) (lf 1144000076588236828) (lf 1006706695) (lf 1006706695)) (node (lf 10920940896786378424328) (lf 774704902646890524) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 565261) (lf 8781343810401557757964) (lf 565261) (lf 565261)) (node (lf 113643491687329514818043960) (lf 11811717180) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 83418980840616371656237074) (lf 1116987274916986924) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 97318524510351) (lf 1116985074618269736) (lf 97318524510351) (lf 97318524510351)) (node (lf 16846151899) (lf 1062926485121892364) (lf 16846151899) (lf 16846151899)) (node (lf 70927023841345) (lf 8191327255104513048646) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8043618171440365453450) (lf 1144021520219095098) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3825639449) (lf 135800692441124) (lf 3825639449) (lf 3825639449)) (node (lf 9076870068535266394278) (lf 891794094777991188) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424565)) (node (node (lf 106113677910169) (lf 1117018065000661092) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575583) (lf 8781388844198808289288) (lf 12953575583) (lf 12953575583)) (node (lf 139654017663150) (lf 972874287273410592) (lf 139654017663150) (lf 139654017663150)) (lf 3383707))) (node (node (node (lf 9740205152083657170948) (lf 963877533244899358) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1400875) (lf 6862999529118679597084) (lf 1400875) (lf 1400875)) (node (lf 51132995510293) (lf 7969732107153134878732) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523833403) (lf 1071975470382039128) (lf 8523833403) (lf 8523833403))) (node (node (lf 7822230220957885309060) (lf 1026916381881040942) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953460911) (lf 9371981913024715604014) (lf 12953460911) (lf 12953460911)) (node (lf 140202699612375) (lf 720654010268516366) (lf 140202699612375) (lf 140202699612375)) (node (lf 17249050817) (lf 8707908156658962727000) (lf 17249050817) (lf 17249050817))) (node (node (lf 33537319477261) (lf 1135014321366990912) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622825) (lf 12013240388) (lf 16711622825) (lf 16711622825)) (node (lf 62129454227529) (lf 792721505682456602) (lf 62129454227529) (lf 62129454227529)) (lf 3473729)) (node (node (lf 2885984291) (lf 139647305891952) (lf 2885984291) (lf 2885984291)) (node (lf 141300197744801) (lf 1044909887320457224) (lf 141300197744801) (lf 141300197744801)) (node (lf 811091) (lf 8560181050895361425440) (lf 811091) (lf 811091)) (lf 864774700667502616))) (node (node (node (lf 148437156880390) (lf 878307491728326696) (lf 148437156880390) (lf 148437156880390)) (node (lf 33538124898317) (lf 9298023790048298139676) (lf 33538124898317) (lf 33538124898317)) (node (lf 103367511405016791359471638) (lf 96766419238924) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 68726792364093) (lf 122052099670076) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 18143619751945) (lf 954862086377865268) (lf 18143619751945) (lf 18143619751945)) (node (lf 93091568025198314593337380) (lf 136347495825480) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15772442787) (lf 1044913185855406094) (lf 15772442787) (lf 15772442787)) (lf 3211535)) (node (node (lf 1302559) (lf 139647305891912) (lf 1302559) (lf 1302559)) (node (lf 35738222026781) (lf 630578719186059272) (lf 35738222026781) (lf 35738222026781)) (node (lf 136355080093864) (lf 999895884635029530) (lf 136355080093864) (lf 136355080093864)) (lf 3277151)) (node (node (lf 125906229436579) (lf 7822203197156533583896) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 8560262102494514708488) (lf 1630279) (lf 1630279)) (node (lf 8121131109) (lf 96768029851684) (lf 8121131109) (lf 8121131109)) (lf 1135014318682636312))))))
set_option maxRecDepth 524288 in
private def p26252 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3472463c07100de20fc43888f1118e24f4097838904c235ca5d0c5f306711c461a4823d021a1cb43ce8710972719842fc48d58026002c03447978fbe1b2c21587fc8b9b01bc0368b8d1742064c5c8442b8cc21a3a201c4030a8e13cc272842b0afe160431888d51726256436589e30cc21864357868b0d6616bc2dc85950b460e9c1e388e90b9a22fc49a821d0f2e0984378873705692e4e2bf863112ee10dc038806d00d6004c00583c11e9e1ad42f9866d0cc214dc2dc893513c623a45c980690ff2029402a82e5117e16a42cd826117912e4e4f1843700e201bc035835907da0ce41728113117e16a40ba859b04c220dc6bb8e3902aa31ca46ac403085615fc2c084fb0c6213cc21b801d0026279c362895911aa12bc1ac841117260fb419683bd0b7e15125c9c4fb0c6210dc16f85bf0a8a2e2e19683e891ab279c4bb8581086e01c4036806b0026002c03487f9014a015416f82e511d216fc45f85b517162f2c141827b1816146c5df442b89ca13cc037806d00d60064009800b092218b43268645097212cc2568069014a10ac16f8f6111aa1dbc5c94f5f9ebe1b2c35e89609ebf257436289ea972701bc03581751ebe2e4a46ac7df0d961b143fe88d510013d864a286cb0d8a265c46a899a9ebf01bc0358f5f016e01543758941035e343a5c9c81b0d961b1441d883f11ab19841e586b2885701ac005801300d201bc5bc8175172610ac46a87db11b2203c02a8f5f816e14c25c9c33d06921f745bdc2f106192de6037806b0032002c3b7c17901ad10ae009801d082201bc035817508561f8c4b2881f0e5f02dc3758d170e53343c0b08c148dd71b9460b814b18411b960aa81471a4914c6037806b17222de45c9442b843a151c037806b0856208c3f3898300aa039411e872d0dd61c44085810d028a05645bd442b843a151c21b86e5085608f411c805503da1fac18787dd03e602ec3f785710b7a1fcc2d9842d8802353a215c21d0a8e01bc03587270e521bc4373878f0ee210ac02a87eb089210b43f985710fde182c1fd846508c2059c0a88c32885b18ac2d984010a6110ae39786ed0ede1cb437587110a8e10ac21683fb1ebe1fbc3f5857108021fca7afc06f00d602dc0878b9116f3051c5bc46e58a8e1f2c41380550c560394224823d0e4e1cbc37886ed0eee1dbc23f842d08020fec41785711055100e2a3806f00d6124420186e512e6224c4eb88e5014612e425984ad043a1fd44c789a506920154072823d0e5a1bac388810b016602dc0ba88329ebb278c7aa893489c313840d24e1b85e618bc33685f8914f229c0f881ef120d229e45a81f3114d37ce178830a861f0bc41874c59933e0fec4c14be18026002c5e0c11b00d11cd6038806b0e6a2f04711828918cd2f0613d827d19052ea64f189e70d7e25625c7c28b1c350da617683688e6b01c40358e0118b20a0c6f9440388061b96009800b13ae1b94036806b09e60292201cf5d1126275c201897300aa12e43fa440392e6224c2d78547080615c44e48629043e0b7c4aa8343047a1c9c378878f0a62100425689a48807191432682c3058a004c005857d0b7214d429984030dcb12e40344403855a26e400e862d086e10d4038806d00d6006400984b9096612b44c789a508aa0fec5f08b7f162e2e3c5e08403067217e407d817f01061bfc3728735175219d42d2867317d20d8c1418264975301c45e0806f1752276c333893106ca2f627aec43500e201b4009800b12e63d7411682d307960f2444989d713be21942b889b9097212cc25680690fea263c4d284e300aa0fec2668be49ebb01c403682cd0a8e124444989d71392087c31482df12aa0d0c25c84b3095a1fd44c789a500aa03942008449047a11fc3938f5b8f7e1dda167c6610d610b36166832d059d3d662c48f5780e2078c138469585e60dcc2f5833886130bc418446918d2a178c3484f5585e6199c1bb4ab5868e0d0455a4f538c6603bc22584889e6f18b43098f3a9e2f0bcc1b84b0d8c361a4a294c3ab07b20c6c78b87588a4718b479b446f8c6208a427e853e87df178c2f8846e8257148c2f28528824b04ac191812487d70fbc18f83ea95cb2b9458686bf161d3d4630f85209e9f1b641e086b29e9b0d7412d4f4b86b206fc09443e187c20f7419c4f49890610427a3c35704b63d1619683e69e870d6c32b42b985723d0618d87390f521d22209c3f1082511d6316835f0cad11b623685e708e93cfe2f185f108d53cf61ae80ef02510976112854284b30964190825c9e770d7c32a4471819e11c279cc3610cad3cde1b086549e6b184c327405b8842016a399c7b10e653cce1a783e89e63010c03e4f2f8046006c796c58308713cae25e85f89e53160c2d34f279e1a098a792c7b30e693c8e01f807e9e4301fc786cf0d0e693c7e260843880b7010402d4f1d86be3c6e30886528ecf1ec43b34f1986361cec78bc7bf0e8d3c56021807e9e0f0f343308f069e270a6c2d34f118f621bf2787c7b10e2d3c363d986fe9e170ea4176826106fa0da2784c44908f93c1e31784dd0da21aca782c631044a0ce2781c3c70cda0dd2780c35903aa04a277fc62f0b723bf611685449df716cc11082b49df315242a68afe9def152427c850e9deb01dc0e4817c9de70b8c03b82aa9de303bc2444eef86760dec1ea4eed89f214ba31cc6250c71) (q (ReplayFast.packedGroup 6 0x177c23e89290766217239cc31b0c7e1d1c396c7bf0f450ae615c81130e1f1c3c36486c712a91c3e4ed86cd12b9042638781088e23069c0d68f6510d913861a5862517450ec63ce872c8573044c27082b911861b1c45d42b98782044c15c83b08dd3265c363898e8763076c476807100da0b7c1f6832105950ae61e0837902263c641a6862f0c4a0ae43638d1b113635cc17682610762087418d87490dd21ce415a85af09ca1ad215ccf1903b63d94449886501c608740ed8f6507820de4089834d0c5e189403880130016124403484e50d6a346c43289730b5e0bb413083b10ade01545e282b903161c427b2c06f00da13740ce437980e201bc179866d06f13c6678c81129ec720ec36388329ec302d439444e182263c642708f5d91361b1c4494f198ffa1b1c3fa4917869e0f9a270c1130782245c24884e11c730d3c0ed83e88e770394071885c89c323b410e873b01ca038c6b986c7134a1384432491780e201b416b82cb06420f9a476c8e50d8e23b239dc34b173a1894037806b1a360bb41d8831b0e8e1bc439d87a303b605e448b89db121e20cc2fe8387016a0c0248bc34b0c4a1b1c2b589170c0618fa6b9c0e501c626b4270886c9ab71d74696c7a90f4d346e49c86c71261334e30c868e86230bc41884b9d80e201bc1798b9c974708f431f87d38e5a1e743d5440386961894175860303de18fc17f82358a861e920d0c3bf033506760ce832f0341044e11a8113122601bc0358cd308061f4c0ba88370e5202d425a87f89207240c0b3889782a230aa394c06f00d61ca45d147d38806334c089801900161bac25a80d48dd701bc0358178880708d40898cd30fa6100c4bb88970016244c4c9806f00d60064375817901b91bae037806b02ea20dc05d86eb1a35334e11a811319a513861e684e099a707440eb8837122601c40378cd3073e0e147ae4cd3906e244c037806b0032002c3fc80d5016a306c605cd1302aa34ea5f0c1d102e92f2e30e868e977b1bbc3b04113846a044c4bb4ba380de01ac5d147298dd61ca25d1c6eb1a2d240e037806b189e34940a68d668b730f041f64113846a100c3e985b917461fe4089811f17c20d4c4c982f100de01ac0ba89d7106e15b45de84c91806278a089c23508061f4c2dc8ba30ff2264c037806b12062f2c08b80c9106e044c4eb89e30ada13246d38cbd028e37b2089c61d0b7208d420187d317461fe44818bcb019201ac0368117106e0294089835305e201c403784e5033a275c434856d06163d54348829b126a22fc09783891b0d2f2e1a982f1175e2f2c601c61d06192f2e41b899300de01ac4f184c9177a109c6c78c97029a350a5dec06f00d635546d3814d19792ebe037806b039307240ba490386a6264c1788903137a18845d7830c977313ec2904baf822e032441b889700de01ac5d78b89028e2ee25d1c00b00e201bc00980fd00aa01a444b8baf178e300c5ef867d06ca3d722dcc2f1046a1f4c20180130016188c25a87f912ee01a402a85b9069e0c340688837112e2e425cec3bb06e12e46037806b175e2e240aa8c02912f15b44eb45b9846a25642dc89e70d8a275a2dcc49108061f4c11a84b50ff225dc2538013003a10444d480e5001601a402a85b9139a256444b863113ae1b2c4f1866111d31394359489780aa0f2c1e688e910d2275c10e81ad0ada1c42270c06f00da03dc27042358966100c11a889717221f4a3c9c79d0f252e463f388ff08ee0074009800b097201a420887dd11f601542dc890b124a240c48349258c5a184c3cb83210ca1240e2b383fb17cd1f9e316861706aa194211ac89708ee18b43e98403003a006c00c801300160be411a86510c26185410a84b901b601a420887e712061fbc5ce896c920707cc48187e3017234b42b089729207159c1fd8e0c8e1b1ee438648d99eb61c2a42cc5430e1908d625982348f2f13ec2a045b98ab610045fa4235912e004c005836100d2191c1ad87d305f218b4201801901b608d43ef87f50d8a1e5c40045438f721cf20d2c323063e01bc036819b09d2069211ac01d08ee004c2088321063e0cf4175862b0922039411a8965128a01542a185b9021a1c2c378874706360ebc1d483ad1336249442c84dd110b19b435945b986460c7c037806d034e06b40cd88588a87087c10e898b11b2150c2dc898f0d8a266a11ac0e508ee004c00e841106460c7c19e862b00de01b4248860f017222144a0890309ca069442a83ad046a356c66981931a3508d619e82eb046e08d478c8302971b1bc43a3831a92070394191831f0c5601bc036810b171a2e4438586f10eee3c242658193034a215244bc62d0fa6100c00e80190026002c44b865106c20d5425984ad01b6260c48187eb082225a40348b9d817222125cdc75d0e571ea43954b958f7e1e3a44bc617112e12b44814897895a225a3f3c7e7130e25940f980550ace2ef244bc7d30c26267c0f986151306006c30b800b042a006400984b901b61fac0348969017201545ca488580aa2e8c5cd841917391f4e20188970fa6224a387c70f0f521d723e9c62d09ca1f4c43e835b0ca2178c3088f4f11361af444f47d38c5a1b2c362889b113e18443308651063e1aca397c6110ca1100e201872f112d1e6e3ce879a8e5f01bc03584f3097212cc3e9888516f205d43978806979305846874bbf8dd6) (ReplayFast.packedGroup 6 0x1ac00e801900260f4c30c85770ae625dc4e684130b9a13a426c868b1352168c28d8515080222fc37685f908aa119c3c7c10d105d1bb6038806b16822c9413d8b448b9b198431784370b990f4e21b843500e201b400e801b0032004c1d9857512ee0f4c7a4853510950f4e08f893507520bb44de86610856179c2fd861b0c3a264c48983fb06f60f4c31784d90d660cbc24743d38676264c037806b092226a425d84490f1e1cf43a186e70dda1d6c3b983d308c211940d3815d016620be0ba88368f1f0cec037806b060202ec41b81cd02f11d16330862f0d66212c19385330bf10ece33085790c2212cc256845507661a2a39dc6c50d9a038421b80130922279c316835f0c2219442ba84b9096612b439c854712fe104c2dd89d31002266c4d889c50c5213e43058449080203941fd847f1d2e1ddc2e186f10f0e143239cc62d0aee1942394c62d0e5d1c2e1ae806702451bbe2f8868e8b9b1acc425847d879616f223dc2611be90ece317835f0ca215d42bb85010b4e17e419383290d6216f416a82ca86f318943008f090c7e0ae639687768383039c78441a9923602ec4cd41a582d634f208ec169187104360d4872881c3043408e80e082430874270411f878e0de208ec1cd0dd50456377874482270bac18040e1821a12bc25a81130c4a124408e88071046207c413834b0c0215bc31f87a30de21ddc07084cb09d23c2438580e71005038608a84910572043425a811d104612bc41381130c02201c1a58625103e15bc31f87a30de21ddc08f80e1022e1732070c4af104e12d441180e103490456089811d100e0d2c08684b5104618043128491103e15bc31f87a30de21ddc257882702420d6423d847c81c31244070811501d63c2440183b30e8d06960d281c0823f044c08684b5023a208c3008491095e209c403834b0c4a207c2b7863f0f461bc43bb811f0b9b11ec7b141c1824617340e08802834b014c2798122823b04340eb82b9021a12bc25a81130032002c248811d034a1ca406e861d0e7220bc3c7889b069610ac07386250e76180431f87a30de21ddc78484cd12c21b344ef484b8c5e1984357482f92921eb636689a48e73044c27287388e77266c36189448e7301bc036819d0e91069615c81a50e511ba6037806b0e8e0ecc61181471a310ece037806d0316061466641a5821a0d6408e801d095e004c208843500de046c5ce83e907820efc27181a51102222443c889f108604bc2668d911b36106c5d641a58032002c08684b501ba0bc41ac861d06160fa41de83bf07820cc419683eb173a007425780130822044c248834b086e1a44347829b0bde231c2df86c10a8a263c4728865126226944e486010b6e039c26682ed0765047615c810d096a044c37481130e1e044c08687291eba12bc248811d034a18041a5862513d625fc4d884c90ade112431f84630f4a14c63dc8770823b043408e83c107d10ae608682b90a62201a15cc10d095e12d4089862509220d2c15c85311046207c41386010ade18fc3d186f10eee075c23dc4490c4a11ec200882f0c621c2c40180e71e12132c266883f0cc23d3c40d86cd10651c2e037806d033a03ac26e819b107e0efc361881a88f701bc036847f08f6039c265819d100514c60eb81a88573043408981d7057111f641d86c910350ae67b181a9816601bc035890300de01ac0d4410d82260ae4086847d13d61b1c4ef447d822604340d2c6c10d76276a086c2b90226043440086c10fe906860e986ea821b043415c811311da015445d410d82260d3439c80190016124423e870b0dd6043405980d501ae042c1a784a707d20efc39d410d8e721244089834d08fa1c2c375806f00da1764086810b01c2038c0d281a110050696009800b00d214c2086c7390922044c1a6847d0e161bac15c810d034a1c4e1df83e8835305640a2815d187104361a68491021a20fc3608832821b02d442580e303520432385c1a703a6071c087810d0166038c2ec8803016a212a23ec113069a0ae431284910e261bb43d6847d0c0218fc38586c10ad6227a385c89b112511f639c88e908fa1bac00c800b01ae208c2ec8f6111fd1766178834f180511f647488ed0e261bb43d68113069a1ce415c86350c4a004c00584910c3601a4375847d0d8215ac41f863f1722180c2c0891b05e20d3c185851b0d2111f64ef84a709221c4c37687ad0e161bc43bb834d0c4a01bc036889b134a18fc07285d908fa132c266819d10c923b615c8113113e1b0444948e983b61ce245dc97f0d8225ca44dc56b0ade25ca39cc4f30e7121f6037806b016e05ec40d47398572044c39c80b316f221f436686c313bd21f64b087df10fa0d34312806f00da12442538941129215bc02a80e502161c2c38986f10dda1ddc3d6863f0bb211f426584cd033a214239cc06f00da1ce43ef88bb10a213940ce473980d601bc0ba86c3100220fc0d7889a8573044c15c849109ca1ce245dc06f00d605d440d81a91137240c39447398cc218bc7a786b3074e0f1c1e683cb0e921e3c39c87df0d9a1fd23c7c87d0d9a224a39cc0e3069a334c312878f0d9a15ac48f88d1129a0bb410e87388f1f189449888e513720bb410e85650e7317fc39c474990a21b34432474780de01b46678d270326343a2efc62f11d10ece3128559043e18fc3d186f10e8e1ddc3c7831b0a5e))) (q (q (ReplayFast.packedGroup 6 0x3d7c4aa47a780de01b43bbc323063e066a378c06f00da1bc23b0c1a70ec21b9c36586bf0eee3d944ef47778ec21b9c365877710c91d863bb81a700de01ac03686b909d60674417876110e21e9c3d483d507321eee0bc88028f5301bc03684eb033a01ac1a1834510861f3c03380a48f4f196c313806f034e01b4275819d105e1ae403887590f7e1ef434e85af059a21242da88648ec320bc35c806b00e2047c36a884f10ca21a432e83810c4a0d1c2fe83d50eba1d843d487630f4e1eec31d86830ad615742ca859b108621844238203054920be1d483af109e047c43847f3828e052c63f47dd8eb21e3e3df87bc8eef1d9427581ab034e01bc03586e70d9605e4419476580de01b43b28d7f030633ca3b2c06f00da06140c58cd68e9f18b41af86508e8f002c00986150ca60d7c0344745832604c239fc1cf07d51cf63d987648de30efc1f6832303351bb61e482cb0666066a374c7690f421c02373c06b190a10fc72a468d8ec21d8c3dd44818f521cfa216c0b9022510563df874e87ff0f24165430182aa34520e3c07100de3d520e0c2250a81043607081a90382255408684b30c36071a086c06f00d604340bd810d01c210dc00c800b0dd6073406d869105e20d4430e830b040208142d3410d835203840e089550032002c41984f3021a035c06e84b90c3a071e4eb86c30856277a0e0c07100de006400581a1106607044c78f5512620c040ec81c70fea035c43280b70bb204bc48783851a250c063488357086e006400583e9021a0c9c06e861d0601070625a861b034210dc00c800b07fd06a607084370032002c0e081a10352186c25a83ff8d1e1a442f885f3060203541ff430186ae0c0418582010b4d0ffe30d8472835303840e08357035218bc33083c11e9e13a417383ec835303840e08357034210dc038806f003a0064009800b03521cbc1ff82f10c3a17641808f550616035c10084af03b2169c20883eb07d21a3416d824106620efc2f78541118e1b0437643ff8032002c0d080dd076613cc08641a9838206840708019001606a42bb830101ba06841d981db02190ece41b86c1107d0c0630c835705e2081418541a98a8e03840e0835703420064005849107661b0441f899b138a0c040ec88bb07f606a406e82f10c3a0c2c12583ea835301bc03585d903520f4e6918c1d028e3452180c99b0c0220fc312807100de006400580d7100217641a680b7123618fc17587a50dce1cf418083851eaa24f21d9c1a1086e10d4038806d0032002c1ff817f082a16ec37883d301ae176421684ad09c61ba42408987133625941d989828dd310dc2dd81a11056207c41f83b3104d120624084f30dd1120605b80bb0fb910b600c800b01ae01bc03689e7132620dc3fc84810e8a02dc68e8cd50326357220ac00b034201bc03680190aea264c4de883712ee0fec20a80d70ff2120405b8d451a2a064c668441593ce05fc21a806f00d612bc0ec89a909c613346c88c99028e37521ffc06f00da0ffc2ba8869038e0efc0ce819b01d612021ffc00b034210dc038806d003216ec1e986f101ae176421688f11002246c4cd89c513a616cc05c83ff082910b60d0801900161bc406b85d900261d1420a84130af212b43a383b3120e26d44c387ef017210b23a3c0190016035c3f588271306316405b8d4a8e8b16d42d888e28de312e42bc44158342006400580d70bb2006400580d700de01ac47d8965103e21543f180b9038e2efa1d9c01d002611dc20a800b034200642bc84b901ae176437884010b620eca378c8e31216262c3f985b501720ffe1fd8d4a87a70b6c16643b380de01ac6558e971b3e353c1fd814d104507061e980e1086e007400981c10766214478389610d8225642ba84b3095a15dc4a0841112a216ec4a28949129a10042d883fb1d2d0ece0e083d301c210dc21a807100da007400d8019002605fc1ff89590aea12cc2568577128210444a8894512920ecc4a6840112c2138c1fd84cd1d210ffe0e083d301c21b044b0866107fe111e30d868e87ff19842a38491128a0ffc4a480e7088e132c1bc8341179623da2e6c5150bf1111e4a283ff1292112400e8019086a115430086350c4a151c037806b092217343a285730c3a25344a084bb11ee0fec1a0863f0f4a1b9c3b88465016602ec0e4881a87ff1804330862f0c4a151c24884af09b225043ef86b3109617341a6832f0a6a15cc31f848f129a1e9422383fb0dce1dc423280b310f907061e980e10032002c248872f12b2189436089610c5e19847838851085617942fd861b0c3a18644a288f7129a0d042ae863f0f461bc43bb81c10d661734196854107fe1d1c4a484af12821f7c06d83fb0172351a3a3c0e7089211fa0e0c4cb09b207044a4473b846a044a397c62d0e5d0f4e07086cd07a61cea240c06f00d613a45bc878e87a718bc1e9872f0cc220bc112848109d21acc1e688690d1e25dc037806d0c3618644c989bd0abe0fec6c98cff03263aba240c82f12ee047c49a86610c5e007400c801300163d9443488811e921044359884b094e12bc24083270a72264c3fc85f9035a187448980db01721d1a440c06f0f2e26f42af86eb106e06ac0978d68905f173427484d909ba1bb2397c35f0e5d1bb6009841300de01b44bb89cd135221a42a984011bbe36740c18d0287a71984317843500de) (ReplayFast.packedGroup 6 0x923dcc52d08111ede055813a8f6314d42de47a1807e01f2346c68d0d091e7612880688e8b064c3a2800700f91e2e29a841286f312541bc411980660462359c6290d651b960a686e488e3188c238469f8c523bb2297c6290a5d18ae3158f088c7b189431e46418c4a190231dc6250c7518fe312863e88ff18ac23f46278c4e1a7a350c6270d411a6e313869a8d3b189c34e47858a963be217ec2eb05f90bfe17582fe86070bac181476387523bba3abc2f310851cc63b187308e2b1d8c38a47058eae1c123bdc7850ef51dce3c287728f131e743c547818f721eda3bec7b90f111d463dc87508e6f1efc39b47558f021d523b4c7a10ed11d363d8877c86371d3418d474b8e960c6a3f9c06f00da06723d4c62d0fe511461db87a8838318c40e040f388a203ca167c62f059d1ce61af8738924b15c449247978c621e5a4a2c62f1e9d24a61a58ab4923718b479c49138c5a3cd2487c62d1e85242e3168f3a84bb18c412e413d80de04f209cc06f027104fe037813e828301bc0a0427380e209ca137c07104dd103e1f8840e811301b404446af8c5e1aba1bbc2f306ed1ade31786b68d6318bc358437385e60dca13ac07104e909c60388270827701bc09d445587e6115203cc06b00f1195631686548ca318b4328464f8c5a193a35ac62f0d6902c617b80b08ca718b432945418c621502481c6311df9151631885448a7b18c429e453f8c6214fa208c3f1082114061fa850083d70bd40f548ff8c663bc2243c633090d123e319848e891318cc244448d8c661232086c6b9021920be1d6882e81c31ae407044ab89563d4a47dc2951eb11e562bb8f368eff1e543bf426b80de007c135813e91ef0a347ab48ed8076084a022c045008e0ce2474c0290206016210cc0710b1e0b0413842118432003c10848e58c321a4a0cbc1970671238e38e81b28f67094c19c47198f661c62164c2c910f923462c0857f09f61512463c8bf188e30c40a58c8c917f22fc0a381611b0922fe6e481551ac11be63d986f89177080c12c489f9ce219e473c489385e63c0a335c66b06150dd617983c506e922260828058910b22140af814902c630e2442c88502d6055c6154885989e054c6b3488185e60dd2245c633091521f62c785be90e303ac1e4819a90db00541094709893a29ea02fc7b30e11017602f800100b921a60758f4a8ee3078c10a47178e2e1ec438e47238eae1c8a2c5c58d0b1617e2386c70d0ee1219635485be90a301ac01c829300f1210e333837290030fd42fc47fd8b1e10e23fac105036d1f7e0f1820e8f7b0d641f2472186ae0f9a38dc7950e410f8e3ca871a87bf0f7c1f183388f770bdc17a80248233094c08c80688f5b162421c46b3843e3bb21b8c35d025103ce0798488861b18bc1e38884861718bc35941fb85e60c341858371007607ec05580248f53196c31386bd0b6a1a723b2c2f101920d4c18646f180de01c417986f08ec324e436489348e8f2ea43a3895d0d7625823a3c6c30d9227aa294c2af0a511cb603e86fd80b21bd637e87b10de51bc61e283708caf1e8437a43b38c5a195a0d4c1a9102e0e2c40541a9871a0e8445541a18352069c37881a10dbe1b9c086887d0f520fb43a4883307820eca378c6f1034e06a4387c4eb07d51bc637881a700de01b40ce870e8e231cb43de41a9834e1c443d3806f00da06740d486f10e8e13ac27286e70ec21d243b289df0d86275a3b2c6c50f591d867af89da8e9318b478d4747834e1c443d3806f00da06740d486f112ba25843a487df01d6066c19884eb09ca1b9c3a381268e93069c38886ed11a201bc036819d09b625240d484370b7e250424d84e50ec11bb6037807100da1bb2388c1a90de2069c21a806f00d61eec373871112ba21444b0876509c618cc3d4881b02ea1d1e086806b00da02944aa86c112b21fcc3a347118dce1bc421a8711035a1d9427186330e9227ac400810d0fe6277c3d6c6cd13cd1d2631986c30d8a13943fa89db0fe6275a388c8710d8a21920d4c6f103521d24368871112b91d260d38f6503521bc43d687490e231c443fe474983521eb40d3884300d601b405286e70c5e043443687491e3a21a2436c6e7021a069c037806b035a06ac3fa87cb0d9a05d43fc87478e8e2de23d6c1a90dce1bc44ae87df10a2250408687651112136424d89488353069c7b286f103521b44275870f8eca21b20d4c1a71eca18bc37886e7035221b4387876513c6139426c83610ca622244d6861512f6124c4cb41a98dce069c7b2862f021a1fcc0d4874910d106a60d481ab0eca222426c88810f5a26a2440c1a700de01ac440883702ea25dc065849313252206366849912e506a60d38f650c5e1bc4037806b12ba21444aa86d10eca1b9c0d484d90fe622244a48959092a1ea44a2881b019605d23f9c3611e351d86038806d1c3e33bc1588e5e8de3220437887650fe61b9c3b08675034e01bc03584e50f52206c0ba8889128225547af84d91292126c24987df01962512444c06f00da33bc0c18d7a91031fcc0d383ea90fb0d5c1ac81a7108701ac005801300da01a405246f18fe61b9c3788761034e214443286bd0d8e21c443483c106b60fb23f9c6f10f77069c037806b09d61d943dd87a980de01ac3f98c2f02c235f21b5c2ed06d51bc60d3806f00da067427581a71eca1d8433a86e70de2)) (q (ReplayFast.packedGroup 6 0x6f462641c9839233d46708155037a37820e4ccf519c203ac0e480c900de01b40de819d0336378c1e683bf107620fc40d86bf09d637a267acce101d6069c1a98129034302840d04ce183920324035806d19c2371c67a8c110306200c0a58cae99eb371c0eb8ce1039203240368d7b028e341c4018c1f09d634146868f69107619f467a4f698392032403681c7102e0d9467a4dc783ae33840358c4d1b8e05546f04dc783ae33840e480c900da200c60f84eb1bc237a46f1883b0cfa371a6f1c0711b6e072406481c7102e0d946e34ce180de01ac6708c3699df0f0c78b4ce1888636820e4c1d7175e07241a98127024a03ac67080a119dd35ee038806d1b6e341c6744cef80da33bc6df8d07828e060c4014ce180de02846bd4c1f983e33840c28d06983f064c0c18de2839301ac0378c3700e231b460f835316f6322c2f18365029e0ddc0e488169963064c6584f6787e20fcc78747058d9e1d22267c705099d3d8e64e8f6188863aa23d0cc230f413d7e1ae825486db0ccc12a430986a60c22137c36d04dd3d7630b8764923712e448d4f599c5e327413f8e7690db00244364ba3806a2e8a7a9c04908253d3e27d853c8e0b1e0c382807c9e971c0c3bf84d080b70104210805b12ba1ee2796c51f0a2e17e24b2c29512c9346e28d829f1e5127260218f110ece272403f476d9e5a010c68d876c88130104204462b83c609ba253c4a709110c5628d85ac815f02bc22a410f81ce18aa083c10f062a041a34dc65b0d353d261a0863c978b01345e24c6785ce1c8202cc041083601623b8c2390c7f1f4c31f42ab854e1dc41554ae38892118a500cc67140202dc05a8ae2940328044f84a0587e210e2500ca010176281279dc35907d13c3e077848a9d870cbc18f8128935b01044d64015801200526fcc235060531ce17283ea98cf27c453080b914f1318e0c987a095c3128c300863c95ab186c3454acd89721ea251ec4dd079a1ad21cdc4130915011e0f0842f086a00d40238024872b0e541cd838915c128e65668acf14720dec51e4acf959a0dfc1c28ace957f0a2c56a4abb9e762afc2a88aba95a70a6c7574acd94762b341c88ad298af09fc5c78e2295af2b045c78c770502319a560cac119052b4614482831be90a1e568828715aa318c13c8c7295ab09fc1428df8850f2b4414382810516315a568cec315ae2b441bd8ad49d873b0c5698387159d3b0e1c08393159930067508ec3083630025c7c283171d38060738378861f033c18740ed884a107c74940e981da03a401246fd807e1bf403f47459e1e3c443a246f98df201d2187c623061d2b0672282851c01020e021808295732b0455c4d138c06344a7a1cd2d0f311ed620a87b49e7715ac2aa8afc958f154c2b4856d158d3ce6318862f0b753cde0268412958710bc21a832b00a21eea560cac11e6e15b42af8ac29e6f2b045648567160d2b062b4856f0ac62b0255ccab91e6e2bdc2b28afe9e6f15842b58af895732af455f855d15711ff602484108d6301c43fe436f86da0dbc3584d9b827e366c09d4f358d321342796c479080f010c2034f278b1209ca706c43b1c191c1e07f8145014e02f43838f1119a92166181885902153c8e2ff86389e4301542b784a509c13c7e330894589b225125cdcb9b07b1198e331866508713c760de808703453c6e1db869c9e3301243c54f138cc21b443454f098c0618fa781c65f06d522061dd88809dfb074c1f44ef98cb61a72778c607068a0e4c2164eef875a0f5a776c61d0ec90dd609a83749d5f160c2d44e5f8cc20c2a70fc66704e5367e14c807899e733cc3db4d9b878a1d5a6b9c4330b4d358631d8d5b07a906560b681950f6d278e2d685a70cc6278a6aec2891c4d353e7888f309a8b13040d141ff83fe10e2693c5830b7d34663108d18818b009406282169a3b12fc2c984389a371c145d44d19841237ca68ac10519a1343e0248d0e9a270d0431d41318dfe1c640984d0f87e23d22679c3c5027d335e7908262977f1e043414955856225525a0c029007e2d043798f11177d33560c187a099a300fc61747b381ee1232122c2450f65333e1a98b7a999b0fec4a74cab815604fa0ffc13f0cde0dca0ccc1ff0049065e0cc8196990b0f1c33683728e2f060c098871703610f8e0c183e30261005600a8214911310944444c5987e23cb2617c18b175230ae0d88c238e361c0a601c6f31e222ea25e0c03317812f160278338977f060c03e4ba9831601f25d1c1e3051a084a5c8c58300de3c7a0f4c1e90a012d16082803f00b12d0607f8058964b0a7c55ac03900f127ae30b83550ca5279e06a862301ad278e2c285f893bf035406b86231be5276e310831093a707a429249cd841e084c28f8b7a93931024156852b0b7926c613d8262935b11e4203426383be098a4d2c01901ad266e2b18a30932f160c3d848ed803e084a374c8ed16f5037e20486e91e29036606f800d01b1264e2d08438931f130c2fc47918f221df4287498b8b063c4a4c1c6890bf1137e22784df091125fe1e3866d0d6d173628c85cc92f71b3c347479385623c8a3a5c7930e9525ce28d85a692cb078c1394961878622023b5c4cf0efe1daa4aec7670de5256607880f500490f8e1f1870300f92556793808292a314d4207494982da1eda131c2b104c51d6e3a8875a908711dc20547bf83c2) (ReplayFast.packedGroup 6 0xb2a097c935025e25340d782fd116a006c0058071061e0b9c16f82131372237c4668261108d0c3e49a812f129a06bc17e88b500d6006c005807115ae084c32a8b2885fb01ac03882fc835f04bc4a6893500d601c40d782fd85ca0a9a0d7c12f129a24d400d800b042e22d4035807115ae212416f88de825f24d435c806f00d60ea43a888b506fa0c3c483833b06d21fbc0d781a703a207141eb882b10c202d409782fd186106be37581af035a20ac43084eb1a190da600d800b0ea20c3c10b8907116a24d435c806b00e2075c35a86eb10c206ac41583690baa229c446806716523cf409282dd133e032c46f896d130e09842498c6c8bab01bc035806d0fb50da6037806d06d217541418d710306339a2eac06f00e201b467281831ad90da6037807100da0a2413d8ceb030635da17ec759082a1d74240811305fa175413d83688dd722d403887d70ea51ad619d837d075201bc03687f30f4e132c3b0884f01d6237c0298067024e066c44680b3079a1d8c10e883f13890c3e3a888b506fa0ea435c830f111a0d0c1ea8759082a1e3c1be83a90d721ad449e8861025e20ac0e886ea927b07147b287f318be271235acf03127a0daa187c6b5031a25b418787ef094a128424d89bd130e267c30b87c9889611aa187c351031a019c18781d7130e3cf4249899e8d6b1d44005801b042619543e488b506fa0ea435c89b907aa1d6420a878f16520b7446f86b51e1624f64e2865d127919561a8818d04a2019c4b687ef094a19544de4b2980d601b427a80a48f9301ac0368347068a26f43f7861700ce148c12581d701491d464dc893500d601c43a88b290f921d7439582a9054e07b40d082e305b2223446f8343043a303411c89bd0a8e35ea32ac6170ca930462fe856b0c753036035807105520a9c0f682e305b2223446f856b043a08e2594c381127b1b444e047c987521ae403580710f911d463a8893c8f931f241534b278c12044a3e4c2e307aa0d0c44647518d72271459387c9177a1f043a88b29034e0ea41bf8c0c926b10dc2d289350db626f2606cf0307ae04bc1a28861037a1fba593c65f075201c403686b50d3a237c2d782d9059924d60378071086e16947aa892b0b4e26e435c8935129a24f45938b2983a220aa593c93d034e0ea41a3806f00d60dfc1eb875d0eb212046968415164e3614618836b02ce1754089863b120e15ac670888c964f04bc0e28860927b01bc035817910560dfc4634935886e1b7c2d249319256047c4e2491f80de01c478b8377063e178c32a48f18c060bfa466c34f115718746f948a38dba0d6c3a4431186f6241c30e8cf5137a0dec1bf8907105606341888eed01a221e63f784a3130d213e3d3884e8ea701ac00d800b042e1d4c6214871872624ac0e389c08ea7006c0058071116a085c3a9484f81d604a2424c90700d6006c0058071116a085c13083831bea357463448479382166c1c58e2682e703240b9483f8eba1d64240872b0f1e044c11e8f690c06151c35c83b313791f6e606818318591f5e3eb828904f636ea3ebc06b00e2311413e8c548ec301bc03688708ea736cc1418db08e8f180c7a447358492084a35ac5b50d8a197c78d46a980de01c4677462787961ad2294c65b0c4d0a9603580710e6a0a9445a43a399ee064c7444265878616fa0d0c06b0036002c0388217042a0b8c15341918eb21e3c34e418d80d601c46f48c6d00de30dc41f836518fa063465c89eb0322068408f81c70e8d068648f89350ec21b0c30e842b1279064603580711bd231b40378c37107e0d9443c8b9d05ca22aa0c6c06b1bd201c4636806f186e20fc1b28529028621e40368c1105f210dc0c683a30ea6064415682b1196e16fc08f86d9123d06463998264831b1ae40358de918fa01c4636806f186e20fc1b2887900da30445938b290342063435487d705b20eac0c887da8d5320fc03580711bd231b40378c3706ca01b460881830d520b643edc8cd0de22122354c06b00e237a4636806f186e20fc1b2852900da304421b82ad056232dc2df811f0d52343442747d7907e06840358de916522c9c0388c6d00da30440378c3710f20d9435c818d18fa14a421b8c4d05b21f5c1588cb70b7e06e408f86a91962213a3ebc7db0fae0d143e48bbd07b11f5e0378071119a047c1bb86f111e2196442481930c4d063603780710fae22ac1a28f170de20f0c423818d114520fe6f4806b191514a64988879101601ac6f48b29164e01c4636806d182201bc61b81a10f9632d441d8c8b00de01c41b28ce1102e201c08f8b9d1e2e1bc41a4883f10360f0c40186bf101e06360c1818d0a5132d6498806b00de37a461b807118da071c40b83651915317e2658f68926301ac6f4806f186e322c0ab8cae90f301ac6f48c8b086e09dc0358de900e231b47b58cb50b52071c30e85a700de30dc13c836518be24c44b982051966341c43c856b12693dae1408c8a9ed3197c3134da38316368a6f4c43f1bc7110c74d4dc783da08245cd894c8df31bfc01386f89af7185c683410982120f62686c06f00da06e40ce4b9b86862e6c11c4b0d86aa2dea1f7c0d107de2c32683c3550ca9341615885ca99eb0d5430b8df299c310dc035807106a208041548df30c4218742d241c98f1e1c9a0d0c35300de338407581c903ae04a40d08d64839333840358cf50392)))) (q (q (ReplayFast.packedGroup 6 0xa438347b9958e2aea3d3c28b15a11d861948ac28ea70d3c77e475187923c723a0c29b12e50d9e1df8366825f15240974739868223c239ac3411e111ace2a786b28e6716244b245918db62b320f4c59103d103ce31980f28e57184c39c46e98dd20842392c0eb03451bc61de82d085df1884290413385de0bb4099447d88fa16ea375c0350e6902f60388d1c800f001c38f805f01791b9e08081b08d6b0a5c03c46a981860092241c48312a1195601f8ba88bab0fcc40045ab807e300c44443ef87de39e2274c0bb1405133e14f85aa88eb16f42e083cd0b1a13741854195898206521f7c43b1d0d0f5e0c584ce8787112c24343a388421ee21bfc1df12a90d9e0df8f3a867712bc47f431184d20f0c3ab423591e208d468942ff815604e2157c3f1009e1efa152c65d0d0907de037806b0393221446340cf8c46033c66741a181922eba097c2210b661a7a08fc3970b3a1a0a086c5ff0aca04261a5863a81c30d34570406d823e13c408f806d021a270407081091389038608f806d01c204bc1ab83c10342071e0ed83ec8343047c03680e105ce04be08f806d021a27044a686cb1371042635e89b881c7076c1f5406d8dce01bc03580e31b12324403681a7028e05e4415406d825e22d41f7812f116a07dc071806f1b120bfc084892b06ce01b467b829b055e26e417182e5034222341528dc6821301bc0718d8900da33dc08f86f110c2060c1d184e91b99038e09788b503ee047c248806f00e20724100888d062224ac0e38b9d1e2e0ddc37889c1129a0c7c1d385e310c20e641a18b7b105602cc06487ef01c606b40844311825e22d40fb829b05fe01bc0358365067631020fbc12f116a01ac03881f705520c444a6837f120e33d44de83d707df0b6446f43d7825e22d4670888d0696165417f811f092210dc037806d1372169415281c70c8224ac3d583650f36341466e4311825e0b9445a41f7825e22d40fb82e5129907de0fb83a9075e24c20fbc2ff025e22d4035807100da0c444838cf71922381c1548ce1005e077c2ca888d03ee0d0c39283d50e661d7c131879b0b9e26e219dc4451b5d0c460358c9106760f543af879b05fe04bc45a806d05b2237c4dc8cf7056211142e742ff80e201ac63a843f1c650a962a3856b0fce26f20e4c01b0016241c10a837f05c22532097c27700e204bc0358c75086e169c2228e3c825f09dc21b85a700d611d4188812f199609fc745412f8036002c13b82130dce04bc4e081c71256098416e88de825f166c4dc411f886e04bc0e488b5054a0bfc4de83d7111a0b9c16e894d1372169c46f86cd07de0984495811f138a16fc0e385b51382166c77543ef85fe26f415283d7111a0b9c4a689b90d9a10dc0e485a7116a04bc035807118ea38f41458e2887af072445a812f086e01ac03883d707de169c23a8c75051238f223ac27b04fa332a1f7c3d70392002c00d8233042622d409784370b4e0c421ebc1c9086e169c4dc82ff137a0d2c09786cd0d8e15ac360894d1382271478f8f070782198472f899f10c22b5426580e706f2261a17fc1c9116a04bc21b801b001627ac10b89b90b4e0bfc4e088a30c221d244a6835f111a229c18886c51e262712188c06b00e238646fd828318c90bfe21b81c90b4e26e415288b5025e166c18882ff111a0b9c16e8575129a237c4da85bd0d9616cc77542ff8622151c0e488b51372166c09789eb120e18241ce84370b4e006c0058217054a0cf445382ff1c321d0436583b1129a08e416f821d11bd0c460e488b51372166c21b85a70036002c09789eb042e11d4487888d129a229c3658e18854b072421b85a7039201ac00d800b00da0c444a682a5042e084c32a81db01490c460e4812f0036002c18889bd13d6085c152431186221b344dc4311825e1b9a0e4c12f03920f5c4a68311039204bc4f5843700d6006c0058071054e0a8410a835f0e9216921ebc12f03b631ca188c31113790dfe1bd8870862326e436686e6839304bc172894d039227040e3892b07ae0dec1bf8311120e20ac14d818d13d618743b283ef10f226f21ebc2e5129a0b6446f83ab05c622341a189b9025e17544de856b0d9a0f541eb875d0b2a1cac60645d583922704172894d05c622341a189b905b2237c097806b0036002c038861113d6193c10a8547055216541eb86c5085627121ebc3ab00e201b41ea8e2919ee1d7c158879b0b950da61a1856b0c061b346b042fd80aa08f20e4c2e5129a0b6446f83ab05c622341a189b9025e10dc03580710cea1b2c2d281c907aa1d746968c11137a27ac0d082a8839310dc33a85a505ca2534171888d068626e416c88df025e0e041c9892b120e047c4f589c5137a11440e48c0c825f01ac0388935025e24ac08f89c505fa071c4e0836905c60b9416c888d129a237c4dc86e30686087422887c30e560aa448f81ed0a8e08e21b4c06b00e20a9a17ec12f125624d4037806b00e222d45ce8f55129a27041cb82fd18ee0c3e5c78e4485fb04bc4958b9d129a22d435488df00de01c47aa89c1072e1bc4417811f138a1ae417e890706760f544dc87590f1e114217ec12f125601bc03883770bc63c5c18f8b9d116a006c00582fd042637ca17ec12f1256071c4e0811f138a24d421b806b00e20b744dc85bf0dc6237c2cd86171a0e16d471d8cc9049609ec70b41af8786) (q (ReplayFast.packedGroup 6 0x169c2d4851f0a2e2b8433385d50bf2130c21c49138876390a06fc04301bd193e32789130c22169266dc20113511d6e785875b07a9307e27d85248e2317fc2ae863a8d4316d436083b70c761c4435046af951a127c54b46698cd21aba159cf4105652efe60f8d651b46336a301c6031a262efc3d24ce18ce220ba66ece2d06ca364a667ce031ade0d946fb47b389b61eca665c5f50bde131a5f3cd6306ca36d2561c5e317cd13fe01181eb0bea17bc27f8ac29973062c0c18dac8f6b1ed431d4cb58aea0702659c5b10f892f9e2f78526881b16bc48140ed93723a7c0768be681f303cc012840d01f21232658c5b50f8b1a742e884fd8f361f12114c22909fa07aa634c56718b707cc62a4b119e2e0dcc05584c503fd2ba6196831f04a9298e5748e5493e716fc2dd822d0a8113a64f980b709d127ce4f980b914c52ba621d8e688f6b3d0c2e846838cba1a0c3da836a8be317bc2f8848f066615124d4c351115525de0ed83e492d326a44bb849d12d126a6252849b13511cee301873b1a252b961ea8d5b1a2509f65338ae516222ba2123c501048e316c13e8c6898af142c62a4ae782c2056469d430f98ae0c3a533c69715cd0d161a28a66920f00ec48341e58a2e0792655c0ab19e50c0e307830289531854254431585360c52383c34b0e0d1d46075875083ff01bc0ff40c580760312654c669087114062808e76994703fc4d640df8b7e16ec156852b01bd140621d8e8283cb079429c850093930a7c2d347b18b7611f4335464d9e7e111a161c41b139101363c585350f62013416e864d0585324673f843b1ce5171e7288e4f0b8e3952203c193080d31f668084191a1131de6bc8e4d032633b263acc75192e116c60e4c7588ba11646104b1396222b94575cb1116252b9e5758ae516222b9a575c6c10d8a1af45754b138d962c4a588c6cd0d862c42573c6c10d762b9a588c6c9162131b67248e5b08be34ca632c15d185d26b60c5872c92bb107c02089ad12ba23a262fc4c100de281262ace0d1c2931361c38234988b009c03a476b845213f42a0440788f21dac2034c43897227aa620c35b0c261b8432948a78d92229a533c1ad1ddd0c0e19f80b9060528e671f82851bf917b62f085ec8bef17dc2f4846a872b28e41ca8a6714be0df45304a67871e0e0c5334c31888639c22c2cc8d1836054461845018b0a140261bc4d508710f8e01f818307c6000c3964c2d8072367a608c6150ca530361e083bb0ce5084614d824b0a360842601c5350afd0bd617a82f31e4d213e193832b05e60bdc09c8d45109d2d8e6a786f6900305fc4004b3585e60bdc0bf818303162cd46018b6298170bd417982911e4d300e260814094ff29fc1c38a6697ff035c1a980dc97170c845c54bfd8e3a06c25fdc6210bf111be0ae8c9684bb09747a7846f04250e8e0a38d8e846f01041d1405b805608dc02d4bf9888a2fd62208c9697e70d2c11c4bef887632ba5efc4411a850a261448c5d050637da144c28904fa31aa5e4c44519292f1e45481f3116d2f16077848c97870a2c1448e0297472e8c5d7c28504fe37da5d1ce0304f638925d0cba11952108c6514ba18832105c65947db87ea10c43ed4b8f887633024efc0eb13bd1bbe2f386ee9653302c0a9816b1a2d2bfe3f988ab0b592afe76f84171d9d1e9e2f58ba0848f1e9c1234abd8f722bfc57d855915790ce630f846b0bea149215ecd45027d091e55f8e2704f63812120c24704820ce2137c2bd04dd2b8670f882e95ab184434745ed8bda11aa568c1931e690b161e085be85870b0c1624acf8c6218b42bf491f85e20bd410742c5858a0ce243ec2f1123d0b06160887c959b050c09f4ac78db627aa561c4c708712aee55d842708322f0a55dcbc7083638d23b8c34b0ee1280e212841717f125364a6842508363afa49ec93d084a106c75e49c5865a15124e0cbdf083639ea4dec9bd0846106475e49bd9daa105c76449b9937226f4211841917dd26f64dc8bff082e2fd24dcc427084a106c76049b58a6a254479b85bb08fa12242f8830a933f09245d1498f82ca3a020d2c1a51aa91cb601f872c930f05940b58d58860b0c145e249738c2a12dc291496d907e05024b2c9610c3216024b0c5810afe13ec293494d97fa105c5f9493d97f6105c5f849358c921602284cedf0a12384a3cec11b0f3924c6320892b8e221a722c9c59304e1247e1a78338921f02b4235464d8c9a15fa483c469060e036a47fc48b09c523c6111825691db187c23548df8a6616ea463c44b091522fe3378376916b05bc655479189f21e44297479d806a1e72453c393046922363e9863a815300cc08880a901ad0f161b1826681e303c41e2480189822002444c3bf07c90f161e28137033d22160b782fe83670f440d946e58dca22140ac81671acd22163728bc91a2d06661068198801b0034476487980e6221445f487182fa20040bc486190c205ac0b38d2090c337240b28d24895312a43e448598b120a442d344a78896129a427c2f705e604fa424c69709a1211e0f1882e907f13144c7482f84e62584138401f803e04e2415c0110046083a400c0ab02811fce3108df28fdf178c2f785248fb7169c29286190b511f5e19f885887c7052c1f1471782961c5a08fc605023d0e561ca8ace8f7f00b44444235868208d2383c6c7182103b621480ec8053) (ReplayFast.packedGroup 6 0x290c0f4899f15310f6e1f08a49148229142cb83da87c307c45178a290b320f6e1fd8eb486cf289c54181f1147d0c1e75382af8886326a120c133060e0d4c0ea80a1024504ce0ea8132836f364c73a8153193504ce05081328273146c2c0413382720b9c79d83bd07820d9c1a98b7b1be607b43b2825d0096033c0948491026606dc1ed82410b02082428d8691095e0f8415783ef0bd62a945198aa9143a2a3c548834b01ce13341bc45eb8cf60e2c5388a4d0bd6289233dca21146e291c2f5c21d04610abe15785eb0cf60e2c52286bd149519ee2808679087e32321f0c69107c217ac337c66f113e1402337c67d0cf63aa22f5caa1154a1b0455443e18d220fbc7568ebb16223282159c27f051638ba120c353097204a20f0ccbb087e3a920dbc3530eca30b46f9413386a61d946f98c2d026506060c08dcb1b0e052c74041818bd635a40ab8dec82670d4c32882e71e760ef41e083a700962dec3b2836705fe37cc12e80fd07b6078415783cf05ca18ac0998da71d020d9471b413384820abc0db871f0e3204cc2218c3c826704cc0c08a5907c2291a0c0c6250cde28bc5228a57143208741a5826103060604159466f8d82292c52e83e18886098463842af94de29c43608a74848335a46dc8c531b960d9433741e19dce110c66341398eca0d4c6f9825d05e20f7409c824b03c2090209cc3530eca37cc12e8139159e07865b9844108862dd45928b2e8273024c15783531be60bc41f081e107ba2dec06187650096033c0cd81390d2a046c03082e505be1aa43158f671042203440c8811100a20944148261092636dc6ba818319d11a561a984f1025119be13f8a3a855f0d4c5bd80c30eca012c15745eb82c605246d3425d8a8e097425c8d7a857f2a2c534838b147d09761a982e704ba2dec3108ab8855f027404983db0272072212ec2bf060e097417385470abe2ee455c425d85ca0d4c12e8b7b0bb218842d6425d83aa0b9c0648ab9055e09742afc55f157a1ee42ab856f15890abe0fb85e084bb0afc28b80cd060e030c16f8547019e0bc412e8455055e14fa2f0c8371136201a22ac53b0b06164c2df425d8c62145c16f82e503aa09743cb8583065a3cec43284f11e022f1402384550bf21a8c2df42bb8bc20aea0cdc3bf033506a60d488c312720e2441d45e18bc2155c2b78a2c8bc3289c2ac8a848b2718bc1e0887c8333275c4ec81988abf2af43dc8b090ab62b220cdc13903350f6e1df83db05fe072215dca891462156c54e41e78f0a0aec57e855d15f5065628181e703290596643828118d504760b2811d182a055c610411d829e04720b2c165165113865138565151102c65bd85e70161136e0b28d42857f0d4c67a87f305ce2ae215ec2bd057e2c0c2b48b04857f155c2a98b06857b2be457a855115ed0aee2af8563161104e615e813883d32a64536838b1485079e2b2855d1129065644c89d90ac226fa046c3530109012e1dd8353009602160ea83e480970eec1a980851be6178443e85e306e6079c15d888106122e74178804b011a06540948045057d023643e81e703aa03241a982f10252011404686a9034610bc3db404b87760d4c0428df30bc221f42f1837303ce0aec4408309173a045c26d81e9019210c421986a90096068c3db44db87760214184811709ce3cea15fc6a9086207a61728270826f10f465f40f18876326a042c3bb173a0d4c17881d51e760f942c981e9010a0dcc2f587a7026e005c02280f109ce21a2118cbf30bfa136a0dfc43f1d4d04de58e8b9d06a60eec04283730f4e07541f2859303d23c5c09b85e316f60334157821b05e217ac120866f0bde32143ab86950d5208c42df8cf306a60f9461682f104823cec35c81ed019e16fc29e86e905ca06fc0d1808d10d2124415f8999113a27943008bf309b71f4c31c42bf857e2c7c41c42bf8bfa18e43d187ab0f1e0ec45f98875112a114445041bf8996139c26d812900a60afc0df8b1f0bfa1a84596888712ce12642704b2d899212546578e7d02be378258fc99513d223044ec88eb099216d41d08e848d4326cc46e888b134e0d2c35046e987ca09042b882e50dd12c761a983bb03aa0b7c1f241bf933226bc44e89e50c0206fa4cfc59b0a010afe4148809104a20f441c8607037f1254270408586a60eec0ea83e50d2a0a340df859303d22e744cf81a3057e23dc04284310d51267e1dd81d51e760d4c34a83e5051a06fc5ce84e70252267c16f88f6933f10c403086a88b270d4c3b280c90bc61884091899f06e507a658e835307761a545ce859306e63c5c2f181e916f5164e58e8353077607541f28695173a0a3415d81bf0b2607a44404b1d86a60eec0ea83e510fa1e9c2f0888106e62dec3b287b7051a10cc16f8f5696230a2c33f8a48866b0cd458e8b2d02c62c7a19ac33516ae057c59e433582c205ac59c41e9866a0c1c17887b7085e19c42618cf70d522c442fc8209045e07a267bc42f08661aa4588822b1ead33ce2a3853c8f2310f473246eb8b661e420dfc35316f6048c31086ea81e30eec34a81bf034603c41f2804b011a009401d81228d2b07840f1869499df06643f94bfd887e39ba354c0cd0d510db61ae870b00ce0db23adc3ab0eb51d160c1874517f9244e4898e3e800f062c61780070dcd33ae20b876c99cf0a7c1094ce580e2162414a873303c6))) (q (q (ReplayFast.packedGroup 6 0x2b5a3a5c33f0e951ede21e8bf8829b05340b381a08f4f0c8c18f81a28f4302ec0894785892a2b8a3b8c31f064606ec09a819e8e770d3c1ab82148e3f0d0439d47198d0e1a242ea471799be10ec671470b8ae216ea37ac52d12a51ba621885a88dcb18745bd469f865a0c7c12d44fd844216dc34f44618a621e0427e84608d9f12cc56346b58b06193a357cbfd013a322a354c43b1cf904e656381388d432b842d4469582de11ba12ac34307a904c61ab822304a9029e6318193014e04c2342c4bd0871189e2278f2c8a772b6c3138b00809f013c29d84128cd31bd403f462b9ac610ec6b3462587761b7c1f442b98d9e397a0d5c1ab1ddd066e300849503360ae431e45f586b619422f5c35b0dc214fa2eec3c10cd504f61f48713077604f225bc449017211921b0c61506c212dc32945ad86ba0db4033870b03da0ccc11a854704b5164e0e8807702f9161626683b9033614a43bd87c683f30d840fc45678c2e2c322b1c135010e067229fc6150966194a085c0e5092e042a225c0e5089202e423f88d902150e6e225839a89fb177434244e18cd2212c2d4446f806e1ad222ac5470b5e1ae42e2869910962c0458585570ab62c3c3a78aca886f028c15d44098b4a0a6c29243df883610221d1c0a70e2d0cee15d809d087e10ec595430f88862d7a184c6d10b490afe3d081b0857b299c5898aee85772d1c21d8b4c84bb2b6456f86c315b9095e4d88f0d0f2507e625c865283d707ac5188a890ada2a7a0f5c1eb144e15a451741eb8ade15ac54341e98ce617520f3c32d04ad07664b0812a839716a4293418f877a0b7c1f641878c42149a042c085192d05ce1e0830a82130424624846f183904ce3728133187230840a28c4e82a330cc64b8151183905662218c80826704cc44b8c16826705740a58c14821304246a181591ba504260b081671a4503c621e8e4a819b32fc21e8c968187160478285788163127c5df408d88763122042c3a31ba501960788cbc80c7117c22e8da0809710fc6e9400f86a604cc007832d0109003e0258547001e1b843f3400f8096030c06681730162003c099808d0a8e0d4c12b8f4d00ca018c10281f901ce01b42b18839106e0092036c82d00da0092073c81f10420092046c04b018603340b9800f03d60d4c0738621011a1fca073cab9009502362a3820505761e5c27d853f08aa2ee2025c133011a012a067c5b51e3502360ec86df07d5012e1a981e71a32030c0668173001e02341df83a703d6164c099804b019e07641f586b90dc207a40738a4f1416297452c8a5314ae182c15e8a2302121e8c3c785291df2132c26685af0b62294452a833b0bea160429f40e786a6033c1d38d1903d2039c54d8a8d152a2a5c22881cb0f8634b431c86af1505039e1a980cf074e34640f4860501ce2a7c5378a191546061c15e8a2e830f0bb4312821d069604243d1878f171a14a40c3818f1abd039e1a980cf074e34640f480e704ba29d2073c605074e0d4c176825d154e287c31282bd146a08741a581090f461eac5c683b101ce08f45498053095e04a215ec20100ce2ba2136c067025107a65398aa914b62a3c54c8aa1154a197c2da869d0f8634b4791849f1515079e06180cd02e6003c0f585930266012c0f485031226079c0ec83eb0b5a1ae41368a7314922a8413085991c4618ac560426d84da16746418ac10c560c3a136ca4b148a09762da84510483165c27e85ca83d304cc48980c3019a05cc007804b03d207641a987f3040a04cc1f586e102660fac0f680cf0096003c06180cd02e609040f581cb04ba09b424f82be84db29c4552838b148d09760f3825d154a1614519425d8d7217aa0f3ca4d14b60e2c51b41cb8c02181c5524173839605ca066c13303ce0264066412384ea0a8a066c2f1011a0cc41ef86948193048c06485671335032654b856f1455030e09980cd06a603240e580c283cf07541f5412389c22a0a066c04b011a0efc1a982ff02660754061c0c307d5003e04683bf0266012c1a9814303b20fac00782ff018713c4093406183ce0af2007c1d9028602c40e4806b019a10c403080790012003c061406182660764066843106a60724035808d1a321ba418480610d5209b4091406183b20fac370806115d20972066c353026607641f586df03921a840668d190b4a10da066c143156a0332350c1d90d411ba61a98d19026607641f586e104020972350c43d07b519ee68c85a8886f10dc280816302ae35aa21bc5011bde05246d443db886e0f6c6e981491b1d10de7388d83029637121edc16302ae358a12ecab90b020602046c133011907ae0998353077a0212091c353061237cc35485e503d5030e1a986a9004a0c2401a812281630d4c06180b0819b0c2406680788353057c0a98d62834310fc6c7418d991a10fc7384133826607540fb82df05ca0b9c09981a104ba012c0678353103e208c403880f035222ac0c681ed1e0212441ed8591106d06a6419880b086e06a42d4899f107506362ec811b031a228c31fc49f106d161610e877087b708745f9834b0c0218fa08ec11d07b610fc2c243e19a7a323c0b38e8087b739c4643836782ce34e2120ca4114d60e2c547419b899a043a099c1330c42033c12083090192030c30b861d04ba012c0ea82e705ca160462a836703020bfc049819a86cf16b41b383db152a) (ReplayFast.packedGroup 6 0x8c14882728083321c218874118ba0534217802118d609e402088ad11920d9436286c1186622bc4608d9b02820d6c0e98712808310c43a08c5d03be321c13c80a116fe0fc46498041085e008435f8c9f05b2024c60782b112aa233c0bf8365028230ca35fc2d91a4d15ee51b86c50d9a27a212ec43107ea0fcc1f886670baa173430885a710b20c446358c850eae024c693832d0776303c64f85450562097447385b111e5055605084310e8205341fa83f113620a440aa8c850856168c18886670eae349c2ea832d0c221514171857a88570b8421582e512ad10ae170842b0d7a0b944b1442b85c20b944af42e185c21b1436589ec85c3278435f89dc835301543fb4155835210c43a080a1136205340aa81a705c231cc4ab42e187a230c20d4c4310e8202844d88291029a10bc0d481a71462054c51a82e10d8a1b3441c89e91e0e21c2170c5a3052210c43a08a3b08561874783842f004205044388819103a333c1708806947705341fa83f1146e0b5c1708d270af62e2c2a24a3792c61b044ad4a358b4610c43a0814d19ea18442158a3505b20b941718d27129e258c46988f910fe16d40f98e10946b1b141e8891d138e380c0f982e3114128c6050814d0862169428c82d905ca0b8c517857103f216f451883d10d962f644be889d146701543ff4a31928621fc4a988d30fc216cc02a8bea945f1c5c4af86c712b51c5e36686cb13c906a62188741014226c41488277085e00841f880a31b8a2ed46e781a9145e05e40a0817f01261c5c5b18c4488eb15c416c8475147928be2178021027e2f9c40c41a9885e00840a1813f035105560518a2a82a710bc010814302a6366c73881551b0528b62218e2a82a710bc010814302d6054c6cd8d8e9457110c6e949b1829a10c401183f30b4e16a428c85cd0cce19841398ba3117a23244d886c50d8222bc4608c410aee07e445884f310e61f6402a8bb49363069c218802304e605345158e711c4a380c0b0827b11921b144d84a2b834e10c40118273029a057c1e88baf1363053421788c9101a22bc36088710e260d6c46048b98aaa22e20dfc7db0cc23cb20a8c357031d05360a68151136206fa257c4af1ecd288e4188401105105364d8814d194115862a383f5145622442b0856b136e288c4e746fd804e1bf2515c3f50aa215542a488991446223a514c5510aaa2262513c4310b7a273c16a8a258ad62242511c613045d28861128544943f2ba416545a180ee0e16490881d0b420e1466d88f8943b23e41c38920941733344a340cb819612d423649d79376223c2b589be93630274531499f88b61fa24cdc805035a1f324b0c96106fa0e044624961915e0e2c4af4939927222bc1c188f892730df41bd88a8921f2364456839d127523661c1838711892236218851b1391218601180110a36339a3e3c34b111919964b58f670fc9168640e8921071a257a277ca7f06f60e4c53944e1853616a222ac0d9121e0352032c51b00c9108621d8c94860310ec64f420d88863a92103c44317c506fe21d8cc282a310fc0a6c4431d5900e60a8814d0602350a004c039040e00ec0df8009041a004400586190cc61a3a106c4ef0db60832004c207037e00ec01c80090db613d4106c17d03d600d643087c702be058c0ad8c20801308340df8035007211542708b7f164210840048c9289c306fc01a8039084e106458a80091701115621f820d037e138401a85170a36168430c88d90bb614f4332842117da2f9422a8bea8ccb199474848d9861e0022332c6190bb614f474c84551d2d083633288d9041a00e4274c33b16410836008800b0cc6168421c8207037e2394270820d007600e428b851b00123cb42ed853d09862f8427448d9807600e4610843b1839199621f830f040e06fc47284e1041a00ec01c80110016145c28d85a10012176c29e855f0c9e12cc48d84f30872198c79684430986350c0ba866489d3157c32784b3123613a446c45db845a1e5c2dd41bf8072146c0df4009801600242d085db140906fe0328443037d2396318862d0abd23665788ab70aaa2bca36ec6dd0be91a6e2218c948bb7176c208468d8a8208b47a74665829a13a454044e18da21994330862f0a2e146c2d085a306160c9c2708f2c8ccb004400585a1186d189e196854108f913861e5832d0022002c34284e10c4e15042de462780160024208844f18b1176e31986650c4d159667a80da845f149414d852080930124117854086e3019c1b8450f86861a3443e42d1863e0c8404387a705a2132c2d7869a823f07c42ce86050aca04343d587a50f121e0428785db023d230e6ad884a913710dc19d8b3a83ab0ef416f81d50f79218643087c7182e05a462746938cce1a4a44bc353041d1f1e44b8ae70f8e323244bc861188d2236446823e8e1b1134235410b8892042c38684649113199c5e546eb8c1a0884375413185b604c243ec6cb07a906f61ae81bc90d7168c47248658bfe18ea42fc35705c20f92425c3ab07a920b62b581ef046909b61a783e4837b03ac0de826c901f006400580d490170cfc59347d190be21ac24e87d0900f202440a81f310590f4e1e9814d1892051461947d38eee2222116c5bb045a16fa3e3c15d02c6306a3b5c76b0a820fd401245d78b0616ea289c6870b49144628885d70a2514162828c568f87110472547b98132)) (q (ReplayFast.packedGroup 6 0x245471f8dfd1e0e223c17d89491a61020e0718647029a020c08ac25d012b10c42bb85a48123394c67682b11c39020e0a680410c8e038c0418091022a0bcc64287570cce0cc457485d5012a18442bd8e3f111e255a08ac08313520534020864701c60244008811502a601e40dc8e3f1272223c49041538082053471f85a1038a223a08ac9a9022a38fc010842f028210c42d081531c3a35e42ba83650b7a24bc46789330b66394a0a9ce1d1af20d9449b86cd1265045639781151c7e24e4490838f11e9045645788c10d9a22f2048c2a1055e1cbc37488af118226a436188c9190a22b449c8e3e8107191c020851b0106177c218802300220a7c2678889042d020e32380e3037e01040a6888d100e094428d81ed0b2a10c42d38cdb0122020c47c894f0dd614442ba878d12b6045405281d1070a1ce2041c4310a36169c66d8251085e004401080830282054c2de8575014a07440eb80d5023a20e437cc6cd1069054e71f8e1d19da394c6bc82b106ca233a041c4310a36169c13b824304a20fc40bf889b0b7a391c70e8c7919da2f34729815305621be404140918862146c2d38cdb048607b42ca80170112024444d86eb11e7223c71f46eb92ae23e4469894f0dd6254a44dc3f507e215147838d26911f0f446de48078a3610c42d247db886216f42b985a48e5f10c42bb85a681c701040714721912a21fc365889c8ca322541ab89568c8f06fc0208e4e8c6f0c847a245df98f2110c725455b87ea0fc44db81c1111d0a7625684d9090d06fe14e85470082053421883f507e218dc2ad85c5168e394c0df864f0ca20c841ad86470a8217542dd89530cc21b2c4e841bf829a156c2a3829d07ea0fc42ef825d0af6255437a81c1032a06fc4a746f5939e15744db45df8a8e01040a6855b0b8a394c364829d07ea0fc42ef832106ae150451289ce8d9310c41fa83f10c4d177e02083e68ab7151c14e804107ea0fc44e581c10a820c841968651032a06fc0e38956853b156c2ef85590a56010421886c90aa20a744ad847d0e411b262ad85df13b2155c4ba46378862201a2acca290ab227622efc5470ca218dc1ad89570aaa21fa2adc547029a10c42ef862d0fce193c51386510c6e191c4f1854f0ab61554365888f0b4622722adc8950ab625d22a7c5490a9e22522efc1bf0a9615244ec41bf879e01040a685df037d18de1af8650837f151c1f989d904ba26fc2bd85a3168e2d240df45df879e151c0a683f30c6a1b3431b86c304ba26ec4f085a30c5e19843ed8f2d064e177c5ae45618c5e14b633085d4886f0fac04f8f4685b702e469542af947231e214ec3f11ca614b4723422f8c261492020c041055e0b6c1f883f50a7a10c411785a70b4a0a7421b83070ac226ec2a5854f13b21cbc44a45618a9215842a8872f137d10de2188041055e0b6c11785a7053a16941fa83f10a7a272c4db83070ac2157439789ce85b70fc41fa853d029a0c74193843711362d445ac8b6516d60fa41e886f4845f10c40a68041055e08bc2d487db0d920fcc796895519ca0b6a364c3f107ea14f45ad8b670d922db216dc041029a08bc3ed82db0713008c00887e70e56083a16dc431029a0104157822f0b52199c1f883f50a7a10bc0108155136215ec51a82db13d224fc2a88e751d6e0e241c18cdd0b66210448e814111e60f243a942db8d8228c449b82db05ae23aa51ac9cf0d822752518c6c10b6222642aa8eb69363053402082af045e055421885a90cce0fc41fa853d13b2272c4f089330d86255c16b82df11cd0b5e13085b71c6108be1fa822f0b46184c16b45598ab22252204ceb71c5a0ac467f42d591ce23ac36388ee855f01040a6843107e2102415785db12aa26c2157c04108120b5421885a71d4e0a74157440988623ce41fa83f10fce193c513865106420d7c32385410baa278c2dd86610811278e1fa83f3105614944f1465188621ca432886130b49289e18e85e90ca10b562188a270a5616f42dd8a310aaa15442a489bf05aa2262518ca270a5610c42dd85bd13b2152c2ac89bb112a0b5616a89551d5d289e02083f507e2289c4ec89cb038222542b78974944f010421883f507e2289c0e08541032a08b451888990ada28ba513c4310b76289c75789551e5128c60a686c70ad6223c4aa889c945f25e42b5888293630b5c2d449558cc2334a403cb67100e3ce45b6480787e22d6c31886c98a5a17144e546bf88023a4a33ec57b13c22764361895688eb05345e58cf50cc215ea215c431085e0d6c60683e885af0b9412eca2f13ba2764364895683bf20f441a86c7107106ee2bd89e10d862762020c14d013a06ec02082f105e60c7419385e90be610dc44d8b5107d20f4449088f9070e1a3c4af41bb813a028421887410c5a18bc5918b19167e2d4c79c828516da05541488b4304ae024c5984155919222f436088c0808310c40a68155190e01042d4842b0522321464b84310b520a44635814d0856169421780210cfa277449d8365186604fc0a081bb08ea0f3426e8a2f07d2024c3d3404182aa321c218874118ba0534217802104ba074c635827903be010445e893306ca30cc6cd8141037631241e8895705ae024c69388e7181e0ac464f41df82aa053412e81d318d6325c643842f002200843308bcb088e3c1c0a08c3302ae0d9440c887102f6073406d41d38862) (ReplayFast.packedGroup 6 0x7e42568b8d0ffe03944d741f580820fd467a81f50503184c29341f5839a270c4628041123207d42cf8e0e84f7166413d423b8c2219843454219822e20740a682810476205410c88390c2e045c40e8041029a3c4c42086c5106908ee10c8839008200441f9802105f20a0c3e680d5047620f43088473104a02e45ef8d488477045c40e823b02990a0e10c8839022e20740a68591050320f411dc6cb1069086608b881d0df2053208bc1db022d04f64ec89e10d76277208bc13d07d6045c020843107ea008c1f88c73117a086413888e705ce225411d834f07d20cb41e083bb02e22784499854505ae272a11dc8bd050624440f78e0f1c060a046fb421985be0faa09ec13d039b0104348413d827a0bc40e6862d0c2e10ac2ea41cd827a0d3c1f58041029a10c401182e5031e0734138823a827b0fac08b8041029a04f414285c304320b940e64219804609dc11d8283013a08645e18c9e850b140417281cd0506383c04e828519390a0e125882a82e310c40b2c3bd058904f60b2835b027a0fac08b804108620fd4011801105161914141809d05ca063c1738271041e149c0b8428b86b600440108c110513036c04e817c85070a0c1ad83eb0862008c00883f1013a0b940c782e704e216f410789250512077c462428382ca0d6c31681170082053421582830c8a17545b485c316d50a0e020814d0022008460880db0506375c7548d491d4204044cf42838b863aac7518d4b1bb219e408087fe82cb0fac145813d06b6059213dc1f51c1d077e2cb88b682cb10bc0b283eb013a05e20b2c16f07d21c4c1dd8870827b077c09e81df050610bc010813b07d609ec0b280a110d1077e1f5823f029a0a0c0088021055e03741b081c903bd0abe1f5827b051712e4050812485070fac11f8041029a004401080d504f604f41e9883d102a1f342f588250172350c33c8d48827b0d6c217813c84f70fac11f814d0212077a11fc01105ca01e20f8c4411ca1073646281c391821b1c45e41b789ba0c320b2c0110042035425a80dc822f0fd41f8811705ca18dc2a080410b8e272c39f8835004210bc63981c30276027c04d8f47036e153c2ac89bb0c2617d208bc1cd008210c41fa802307e207c416f8271047e024c051809d02ca21cc45281170a7a22e4204411788620fd41f886c90b7a045c1f4423f917a08ee04e81659eb2059414182b31c4907c602080110b8e1cfc45e807918f239441458e3e839b0b9c21b41bf913a25f44e18c69123106a64dd859d13b905c64158c9d1c5e383c0b8827b10e506560ca89d6822f0c842a040e3886210bc1f9833107820eec33985cc812b110c70540418862045c02085a4810708fc189823a8083045c02081bf1c9e02540418233029a008c00880170cea392c71f80e3129e06a413b8957039a37f410a886105f22f2c63c866102d60abc1d289eb0ace1d543ce86fb188a2f320e6c1ed03e611d447c41a9929e08cc0118011042622bc0f88dfc82e32f1c0f781f11211045e0208b49168e06fc72780950862008c1f9851b0b9a37f40b885a30cce38fc1398e1d04f222bc1f58117116105c602083f11c8e02540b881a90377257c0a683f307e209744ab89250d7a254c4b18401053a252a0d4c041022e0faa0b8c09501c6250a08bc3f11c8e13cc724809f083e2f3204ac095086216940df80411c9e146404a8083046605340088017022e01a45e681530d9606a44ba4153946625f208bc14d012a0f3c0fc825c812b06fc0208e4f0082053404a811705e218745a485d50cc20f3c0dd4117808238fc041823302a60254020814d111e37f472581cd022e34c417d89150d9a244208bc0110042045c06a8171059d07361f98319022a004401080db039a037218cce491c9611b418c8d30812b020c119804100220fcc0108611012a27ac3d4815308d6036c71f8e4b1c9234c46fe831988b60bec48042cf888631e204ac14d008202520a9c0230022146c10a4083808205340a98083012b38fc279888e81070254041861102a600441f980210e9227ac3d4835f0faa21dc1b2846b10f6221c06d837b017234e2041c0830c8e0fd41f882cf06323bfc2bc431982a6038c0dd814c859f054c071814d03760254323804107e618bc33082ce82a7025407186470082053421883f310fe054c39782af0c5e19842d382cf968e17320a9c0e310fe0254323814d07e2255c0a9857b12c60d7c2ba89430e92175c4a985b1095a3a5c200894a82a7038c04a887f19b623e42d1894f0c1a020c0df859507ea0fc477f83cb12a60b3c72f84f90b5e14343c3877d172a1e9429783130632054c4ad835f09ca1d220a9c4cb07e61cd424884d912960de44a381158c3611aa04ac0950c8e05340718114812b038c390814c8107038c0a6808310fe02540a6804101c6020c43f81530c5a184444a86c511422d1c296415390fe22543668898812b227436588948107191c2188023010609d40a9809506cb199c56a4153810610c4011827511f6038c32381bf029a0fd41f9815312b60abc449830d1c360dbc26587db1352186c47c894706823c1c26c88531c02252a157c57b12ad054e32380e3010605340dd8431004609d447d81bf008205341fa83f311260c3470d836f09961f6c4d4861b02a624444ec89751322127c39a8f0709b21e8c43389a71eb6043a0a9c42f0d9a))))) (q (q (q (ReplayFast.packedGroup 6 0x24ac68941df8aee077a1e9c3f507e228821dbc3f10aae3b6474f8ec11bca03b4200840507ae023c63e43b3868237e43a343b187ea17ec2fe86050a4226fa1d2c54b114d0e8611186f0871b008c0088017004226fc484806d0e3e02cc099438b93ca21944e140f7820e0fcc1f880f70916139c247422f9386253c4df88a7121104f605b813d13d9077e21883f5045e184c10185a90a4106a60d488c503be22f20d4c1a90b3616644e1438993ba10c42d488bd025608e40f68911073a08d21c2c3470e210de62d989d486df1ebc5de836086cb0e4c1c088f486c30d0c1d4838110f909062a380b70d720fd41f889030ae216bc4b782410d390d661d4838107a90d261d78cb2845f0fd4117433f876e32c20f4c3c103d101660168058867b161c289431b8c021e1218cc60f0f410c4e1f98684837306e42b14303867e10b217ec06b0f590bbe3628aea858b1b7c34842818d5e390210fc6110db902de33a80b684272b3c46841c38a0a14220ddc1630365064e1fa83f1196902de1098193016e27640a6813d0376041c218802305be0b940e185a904e2166c6428501071624da05bc107029a04f40c981bb078202dc10c85fd0d8e25d41f483f507e20d6432887f71e42087410f82d51dfe272a109c107016e0faa0ddc9e90d8e27820c9c2af020e0d6c31680b7027a010421583e9064e0f042ea86130565041e1408219020e23e44a18219027a258c109894b055e251c02083fb0926253c3958613037621fc0fc833d0fc20154225410b832618aa083c107050103461f980d10215041e09e821912c601041f887e713d6151c24882af0426310c4a3894b0fc2250c1fd844901ca253c3958925037621fc4a9847f0692087c3bc83b105f902de0e881db04320b1415789470c0e04f44b182131296069c020881d0992075c40e89470892004401083f10fc2035c05b84971a9a118c3ba87151286106c0834247885e008409f82d7048e047440642d785ae20341c688ac85af0e841c58818858b076c1404283869e0eec1f441e9886210bc19883bb03d107361f98282827b05340e68697027a0a1636086bd13c9073634b8041029a073415782ef050a0b1448c830318820b5c4e1430380820fc424884ad097226bc4be87ff07f60cfc4e1872b124a227418189d0850b0abc1788284858b053435e82af05de01041f88911058a124425684b9134e25d43fb823b067e1cac492889513960c0e02a840108950b160a682af0d7a07340208c4105890bbe4cc86bd13210bb624984011d890b8620089a085b70abc4b342858c5a10c421780110042310c30b85d50ce60eec3a98284839b08640e6814c8433053410c869705c108f64cc83fb138508660a683cf04ba08644f683f507e60fc416d872b0c26249444e8e1b13a227741a1821f127618a42aa821303f20bb41d489af0ffe03945c6872702a608f216dc2190082270c157899905af0fec4be421984320abc16b814d0d960b1402042d7829a1b2c1fa83f307e21cac309892503f20b844c888950fee272c1098e1b068618a410f89a712661124072849705da0ea418d877b08fe10044ba42c5847625d2159c981138e0fec4ce42af87e61854259846a853b23841fd88da8517218c1fd885a847726ec1fd8990843305341e7825c8217188c239404180821a440854117802200842c886cf01ad042e0a6810b05c2042c08b814d12c607364af86bd12ad042e08b81cd021608644af41cd839a010411d410b839a042c020814d053a0d8414586cb055e3aa426489908517042c0a18011051600840e6829d06c2037448c8999072202ec69c429d853a042c0a1828b0022008406a8041029a1b2c1578d49122202d43fb42af82160e6444f429d8216050c1458011004203543ff8919016a0e4469c428b839a0d54085814300220084621853f050b035c2b341cd822e05340e6825c850712d4238428184ba053211cc3f505dd042e08b804102160864348895e84330534020866e821701040a6866f0215084e1f983f1053907d604e8c9682170104348810b029a045c12e410b843207340fa810b19ea042c008802107e22464140835f04261d3c329857513a225f40fc853f095a1ffc2b28999135e02e42008d3e8427010410989c30022008430a899905061ffc11c8565017235242838d470c8a3504250897c850718544cc83f507e20a0c32284b1038225f44d789d10a9a1afa141c35f07e60fc41d98f0f0aea26bc4be89d10926100474642819232010410989c30c1a0fcc1f8889d03e60a041b0899903f20a0c7878e09135e124c4be42838c8a06fa140c3f30ffe08e4254861508e626bc23580b301ca12440a987d684731ffc00880211332159416d421387ea0a02085c14d07ea00441f98017021608243958613123222741708e1b12760dec0fc815300d22f62085c1ed0046004401089c30216246410a860d06be14fc4cc897d04261ffc06d80b9060612843a18d410ee612b425b89ae842725f41f983f1123612e412585751e1e27444d784011c8d042e4f582010ace3d7444e80b301a20d0c4cc860b0ffe12442568153021626ba0fac1cd0082008c00888c503ea08e44e1821704261f9c12589dd0b32394211cc1ed029a0fd4011801107e60fc41c4872b124a184c2a3889d041e27441708343043e27ac3148e1b047224ec39382ed0752) (q (ReplayFast.packedGroup 6 0x4b447e861d06a222ac08f85f905ba0cc447b8756825b044c4918667130210c41c788b1062221ac2df88d712de0f4c27e8970823f25d44bc80f707ea0fcc30e8351115617e410283370662030c5a7411386f60df447e8cdb116103861d786c107a902d64ba810d01ca25e407b80230022005c010811f0d721b4436c897d128617f41a3863b0f461e943d784150a862ef4089812f01c20c8c18f835106ba23f43f2839310160d1405a885701ce1374225819f124604b432e83a906d504be0118011002e00840e881c501ce215c1cc81aa82270b8c16e88b111ae0e5c42540f787ea0fc42a38551038225c2070c975021a03944bc843107ea0fc4070806701ee07047a68971044615442de88d70b6639b207bc0e112ea04340728979023e1b444be86d9128617f41a386b90a8e18ec3d2854301ee044c3d5879b0ba5044e2ca859b1162080c25b836d11fa02cc1c9811281ef25e42fe83470a8e18ec3d5879b02a225d2070c0e512f225d4086811f0db2250c1a386d112fa17f435c80e112ce03dc2a3863b0f561e6c097815192de165c0ef412f81ca25e44ba810d023e1b444be85fd0db2250c1a386b90a8e18ec3d2878107ea0fcc30f8e1b12460e0421d82a481ef25f42fe897508620fd41f881c112e2154431d87a30f562e543c480f712de187c7a88525040616a207bc3f107ea07044b88597025e3bdc46b81ed11e103863f2894312fa1ae44bc89750862115c07084a30f561e943cd85431de223f40a8896f0b4a165c0ef855d1be23b7c0d684bb01ee215a0efc9750a8e15e41e985af0b95054610287f2823f0534366894305ce076c1ab85b881cb03944c086d5016e047c4be40e5821a064c4b8862906be25d40ef897d0b221b6c3a487290fca053439584ad0a8e1b144b7896b1286039417381db02a2045c1f688d711fa0e9c11084fd05d61d2a0efc10d032625d44b885b10cea02dc35e865b03be1b844b789430b2e18141d78ef90f821e042b3410d92ea220c086897904c225f405b86b90dc21b544a189810cb60ebc1478507057325c42aa8cb2851f04344bc826112fa02dc37089430daa26041d7865b110625d41a186b9051e21f43ac878f08a21a7446b85b1048225c2147c975110609844be810d12f202dc37089430daa260432d83af0c92190c14788fd0c9610c40118011002e00841cb839919ea12c445880e7041201dc4b7857d0b2e09042df88d70b6a10fc664428f868602dc35c83f30c120e4c43e850f0eba1204235811308be259a130c10d12f225d42188023002200842c886db0fca053415782db023e2604362894303b60d6c10f8117031e189447e80db0b7e235c13a8923017216d46978d3704c20b94458411f8c22158418e83270e0a139415c410d910625d401180110c6a15ac168858112de047c4be810d029a1b3436089431302076c1e08f3311fa085462d410d92ea1ae4368810d1302141c3d184cf12e1047e4b789750ad610c433a80b70d8e1c1c2cb85a50f5e2ef429486d91286047c1b08e6b1162248c21f866d078e0dcc1478cc48a5325d44c08507003a25c42d88ee885a30b444ba814d016e1b044be89810633186419d856085a325d444183f307e21ae418c894303b61b7c36c897d13021c1c3d1878f08a2235c16f83bd09e213ac243896b0a52215c16889768a530ee4266852883b30fd40ec8521052615fc165853705990c6635c8883069625d42b5833b063225f43688981075e0da43d78bbd07aa15d438c83ad8c320eb447e84b70d2622c41be89228aeb25d421886311e722b3c5bb85b112e10eb630c837b071e248c45885a30d250da631d86410c02124408a896686330f3c1a5863512ea0fd4011801107e6005c01086750e0e08bc37187a50f5e150c5de8361124619b470d84630c3e23f44b3839306d20c641d680e706ea215a2b3c43b0d0115961f988ec8ac7125425186648ab326544bc83fb137d153e3f283fb0fe115361a383f506f61d8c572875d0a8e10dc24086190a4a07b439c454b85e218742fc453f8c76190430084911e7e2642297c38f115914b6330861112f5144e48a838f1181144649f837d119114361d783a9127d04561f981148a170c9419883e48a1310bc0108667027e0722162c61b0ac1045e36f84310bb2233408b873f0e820b1223ac3f507e611d40ca86310a0e18645c9450787ea0fc400e853c86f3141c1bc89e08a0f16d42db89ca89f30ea41ea44cf972a16c435944b987e6188c23544b78412061a259c46b130912c6218867b0b4912a64a9890d13960e4c43e447f8ba61ed42ca85af15861ada23ac5591122272c2b589ce83e711d40f989110b2e246223ac89d0b2e2252215c597136d00762188011003a005c01083f1045a1dac2dd4409816e1ae41fa83f10856165c4df8909046a151c0e0840888570fd41f8891113b208d42a381c1085511ce4548235118110b6285842c81632764433897501622642036c0230022005c010806d0b2e20d20c3c3f5030d11c61348c8488c70fd41f982f117f5112e26e8770874b22bc1c988a886cb0d9450e422f8c5a18bc371420183da06a410083a50b2e08ba21bc40908562762216c9bf0fe212744d0442b8812272c2a589ba85af10bc01082d7027e14040e4859b10190e964e5895713b226ec1d2891088131bd42a48551137d0a1614283b50cbe) (ReplayFast.packedGroup 6 0x15e205bc0b5021e067c061823b0ab2032c11e80b70d8e1b64505810d068e0864077823a821b08ec21885a50ad21c5c1a381530f5e2ef43d5879b07e210c42d28219035608ec0d4859706b20484086847111c1054e1c583b10c7504862e985d10b6610ac4e840ef867615a431783f507e60fc429e85af0d4603ba065c10f0186156405a823b0ad2067c31783f507e616042bc83d30b5e032c35c86d90d46282c1a3833b01df17e42fd87b481a3153c3f440cb820e03441e082e7038d030e0cf810f016a030c0a680b7020e27744f289c30782076c2b485ff01a2071c0c782e701960b5444e8491096a054c09040d1820e02dc011801106ae0d3c39d8581037d030e05a810f07ea0fc406880c3065a1aac2a2857909e203ba0dec43f1741034627880cb821e10c40cf85a5016a0fc405089b90b020b8c0d48c01082e10945fb40c3816a043c19d862f07e2030c19184f1118e06f421184170386023c1108d0309ea13ac06881a31bbe3b2c065818b0fa108861228580838702d421284170646043c218819f0b4a0fc44dc8bf70b02093c27a8371085a2eea0dec10f033e10c42d280b5018613c41f881bd137230042c0824f01a23bcc0d441bd818613c40088017037a01a406580d0837b043c218819f0b4a02d41198253049a070c2ad84f509d60edc4df40c389e2030c068c6d90d72043c218819f0b4a02d4217801107e600841f884f509d612e42358f3f08da0f0c35b85fb0166279c06885810af214dc033811f037a24f40f6813b112608741b281cb0a0108764f28919135e12641d941cb8cfe1022068c10f0862067c2d280b5085e008c008802107e226f44dc8099011e019c0888195042a068c55f81bf0a0a04ec33f838c81871b6405a833b07e2074406880cb09e213ac1e180ef033e043c05a83f5002e00841f885810af2030c77f80fb026a10ec49e4135886216940118099011e09440ce813504ea0aa40d482870a01067e33086d1088e1b440a6819f021e02d411d86cd0ab106de1fa83f30a95067e08780b506760b1450586d303b605462188c730b4e1a42087c319021d04b61fa83f10a8e15bc2ab8569036e225208fc0671ebd043e05a811f02a2097408383f507e604b40e589dd13ca257c2b48341033e344c1bd83910f461ebc49d883d0e6e3d6c5de866d1c36321423883750c3e097c477886f13320eac24f83d9035a1ffc10e810f095e26ba10ec4cb031625fc2d782b68397054412e810707e60fc40e5895b072613c42758487135615944ca84930501072e08382f907ea0fcc0cf8393073e0d944ab881d1c3615a430f8d13128e1eac3d2879b0a620fcc1f884f109d6121c2c9897f129602cc2d7831b0cfe17220cfc3f109e21aa420b842517b610fc04c8c88825b02d408f8151020e10c42d4819f039614040ef84f50259077e4ec859b1181072e17c839d074904b605a811f02a2067c21885a904ba0be41fa802300220fc4096820f025615fc77f82e9122504b61fa83f1025a151c2ab8569036f07044e5412d886216a428083f51a2608d438f87a503da150c3c081cb0c3e06dc2cd8957025a244c16e88e6836f02cc3048431004622cc181845f0fb20a942d688ad05ba09c4642419f84ba27744f2895f118a0d1c2b4838f105a2b94489889d07560b74477415187821b640ed80b713ba27942b4834102a224ec6398f3b18ce231446c87ff113a129420141518db202dc1fa83f30cda386c18681b7128a187c265886f135e38044cc411f823e02dc36c811f016e18bc05a819f11f2118c33686a312420734097896102a1073631083f507e207320cfc11f03be245408f81df122202d42b4819e83bf02dc31783f507e2118c31086a303be07361048d19039a14920efc62f08c619b405a812f02a20e5c1c088ac839b0c841a88212833f047c05b86b9068e17f431d87ab0f3602d41fa83f31222077c0e6819f06ca386c1e3851d09d611fa0cfc19f05c6244a0efc911086216a4454859b072e14020e6c0b70d720d1c2fe863b07ea073443b82030a4a187c1fb8900839b24443d78bbd0f461cdc1fa83f106c223d4642847104be232c10e83ab056a3bec2d7853d095106ae2788abe833f245405b86b907ea0fc42bf8eff025a232a0a8c0b70c5e118c35186b907ea0fc477f853d0a8e05444ab89d9025a239a0a8c0b70c5e118c35183d307e20fd477f866d02a2234c47588cf10ea0dbc383415187e20fd405b862f08c61a8c29e85470a8a086c1e986a50be21a9c33686590d7205444ad894b10fe17f424c8707069608c43d581ed0f3611fa0a8c0b70d7204b449b889906860d843ad875f11821e6c25b85950ba504b62fe8347118618ea08fc919023e18841fa812d025e082468c852506a215fa097c62108620fd42d481cb0a4208142bf412d8c5e118c08386a30cda24ec1fa83f11dfe15141e983211a320ba44b08912823f0f0436c8e38821b249c1fd892c81df10ec4de40e587ea0fc42d785b1120625c205ac975021a03944bc80b513021b040a680e1068e0d341a089430fca23f436f81cd001e25f44b380ef01d625ac42b84950b0903864bc897513021b040a680f701c2250c17381db0dbe0d5c4be85fd0c761e8c3c7845111ae0ef41f240e192f225d44c086c1029a03dc21883f507e60f3c37183690f461ebc5ca8bbd01c2044c49182f30cce))) (q (q (ReplayFast.packedGroup 6 0x3c00e80ef085e008c00880210dc616a4091812d0262076c047861f065e0efc1dd827101b605040e180b1002205dc03c82d70f72231208cc00f023104b6371835712ed04ae041800f01de02d4128815082471b8c4bb832703d1020e007801d01de1ae406580b7016a10c41fa802300220fcc1f8850701061b8c2d4812f03b614840958f51041e067c1ab83e5065e0efc1dd81c3121e123c48a891d120a2404426891902aa1612041c0ef01960fd430c85210106048619d871881070fd406586190a4a148400e80b50046004400b83f1064a020c47289cd02422dbc5e0841716e1020e1fa80cb0c32149400e80ef016a081436f83f101062dbc20b84f116e1020e1f88419025a2d54289895a801f007407780cb016a10c41fa833b001e16a438c86190106048c29282490379048e077833b003a10c400785a90e320cc4343802301060b741388373016e0b9c19283370c621ae4065842f0e82028c3f98093013a13ac19a81a310e2207440a8839103214342a64083816a0fc44728acf01420482007c33b003a03bc35c80cb016e02d41fa83f307e2066c0a981230c4208e40c38547159e15fc0f685f90cb2003c37182e90cce240c2d78191069606645de873117e6020c18b89630a2209520ccc7af0f3e174429f408386962fcc0418317084a24c20c8c9e912b6230449b850d06fa1a743ee8254801f032c0a981230c420cec1fa83f3016e03bc0cd8239159e17e432c818703da15fc2a386b9016a10c400b802107e20b7c2df85450666086c0078191033227a419f88ea83230fcc1f8834b17e61cc43d786410922129424c848b0fd9054e05b80cb01de066c19d801d0d7202d421883f507e6054c4398899114222543108239159e15fc2fc81910dc6227416f859b0b7e21d42da81aa8323196409688950d72199c43d819105be0cfc43a4191876a21cc1fa83f105d221fc481834706fa16bc0c883d483370fd417386e30c32149c125852082a7008c0088873041e226443b812b025a259444e839d02a5048e00e80ef019602dc2188023002208cc107812b1586259437181db05be0f7413883730246027401a817d048e20f2091c3f107ea08cc065801d00460044107812b0afe02dc21880ef12ca1b8c16f85bf0a8a0ccc293861f0042036c05b80ef0dc6038c0508f0081c713c4077401d81de032c1fa83f3003a18642d185270a42080c567833b0bf2038c2788f3e81c703bc065801d0c320fd42d18521016e038c0cd80a307e2149c101857f08620b642df8545065a0c8410d8333159e0fcc19d85f90cce0a640f684b70d7213c427583f107e6123c2a3842f0022008405080930252068c06d8871024606fc01a850d13362e6a0e1c42f07e60fc427388fe837f06fc443419b816e03bc065801d0b460fd430c85270406066c218852107e20cb410985bf058e0a9c05a84f101320432091c95b128e252c4b1812310a5066e05b80e30196007430c83f50b46148429382030afe2b3c07786b9086210bc00883f3002e0fc408c8069011e075c0e185bf0622076427884eb090e15943a8886b10e2142440e884110722094404880510520d0c0cd41c388620fd401183f307e2240c2a283290bf2199c13a8099054d06fe44c888b11422114091c929033504661f880ef023202d2071c01d0dbe03ba00ec0ef019602dc21880230dc6076c172801d037e217c1018327077a038c1dd8122837f02dc07786e305ca06fc00e81db0a16032c05a84310022005c01083f10afe060403482130b7e05c44bb826d06460c740e180db0b26071c0e681d5059213c4275893d03be2efc22c81551329077e42d8805099221ba0eac431085e0fd41f98f170ce617e42e6851d0545073604387d2838f10bc010813f027609a404383fe838713c42b241bf86420cb44bb418188620fd41f881d50f7a16fc4e2401d816e03bc37182e503b6032c05a8431085e004400b8507003a07340de81bf0abe01a43de83bb03860c9c0f486730c3e06020e1c01d0a0e27a44ec89cf0b6239b20dfc35710be080c0f34181825a1b8c17281db0022005c03487bd065e055472e8021085e1b8c17281db0022005c03487bd077e0eec0a08bc10b2606020dec3f109e226e20c0c5071102060441a88411062206440a85b1050904c61d0808f026106ae1f88ed109e2105c770419f8c4207b428e8507033e04b44ec8553139d067e21885a90d720fc423981ab033e0e2411a859b1231067e0ef89e482ab0fcc1f88491093e1264245898482a72274450887310ee225432d859b0c0505461f8811989e204360868e5708362f42086c417084a2f3a077c0b7029a19f40ed80ef05ce0faa077c0b7029a19f40ed833b019604f430c80b507ea004400b83f101de149429084750b46055441582831e660fac399832f001e01a44e08abb013a09fc03240ef829a19f40ed843107e20fac16f85bf1716084a065c0b7021a03bc04c80a1016a032c05b801709e2045423686e302a2030c08c817112ed05461f881bc82432dbc20d8b1a81df02dc077810d829a04340ed867c81df03bc06580b7016a0fc427a84f1022a26e4371858101860d5c087c17107c903be06580b701460434278811501de1b8a086c14d027a054433e40ef886202dc09e85a5016a0fc417382e5032a16040d481aa819702d41fc80b507ee2622061c58107a6) (ReplayFast.packedGroup 6 0x3c278804080c310042d88e96803b25d400784310c6218bc79c8971130216c45b64017801e010435c843107e60fc408a856508d617dc23684b90bda169430a80b3003a005c74a8be91d42107c4be897912de25d447e855d0e3e3ad41cf8393073a030c4108943011222c200bc061016617ec1fa83f307e206a403481ed00da02d400b832306ae093c24581c1011d02d60f681a9086216941f983f106660cb4121822509160464047c0cb0402023a00bc06103520b8c12d8579002e030a036c061035201a40f680b30bf6003c00883f300420fc44f38f0f011e10240e5806d073e3a3c5f18e9b083e23f2047c00f00821ae40474017835210c42d28017011305c408c4017835201dc03082e3001e01041fa801707e21b8c0e88eff014a02240cb8178811f08744be406985c610c42d28011004209642bc8225023e3bcc4f3406188621694007802300220fc410a8ab90b0231540768eb503e625ba00ec3f308d6185421881150aca169425c800f0046004400b83f1003a01a410a8ab90b023c3c62a8e9f1d6a07cc4df89a1093225ba00ec3f308d6185408a8565097211b42fb80110042019c4f3800f00820fd41f983f1013e028404c84eb090e00740e083d304a6043c1f883f50382094c1e98067001e010400b80210dc63bfc09a86ab01f63c1200ec00f0af20184183400f87e6007408b8107001e13c40968431016e04bc0078193003a045c08386d50b7613ac27a84f1016a048404780d107e204ac11d82b30b623b1476e8de71a16100420283d6825f034405b8431024200742d28117020e0fcc1f880b5001e06f40c986d509e213ac32185bb1802121c235812b047608f415985b10b2e0b8476240d181a212441f9800f025b185423540d1892202dc090801d022e041c1f983f1025a019c06880b50942126c2758140825b02dc090801d022e041c21883f1016a003c11d81930daa04ac2dd82b30b62280a05bc0b7003a045c083800f0c92190c1f9846b003a045c083800f0daa04b405b854702421ae409780b505660a2c11d823d09d6196c19f8751053904be090812f01a2007408b8107001e04b405b864907e204c442d87b3130a126c05a4131892e04c2097c43d016e007408b8107001e192421881210b4a004400b83f1016a01a4600412d825a04fc0974141890e261209fc13f003a045c083800f0daa05fc21e80b70c92190c21881210b4a10bc1f983f108ee138c23580b50566105c2668ecc827f007408b8107001e1b54096817f087a02dc3248643086204842d2842f07e604bc23b84e31db61334235899c825f02dc00e8117020e003c324864307e60fc42758487096504b605b801d022e041c007864902420fcc1f8812d09d6121c0974131803a045c083800f016e19241f983f1026204f6275848682630484097c9a107f602d2096c12d08b211dc22b817f087a02dc00e8117020e003c32484310242169421786d509c63b6c26682b2825b10f405b801d022e041c0078649086204842d280b509263b5a05bc0b50242007408b81070d7200441f9801707e2003c36a84eb037a13c4283848700d2148c4b980b7025e08ec505812b0566196c2b68348825704844c683fb136d0486090812b0aca007408b81070c92003a095c121003a045c083843107e60fc4278800f0ae202d436a84eb0b76121c0958999135e27444ee812d13d904be21885bb07e22254450888711162244096c5b105d904ae090800f0ae2007408b81070daa13ac05a864309e208bc2a386b902560bcc2ea8659025a0fdc4a3898d06922672096c3f307e2121c21885bb132227844d389cb092610042c28ec51d7a219c1bc84c911ce06e441a412b88620484007801d022e041c36a8643045e10bc339833b0ba9048e02183d68243048400e811709e2041a090c011002e0fc405a800f1372184c291890b00d104660e7801105ca01dc42f82aa822f003c08b81db07820d6c36b83e8822f007409e86e1001d007600e800e81970fd41f8843703820652058c43b189d020e21d8cba803b007436d8690803b10c401183f1001e184436d8119029a0abc0908561003a0c8418f835506b60d7c05889250b4616ec13980cb12260ba404982d2803b003c09086db055e164400880210e921ca42798083022e0fac144801c8107003c36d874909e61ca409086110ac20abc0a681190b22004401080b10b46146c57f80db0196244c04e817d006a020a090c00f0db618442f9868e82330bcc33380e2821b10ec6f040ef9a22244c0ab8d3481c718b430885d4819724e4490852f11e902de00780b50c22184c11e40b1816a282c11d86c50565020e41a881d0d8a210200ec021085e18b430883f507e617e4333813f08620d6c10f83eb031e08fc1738c730e82074c0e4880d102a2024408881903de0e0c23d400f81de02dc05a8011002e003c04180b10afe007437181db030201a40a8401d81de020c05880cb0c32007408c80e3001e02d41f8810d09ea2b3c1fa83f30022247c2fc882b097207b42a386b9002e014c03480990eca14244048839104a18043e34119810602c456780ef02422592058c083001e03bc06580b507ea15cc095811904a61fcc07180b10c32149c2b2812109ea019c008802101b618cc1f8809902fa0cd45118b4a8163038c09580cb0106046412987f300ce10c405b85730b76)) (q (ReplayFast.packedGroup 6 0xc66578c97006202845c2803f020a10943df872d0de6060c7888c3900fe01bc26082b101721624637422f99261db464c40e181c204a2112c18b030630ea111c425042e326a110c27906fd087e10f841f084a324a10fcb81082e2dfa10ecb7d18f630644ae8c8084330864627821b813a370210cc09b014631fa10bc2170846109c5c14217992a10a45bf42159712109464d4213887a3012107c2ad11f602420abcb8f193d040e0ab8105020634a20abcd5301fe379a0a4c53512a23cdc24440eb81d62f745db8149175503ae0ab80eb176506ce21d8b84821f056c0d940b580d6043c07a80b501c507ce0c18c2b19a9055e0b181570c5507be0f981ef0206347a074c58901d102fe26080be823f0ab4158811e840b279c38680d6840310ec733416b82d6136c738416b82d60d9a0ffc15b0dcd07ee01685aa83e704140f7cdbf17a203fc69941e981fe04146a041e78a6a163c0f3407d821601f2061c32b0652014406141e78f6203120efc0510049077607980dd095603520ecc18b0caa308c0d941d58b120a542d441c1917e07020a3c1470e89029e21980a6816710cc05941d380761dba00dc01b09fd073e27d868c839b10fc65341cb8bca17bc34741c782f606fa0dec165037906160c28cfd1baa060c6c841858216337c0c28cd8814f029c3388846835306a41f74169837e244a090c3e1024230940b48cbc838727c43848a7c838332141328f16837f13bc52f8a650702298208ac11513061b8a0dec22d059616fa0dcc7cb106e127441341b7879a0f242df41ab93de284c2518a1a8353261c61481691985069653382bd04fa0bbc3638aec834710fc627419f8ce20dca0cdc0ff007e31920ccc5830a6a1ec20cbc5390a490656642826506e5064e01b816f00f1064607c88f31bb5063e0c5815f0365061e08083a283031fbc096830b0bb505f632284ba8217062c08540ed820e03b20b8c41d0ed905563f7815482cf113c05c41559996131c2f3852482a71ab435184f682a302b405584c6829f1984368868e829b01bc0558024828310ec643413f8b7a11f41654087810e1a3a09ec2cb0b7904d618e832904b6247a098c43b197d04be21d8c78825b0cb43cb847c825710ec5bf41238c8a1602090c1a502ce263a08fc8fb18d5046615682b111f631ba087c587021d045e2278486822b1a1c37141138876394a02cc6f300b1043e25f80b8820f12fc2c680b881f707741e240f994c60f4448940f78b1e02ec07640bf995602fa07ac589052e169a076cf391e5602e2075c16302962e9a074c2910b51039606084c6801f003c4c940e3801e0bf2070c00f01d1036e0078cee81a3003c07c40cf801e2e42065c00f186d031600786b08187003c3dd40c1801e198a05fc00f03fd02f600780c48177003c05e40b9801e10e2012c00f0049003614d851b062a00346b98d9a816f09e413140b5897a1732059cce104e5029e3388376811f16243504089829e029a043c5e7098d01b621d8ddc80d305b417f4061872a20bc1bb40419cb602746574023801e02ac01b88b5027632ac0d187a701d6256407a89e701aa09ac0fd402198da0084725845d1a69008622c845b1a61000e0608003017d007e3d389df0345005e007866b19520c2a008c01f04e9003e034800f00223a6c724809d0d350046008801707e60fc401080231e1e01044ca84a50fd1010624f84a10ff5008e011849f092626aa011c99509322612010c011002e003c02086e10daa1b6c010802300da26644a3899d130a0ebc32d80610a0e151c00780410d720fd41f8833f0f8a103446d4061933a003c21883f10b7601844c6406d801e010435c8493135e26cc4a5865b075e01b44d18553196501b64d983af001e010435c83f507e2141c2a3833f0f8a103446e40239322124c4d34021801e01041f983f10279007623c81228023005c4b3802112f218044ba80890022007400780410d7210c41fa83f307e201a42b18b5d1d1a18e42ea87a30f5e19643c78bbd004625f403689231c36260406788d701ca3a8c77c80df077233e4043885680db25f400780410d7210c421783630ce61b644a1834706b1008e008801d001e01a40108979002e259c2b18b5d0baa25d40448e9f00821c6433386df1cde248c4a183ad02261602010c06912ea003c02086b90dc21b5436d8943130225f41d7865b00421e5444182b90ae2141a010c00f00821b6c4be86d51302196c3708943075e25d421885a512de165c0108eb50046090446b85bf0b6a3ae2011c98112ea003c21889710b7616c475c402192ea151c010401192ea003c02084310bd2178c008864301c6184c4be85a512de165c75a86d50043152428389708023005c4b38979002212442b1401192f200441a0806911fa18743108020802325d404489790bc617ec00e801712ce003c02086b90c7a1e940348e9f00223504011897d0042118c28c851d11fa3a8470480bb01720bec41087e508c219dc036402192fa25d400784310b4a25bc2cb8ea08023003c02086b912f217ec31e806912ea022474f87a50a62005c4b3801107e600841f880b308ca11244b584871e1e036c31084d901c21602044c97901ee28ba011c5e30bd2003c02080230022186438c81b712de23f405d80b910421f9477a88b1042e09ea036c00f00821ae4301859b1dea22c200bc01700d3) (ReplayFast.packedGroup 6 0x2f621f8d4a803f160c03780b9098a033c055869502de065400f4097817a025c04780cf092201ec01181b7013210ec04e80fa836f023c04c81b703c3027473041b78316020438e81ff173e07ec6a140bd811e033c04b80bd0886090c0b18d15088604ac21d81a7814231e205ec097011e033c0fb81e1034e057c68a80bc834f2e140fd8c9681033c443a6808109a20ab434b8d26831b34540d34097811e124403d80970046063200fc885036e007a0c6c18d0283110c0a0415997ba07ec7384097812e02744894097812e023c0678159192200d468a80011731056604b808f019e324401a8d1517b9025e04780cf02b2025c489415983ee02840ac8001088630620fbc0a103eb093463f41f380060c020f7c43b1b2d057622181ee828b05740a28daa83e3124423681e313e907be21f8eaa83c7116c22e8eaa83a701bc0fb8179103502ce14981e310a203140b780b2834f02f45c2401d888610ec64c801d192505860b08443047e05820b8cda51b3205c46d3419f843e08ba0b0c7b7049232fa0a3cea5028e363a0adcc97197633ac652414d887e06120a5c14b1b2610746c5414b8846105c6ce413b986630ec6758c3482230bdc17885f701b902a601981110152279c3e4413981ba2ffc45541378316345404a8bf082633a443a28d8a825f10ec610411f887e040e21e813081f72f34726815b1a6102ee10f82250176041411c40bf93f627dc24a89f881772e1c3b68b80811f02ec02d808e8177023c123843b013a04da047c08f016b392c04781f080ff124403f409598563cc2047c09d1ec6091c22081f4810b115c0e9407f820207bc5cb405f8922040c0808ba48043110c0464007887636f2001c05f00f6124400380310042000c02bc09917a5008e34a8193013201fc055816f006e008c1028ec30e4a015a02fc43b00bd001e21f805e8003116c0ae810118ca0004080800680ff05bc0558695017d018e0388589140900be0178e0a80bf017c010800301322f3202fc0031c96000c167402180c6017c0108425005a000c248807b020a10ec0fd82350e5a0ac40c1843f006239846be8e210982038a031c2610041017e010800300b710ec3c84021800604bc6de80031c96016c03f8105007e014c001812f09220f8c02f8d790042064c031829f1bf90086092802108da281a03fc05b085200fc00185af00f6393c02f8085164a083c0a1807f1a2a1c0c726871b09d603e43fa408580062d2415d8105007e014c09784911bfa392c0a58d7900c604942368d310042057463289f51c9a01dc05a89fd122609e470e40638b5e01ec0c9869504ee024466b8e1c80bf000c72880030f85016e0298003025e01ec052405782de02ac09d819f1109012e03980a4801b11147b0400380060284006805c80570cec58b4027927a2f8a006c00d0006012c248803f004e041402d87930562111438082350dfa195c214844300ae08cc754802b1d4d016e02d8003087e28b202dc003087e00342218b6104be0912006c003087e000c006805f145a095c04a400d810a018c001800d00b6162414888590b52023c30c89d2810b018c025805f020a000c097807b087e047c042844501f602ec0c282be810b01cc0b08084823f04145b0814b166d03ee0828ea902963652031c00300be10fc02580fb0272047c26080628273110c68a815f1ce1047e001843f041903ee006805b000502f621f8be280c701c442c800f01d1017e00180a100bb10fc103405b88860922025c003025e012a015c21102720c52006c4450007027400140059b1e018c68b4003834e085c08281f3007e04bc03d8491006210ec0a58c3300de00ac62e829b023e01fc37f805f1e4a0014125851b0422216443682f9190e0034635800302c602f407d805a800b07cc27481a700f61244018821708762c8c082814b186600ac62e829b016e00fc08f807f0e021da432b86ff1e4a014c1118c9b168a23a402e8237000a30741198c9301560534635826706c62b3402d40b7898613147968d7280b7041468a82bf10023262015c1a7042e01ec2488031087604140a58c3303e600fc015805b043231ac158807f0dfe3c9405b8c86800731d460e8109000508660378b2309d20414029858910b202ec28a8519193220fc4d68a05043d016e015807b092200c421d8105029630cc01f80530446326c4d68b4500b632643798c9318be3c442c4807f056231aa10bc09d043204bc04641f3813a085a0a5c14b03e5085e03d8240834f01ec24881a7013a085a0a6c03b051a078c3ef814d04de0c120d3c0a1013a2dfa097c12f0886069a12dc43b1c99069e0d3807b0136096a097c07b034e0864039812e84c310fc21d821884bf0a5417a8ce4804705bc01140bb981602ea0f7c05303dd097621987b0815f130c057402380de008a07bc07101ed085e21d8030842b124410b821484b704bc248808d006102ee03888590b1202ec18985cc8097110c02542558b9a169a097c0a3025e093e221824d887e392a097c491025e00c2123c443048d092621f8ea8848f10fc122c4451d51090e21d8c9884831244018823f887608f62208c9c82b7056c68a423b830635fa11cc02d0e5903362138b408063304c01880cd043231fc08c8caf192e02845c28235807e19a43df403198fe31846578c13043203340188cbb192e07ec118c0a11709)))) (q (q (ReplayFast.packedGroup 6 0x2ec0cf401d8092019c03d8001033a01140478189003a056c0d081831422286c252807e80cf01140478583092201ec02489b501a2265c05282d91d5d012624884f700f600040ce8045011e000c02481c902f202942c188030172286435c85950b9e1e643cf8d2d177a019c0aa85a5142e1b7c36d8a0f070a286a033c583100602e435c8ad30536029c36f86db141228345078a1b068e0df427c40458132011202fc58300d602e4665815509ee0c244f94045808a0014019808f0b063ce4000849109d6017c05081c902f21c3c07c811103a629dc08383130172173426985a514f6111c2498a7880bf023c000804509d6019c0bc81c901421c3c07c805f141e060c0a58a7680cf1ff405084d30e1e03e40e98c58807b004c00c803d01cd017e2c184d709ba02e43768d26808b1244047807b000206740e4817909ee00140198583008a3c6402f8f290b4a1b6c344858119b6019c22a405f800205e40e4807b033a023c2c180050a32017c0c18803142202e404b80950e8a07340984097892203f42508455040a031c509405f800204ec00e81a0808b160c04b84910066044479c805f0306200c05c8ccb13e61a8c35584c702a211345ff80dd01c6011406d85a4812f00cc24887fd01e607740548d7b094e1224074816680ff10fc0a3405f8276110c0b84029818a04fa002c001000a017c001807f017a000c0f181870052301a03fc00303de36aa02fc099000205d400280010006124403f8099024a017c04b8145017b355c21d8d4a812f1244236809703ee27d203fc00109220014099800301de049403f8097017903be0028001000601fc05e81010142399c1d18d80812f04040f8407f800630fc61381871981001600081770922023c002806b012e11b4083800100f601fc27580ef15aa027404c8b250b0601ac08380b900f61354693822d19a603d41658ae90b0103be248809d09d602640928b250b0601ac189810701723ce42d285190b9a276c38780f9063a28043298b3309aa069203fc4910132049404e8b250b0601ac05c846d020e13ac07784d50b7603dc07a81bd01f22f2c03f40f78c32307a077c099013a2c9424881250b0616944ed870f01f201fe03f8a0101dd025e0008177092213dc248807b011e001404c812508da00040ce858300d602e407b8097067a131c227813d13de285424b8a12827b000403d80fa812f023c04b80f70b0604f436a870a81ef001404c800101ed04f6248807b000a0264092846d0002067409e4097800205dc248846d00f600040ce808f0b06001403580b9164a026404e8155024a09642d280c1098e1bbc04b80f781d60f6c21d81fb036e324204bc6db012d01fe248812500fe27c201ec827093220da002c001026605d40478583092201ec236800509d6053407b8125007a06243a48611063a063406588df01d90636411881f09421f2a0c4c5831d5e16942b885bd02bb0b64052403d892201ec047800102ea04cc236800509d6053407b80a50312160c3a0803d092211b403d815d1e5203a430c8515017203b426989510ec106260478eaf000205d4099815d0009049e0df83ee81ef160c2488f190142049c07b85a50f521d24308831d04a615f429988d501d903de2c185150a32249432985bd08fa0c7419080f70595049e050858301d202e4083831309a6049c6698f290b0231cc128836d0311049e05085831e7212442d285cd06560c74193812707ce062607c81c2829b06240a6808f00f61244000800509d61ad4236813302ea0294074815d0182334c7944189811e00040ba8133000a124427586b5029a11b42c180e90172032c269822d0b761ff40b7c1cb0a810536047807b0922000400284eb0d6a04cc0ba85831d5e16940a680a502bb1244236858305b203a40658d26829b1244236858301d202e406584d30b761ff40e740e9904618fc40f40058922001427b40c981ca02e204bc1ab019232e2023c2d90da2349a002c491008e0494002807b00020674236813302ea025a068c5830a6a1b442dd4005800a023c2c1800100f63abc2d2851b13b6011c05280e901a20704000813302ea0b9400e81bf031a324209ec1ab01f7060c0c5818508763692068c2d9132d011e0028f19014203ea002c07b00020674248846d026605d40478583008e034407180b91046200c0c1818508760012071c6870b06332c263844f0ffa1b444f940d180f600040ce813302ea1244092809780921b6c0d540498306062c11284431b49011e35c807b00020674248846d026605d404785831d5e16940a680e30416075428b81fd0092011c052404980f600040ce849108da04cc0ba8096808f02e406885db025a1a8c2638453004a011c024813c81a31ff40688f52829b160c2d2859509c203a44ed8155038202e440b883b1046200c4098607030606241c3868281f700740fa40e380f600040ce849108da04cc0ba808f0b06055405c80979046200c0a68c748123176c0968e5e8047160c27081810b4900060b7808f092201ec011816f012e023c001849100f60654092805f08da000426080e3013a0b3407d843b1a9602440f189fe81f7000c7334001800600040ae843b01f50576001815d1d5507de6ab84591a9500060018ba5181200046034195813205be04b81578006055a0aec1fb1dc9055e0ae800302ad03ee75980011a95) (q (ReplayFast.packedGroup 6 0x124403d80a3001e3ca42d281d7038a0054008880f01b202e400ec61b0e19004644480690021005601d864d01b2035c5e580190181004615086ef00e20394062400f8922028c27a858303ae00440c08339009e03640078621032d004601d851f08aa08247578cd31e7e26940604009800213b400080250012027c24880450b0626d401580a303a2004410e843f02d50046221849108da31d410f8a80801f09740144009808a00942c184910d6a002400785a50022397c196816f08f900460128583008a124435a8009001e16940e589f2801f160c0c085db025a02440f681d5002e3abc10482030079002600081d1004a160c0048045001e169472f8001013e124400e869f0d6a019c015400f80120004012809f003a011424886b50056160c79c80111d5e397c193847d0d3e03dc00781d10072017a008c491004a011400e80090002027c45d86b5002a074400840158b46160c0b981650bba1fbc00b891700c607b401e4011861a1ad42c180150fde0a8418580c5079a0f2c0088154802b168c18685831e7207b40f2851f04120a5401e80b9002e0c9c41f811d02d1002603c804500a200ac377802500123ca42c1822d1a4e000404f801d09221ad403d801504b2019e55c812100cd0056248829505960cbc18f869f09121b9400a841080130144012801d00560004004807983a20002004c5831e7216ec07b85a3013e002409a800f00ce00e621d803880cf110c248846d18ea0854540405f83d6110c0324051804a160c2dd85391a4e000400e804509221ad403d8eaf0b4a014415089db04d207440ed81a50352049a028c5830b4a3abc1168d271e7207b428f820904060a5401e81af037a0b2c05c81a5064e20fc0d481c707dd009e248893d004e3a3a015c01d03e9008e2c1802b0045011627a8000804f124420f8026807b01bc0bd81c1023a20ec4198817106e204c2f086c7189900ae0e589f30c4e397a012c16101360002010cbf5193900760518000800b14d420785bb1e6e137a000c001000a007404e8dbc803b0014000801b813a10ec6e04005800a0004010400f80de02dc00740058002068c6e940018002000c002809d1ca6000c100400582ae000600d808f09d601142c18005092201ec012800100d600dc04e80b9020e0c4c06587611a4e08b402f85831e7217342ed4001811e006c0228583000201ec00e8f290b4a05e401584d502ba349a015c5831e5e02e400580a505b2349c0e484d90a5a00f200ec08f003601142c18491003a145428c8051086a12f426984d709aa03b423585bb06560c742b8812900560cec0828b35017d0146047801d0a32009400d84eb008a160c0028001092201ec05c801300a2019c0fc8749114615c45bc83230eee0e6c03c821f087e01fc0c184431b1d01fe42e849b0f9d01e642a87e3035a2502033c08f00a2160c05c801d0a32006c2758001092205e40e486ef08d603a2030c7e30ff212643f54051811e160c05c800b1e5e007400d8045000201ec7578189014a0b6469381790392136401e401d804a006c04784eb0b06176c35680cb19a60072012c01b011e13ac0228583000a124403d802500d6027408380cb0e1e349c11685bb0a6a014402fcf2901ea1694165844717963b0c03b80d880a3124435a8cd3034a298a012c01b011e011403d802509aa349c028815d1e510146047801b004a135469384bf09d6011403d80a505b201266698eae804b006c047804500f63164009878b004a3ca4052841105b213646934025808a01ec052808f18b2007430c85a30016004c797801b008a00142488411082613643e4848501ee349c5bc812905ba225a00ec08f00360114000807b014a13ac24886b515a60ce40bc81c901d1006e0478583003a01ac05c8005013a00dc0228001092201ec27b806100be346c01286d10d0e349c1168151003603d40478583003a01ac05c8491000a011427b807b0002018402f80250dbe3ce401b80c30db6332c3688115089e11340ce85a300f2050c024807f00a203f4033407f80f6062c4a6818480cf12440d880950e3a04c4040894c8093023c00e8005006e01ec2488001008a018402f80250b4601e40a1858300d602e427b86df1e72030c36d8ccb0da20454227844d01be012407e8131087604dc763401b8596006c19781de804b346c27b858300d602e404e80371d5e169414b8077004a15c4114806702a6131c0a8844d040a2ffc0704067837a1b8a012c5bb0b7a04fc0a9822b044e0544012405f8b0601ac05c8ccb00be27cc14f89c90a3e053c7574061811e160c00e806b017212440308149089e2542030c491011e0014022801d09ee160c03580b9013a00dc03d804f00c23ca407a85a500ee1b443438d2702a20b2c761820480c300040478583003a01ac05c8491000a011466584f7013a00dc03d819d1e72055414f813501663abc36f86db0da2349c08a82cb089a113c761804900a2060c0c58185084a2eb2028c0bf09421294559404980f600040ce80fb008f2ac405f849d155d007624884f700f60114052808f0b06007479480470b490076022808f0b06025c000806702f201fc0e480490e8201ec0ce8f39000a124428a801d0b461b7c36d86d10d0e08b4160801b00c20bc4455811506460d4c056848d00a206e401280d3088606ac0c181a0812f32440a0815880ff) (ReplayFast.packedGroup 6 0x3e0c78e70801701ec025800480070014001833b061d000e00b80050026000c21f8e46800713cc27883eb000601ec0028073014a046c01984e5087e002c0ce887902f206140c88a0e801713cc2c18f3909e21394002800300f601bc055800f01721bdc262825d002a14cc0058277107e050c4838075088600ba009c01709e613c427280050142004c43c843f040e110c7528dd31ce20764756400f9e721d9c78880431e2a0ab42de852b0a66102c007847708d205f200bc00500123d84008c4450009003e3b38f110156010c7988f1502fe0ab44b6830d0b7e17042c5852b08ce210c0574009887e001627984e5000a003c6de800f00120014001807b0022006c1ed84f1003e3932008c00f000a31e2007c009000a02746248c99190e325c0b184f119420f4400840098012001405a4009800a0274010400589ca000c03d8005002e003c04e801b0012160c0358019053e3abc06484f10ddd00662c1806b017200dc0aa8f290b4a0324056846700ee04e2004c58300d602e403d801b033a014c68d84f100120fac12e852b0a6e00646e1803f00fa1c043b483df00d9006607c8019004a106c11d8aac804b10ec763401981f2014c03d818b0caa020400f8aad0e061c740a1877f036a11bc26880550d2e2aac50f8d26801f0014029807b014a02c404180050caa1c0c3bf800f044a005c0128583000600a4569802b003202b40644029909200a2015c6550dfe1cf4016898b0a06019421389ad07fa03f4042400f800a014c03d80a5002e160c03780b9000a009479c833b001e00a434b80b10106062c7a586548053160c69385bb05b200ea012c5831e7200fc029807b09e2029419d804d002600946288c4b021601f420d870301be1dfc42440258106089403d819d0caa1c0c38d81790392284420d8ca5191206ec656401389e2160c79c806f0172130c262825d04aa173429982e30025005e081809d00b500160028017013a02645d8800300f6006c04c80eb013a2f5404e84f1003f03e4008401b806e064c14f801e802f00140d980b10142000c278807b07d603e400b819d044a07240bc8a0e802f13c42c180a101f20fac0e980b904ba046c0198f3900f6002c0a18011010500560248f288023062c04088e280171314055884f13ce20fc34784fb0b4900160818099013a10f45eb4003800a005400180011bc5000e0018011019e001400080151b1a35040058c9501363a6c6e881e9074500562728011800a00040088de3000a00040088e9d1a82002c64a809b004a3742008c4f3000a004400a84431a8500560088073000a0424515800b000a083407f8cd0802300140088c1d013a34c2008c00b000a00540058005013a005c725400d9bc63252005c0050016081c0508443000a392a005c0050016026404e8bcc801700140d38b7e800b0004002800d09ca00f2002c43f001a13b4001800b001a13940678583000200a403580b9000a04340008b4108763682002c583084e106c015800508763b52006c43f001a004421d8d348023003404e812e801f0a6c05b400d887e0034007809b0051003e006800b0006160c000802900d602e40868583000203fc0078011000a00e401680010336328c2138ed48023000475f819b1d790036279801b00160034315843b1bd602246e4400d8036002c001858301fe003c2788035002210ec0358e59017206640068da5019a3b8a01ac00b01fe00fc04e8083026630ba00dc035003602c401ac0030b0601bc05c800b01fe003c2788035013a10ec72c8199001a398201ac00b01fe00fc01a8c2f0105003e2c1800e807b10ec6a8403b9e5203dc757403988763b4a015c43b1d7900a60008bee801710fc0058011013210ec5e9401d99762ea46274011887631fa005c0a1013a06ca001c011003a3d8c008801d1a92000475080030136375c005819b1d5100760088029003a0004724401d89ca0072014c09d0f6d00760088bdf0022000400e802901362f22014c4f3003b111400e40279d4a19546e9401d8006004400e402583363a6a00ec015013a1f0a00bcdbd0336393200acc991892066c64b4013824617e2008c43d023e027421d8e64801f0b0c02c400d805a398c6e084271945002e2728eb08013027402784f100d614d44a88483095a079c6018ae90596005c2e040038006003421f80038006002421d844117d100260018be30426000e001843b013208f2001c003087a026464b4003813232fa000c00b0012000c755843f00120004001809b1981002e000809b088607cc004c001013600042488009001e004400c800b002a184400940158022002c00c800f001200942c1800109221694309801389ea07e44f581d101a900460078009004a160c000849101720044060861109da13d40fc8ac70e1a005406c40118b0602e42d2858309da13d4327857104b9003e00084ed001e0044009878b001600640048001092207440eb80d7078625a40304011804a004406084910b0602e4000800909ea007400a81d71796036200ac16d010d004624880250b0602e40078005022e00942c180b9001e00942c185a50a32145479c800103a21244386800903ae0364178883f038a001404f8011043e110c0134011804a00040518491001e160c002807b008e31dc21d8e591cc2101c6be400f800213b400081d1004a000427a80090b06))) (q (q (ReplayFast.packedGroup 4 0x3e2788a62801b00340028007197d00360038005000201ec006800b8062002a006c007000a31fc0038005192e000c6608119001a08c40038005001e13c4661400f884e000c00380051982171435c8003000e001466084e50a761a6465d400d8536001c0028cbd00ca169c108824b062a24d42c38bca80130024002800718c1002604e8dff000f002404e800d09ca096c003800f14c5001e003818b00223cd43c187230376244a008c00300120274089400f89e2003621d800f0011001e004809b001202740034009887600240028c788013001400480030601002e0018cb680130014000842109ca0014121800b001a195421d87030efe13c4004400d800a028c046400b800a02840954009800a062c79a8ca0800b002400584e50009002e050824e800b0024221843f1c96017475280a31ba6009c381871b0015000e0018005000200340028003001f000404e8e48800b10fc0008003000900260008de8800b10ec020400389e6139400284430006002400280270e061c6c7528dd3001713c40078eac800700140018009040d000e00880090006343c00280a11456001422180051d523a9473884f102be007a001c4f309ca004c0058017000613c401140138142001421f8e4709ca00142218043013e13c40028ea51ba63ab45d487030e36) (ReplayFast.packedGroup 3 0x1c0c38d818b0002001c00c84f1000a298c08789128013002c00b86550e061dfc0c58015007e00440008009000e027448982211c421a546be8ad1001d006604e8d34802f004c2728001000e0782009c013000100560038001013a399a005c0070002002c10d4011800e0014732400d81320002005c09b0001001604e8001801a028c0008007000a00340508b85007e002c00e87030efe313c65d818b000633042788f351985002e2728001800e0014000807b00150036003800518fd0026004800d0022004c04d809d000e370402b8b250286139473084f114c607644894013800e000404e8e5a8023003404e80071cc9)) (q (ReplayFast.packedGroup 2 0x260008e4a800f110c000824c800731e4000c0930012000c000843f000d00260008443000d00160458001813a001421d8000800f001c21d80088003000467840098002304a003c001181d00160008cec800733ec000c001013a000c00380f08007000c003800d000a2f4a001c0030026002400580170caa) (ReplayFast.packedGroup 0 0xa000c003843b0001000e00480050886000a000c00118fd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26252 : (runProg 6 (evenMask 217) (s26252,get4 s26252 0) p26252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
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
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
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
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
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
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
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
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h38 h72 h94 h98 h104 h110 h112 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u40 := (R u104 Z2011 104)
  have u103 := (R u112 (R u104 (R u72 Z2046 72) 104) 112)
  have u100 := (R u112 (R u104 (R u72 Z2055 72) 104) 112)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26252 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4118,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z920,Z4980,Z920,Z920⟩,⟨Z1773,Z6866,Z1773,Z1773⟩,⟨(R u57 Z2949 57),(R Z7509 u24 24),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R Z4274 u100 100),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1104,(R Z5148 u100 100),Z1104,Z1104⟩,⟨Z2198,(R Z6977 u24 24),Z2198,Z2198⟩,⟨Z3179,(R (R Z7719 u94 94) u110 110),Z3179,Z3179⟩⟩,⟨⟨Z578,Z4436,Z578,Z578⟩,⟨Z1330,(R (R Z5785 u100 100) u120 120),Z1330,Z1330⟩,⟨Z2537,Z7138,Z2537,Z2537⟩,Z3385⟩,⟨⟨Z725,(R Z4588 u100 100),Z725,Z725⟩,⟨Z1504,Z6722,Z1504,Z1504⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z7341 u24 24),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4152 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z954 27),Z5073,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1828,(R Z6911 u110 110),Z1828,Z1828⟩,⟨(R u121 Z2981 121),(R (R Z7572 u24 24) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z4312,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨(R Z1142 u94 94),(R Z5188 u120 120),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2238,(R Z7000 u98 98),Z2238,Z2238⟩,⟨Z3236,(R Z7751 u98 98),Z3236,Z3236⟩⟩,⟨⟨Z610,Z4472,Z610,Z610⟩,⟨(R u91 Z1380 91),(R Z6062 u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2588 u98 98),(R Z7191 u94 94),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3472⟩,⟨⟨Z774,Z4628,Z774,Z774⟩,⟨Z1520,Z6759,Z1520,Z1520⟩,⟨Z2784,(R Z7377 u110 110),Z2784,Z2784⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4188,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1016,Z5093,Z1016,Z1016⟩,⟨(R u38 (R u37 Z1913 37) 38),Z6931,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z3077,(R (R Z7636 u24 24) u94 94),Z3077,Z3077⟩⟩,⟨⟨Z485,Z4360,Z485,Z485⟩,⟨Z1178,(R Z5404 u120 120),Z1178,Z1178⟩,⟨(R u101 Z2317 101),(R Z7025 u110 110),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3269,Z7778,Z3269,Z3269⟩⟩,⟨⟨Z670,(R Z4514 u100 100),Z670,Z670⟩,⟨(R u27 Z1398 27),Z6366,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2644,(R Z7250 u98 98),Z2644,Z2644⟩,Z3568⟩,⟨⟨(R u112 Z810 112),Z4686,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R u91 Z1586 91),(R Z6808 u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7428 u24 24) u110 110),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4230,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1044,Z5116,Z1044,Z1044⟩,⟨Z2138,(R Z6953 u110 110),Z2138,Z2138⟩,⟨(R u121 Z3132 121),(R (R Z7673 u24 24) u110 110),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z512,Z4400,Z512,Z512⟩,⟨Z1238,Z5587,Z1238,Z1238⟩,⟨Z2427,Z7075,Z2427,Z2427⟩,⟨(R u112 Z3309 112),Z7830,(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩,⟨⟨Z686,Z4550,Z686,Z686⟩,⟨(R u91 Z1430 91),(R (R Z6548 u98 98) u110 110),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2660,(R Z7296 u94 94),Z2660,Z2660⟩,Z3619⟩,⟨⟨(R u65 Z859 65),(R Z4720 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1650,(R Z6839 u98 98),Z1650,Z1650⟩,⟨(R u121 Z2930 121),(R Z7468 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4128,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z927,Z5058,Z927,Z927⟩,⟨(R (R Z1788 u33 33) u39 39),Z6876,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u57 Z2953 57),(R Z7524 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z352 u103 103),Z4282,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1114,(R Z5154 u100 100),Z1114,Z1114⟩,⟨Z2219,(R Z6983 u94 94),Z2219,Z2219⟩,⟨Z3195,(R Z7726 u94 94),Z3195,Z3195⟩⟩,⟨⟨Z588,Z4448,Z588,Z588⟩,⟨(R Z1354 u94 94),(R Z5863 u120 120),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2557,Z7154,Z2557,Z2557⟩,Z3413⟩,⟨⟨Z732,Z4600,Z732,Z732⟩,⟨Z1508,Z6727,Z1508,Z1508⟩,⟨(R u101 Z2736 101),(R Z7352 u94 94),(R u101 Z2736 101),(R u101 Z2736 101)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4160,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z977 91),Z5079,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1838,Z6916,Z1838,Z1838⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7587 u94 94),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u65 Z434 65),Z4320,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1146 u94 94),Z5192,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2252,Z7005,Z2252,Z2252⟩,⟨Z3245,(R (R Z7756 u98 98) u110 110),Z3245,Z3245⟩⟩,⟨⟨Z616,Z4482,Z616,Z616⟩,⟨(R u91 Z1384 91),Z6075,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2593 u98 98),Z7200,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3509⟩,⟨⟨Z778,Z4638,Z778,Z778⟩,⟨(R u27 Z1554 27),(R Z6769 u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z7385 u110 110),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4198,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1027,Z5100,Z1027,Z1027⟩,⟨(R u57 Z2067 57),(R Z6936 u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3095,(R (R Z7645 u24 24) u98 98),Z3095,Z3095⟩⟩,⟨⟨Z497,Z4368,Z497,Z497⟩,⟨Z1190,(R Z5412 u120 120),Z1190,Z1190⟩,⟨Z2348,Z7034,Z2348,Z2348⟩,⟨Z3277,(R Z7783 u110 110),Z3277,Z3277⟩⟩,⟨⟨Z674,Z4522,Z674,Z674⟩,⟨(R u27 Z1402 27),(R (R Z6456 u24 24) u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2648,(R Z7254 u98 98),Z2648,Z2648⟩,Z3575⟩,⟨⟨(R u72 Z814 72),(R Z4694 u120 120),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u91 Z1596 91),Z6815,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2880 u40 40),(R (R Z7438 u94 94) u110 110),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3886⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4242,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1070,(R Z5128 u100 100),Z1070,Z1070⟩,⟨Z2159,(R Z6960 u94 94),Z2159,Z2159⟩,⟨(R u121 Z3142 121),(R (R Z7677 u24 24) u110 110),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4410,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1249 u120 120),(R Z5749 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u112 Z2468 112),Z7100,(R u112 Z2468 112),(R u112 Z2468 112)⟩,⟨Z3333,Z7849,Z3333,Z3333⟩⟩,⟨⟨Z690,(R Z4558 u100 100),Z690,Z690⟩,⟨Z1469,(R Z6558 u98 98),Z1469,Z1469⟩,⟨Z2664,Z7303,Z2664,Z2664⟩,Z3645⟩,⟨⟨(R u65 Z875 65),Z4728,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R Z1655 u94 94),(R Z6845 u98 98),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2934 121),Z7473,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4136,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,(R Z5063 u100 100),Z931,Z931⟩,⟨(R (R Z1813 u100 100) u103 103),Z6894,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u121 Z2973 121),(R Z7529 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),Z4296,(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨Z1125,Z5170,Z1125,Z1125⟩,⟨Z2223,(R Z6991 u94 94),Z2223,Z2223⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z7736 u98 98),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨Z593,(R Z4456 u120 120),Z593,Z593⟩,⟨(R Z1358 u94 94),(R Z5871 u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2564,(R Z7176 u24 24),Z2564,Z2564⟩,Z3436⟩,⟨⟨Z738,(R Z4608 u120 120),Z738,Z738⟩,⟨Z1512,Z6748,Z1512,Z1512⟩,⟨(R u101 Z2745 101),(R Z7357 u98 98),(R u101 Z2745 101),(R u101 Z2745 101)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4172,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z985,Z5085,Z985,Z985⟩,⟨(R u101 Z1899 101),(R Z6921 u94 94),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7595 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z455,(R Z4332 u100 100),Z455,Z455⟩,⟨Z1164,(R Z5274 u100 100),Z1164,Z1164⟩,⟨Z2259,Z7017,Z2259,Z2259⟩,⟨Z3259,(R Z7760 u98 98),Z3259,Z3259⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R Z4498 u120 120),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1389 91),(R Z6132 u98 98),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2619,(R (R Z7228 u24 24) u98 98),Z2619,Z2619⟩,Z3515⟩,⟨⟨(R (R Z799 u8 8) u48 48),Z4646,(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R u27 Z1564 27),(R Z6781 u24 24),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2811,Z7398,Z2811,Z2811⟩,Z3866⟩⟩,⟨⟨⟨Z139,Z4210,Z139,Z139⟩,⟨Z1031,Z5107,Z1031,Z1031⟩,⟨(R u121 Z2106 121),Z6941,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3100,(R (R Z7649 u24 24) u98 98),Z3100,Z3100⟩⟩,⟨⟨Z504,Z4378,Z504,Z504⟩,⟨Z1199,Z5441,Z1199,Z1199⟩,⟨(R (R (R Z2406 u39 39) u45 45) u48 48),(R Z7043 u98 98),(R (R (R Z2406 u39 39) u45 45) u48 48),(R (R (R Z2406 u39 39) u45 45) u48 48)⟩,⟨(R u112 Z3293 112),Z7794,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z678,Z4534,Z678,Z678⟩,⟨(R u91 Z1422 91),(R (R Z6494 u94 94) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2652,(R Z7272 u110 110),Z2652,Z2652⟩,Z3591⟩,⟨⟨(R u112 (R u72 Z818 72) 112),Z4704,(R u112 (R u72 Z818 72) 112),(R u112 (R u72 Z818 72) 112)⟩,⟨Z1622,(R Z6822 u24 24),Z1622,Z1622⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7446 u98 98),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z4056⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),Z4250,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1091,Z5135,Z1091,Z1091⟩,⟨(R Z2167 u98 98),Z6967,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u121 Z3150 121),(R (R (R Z7691 u94 94) u98 98) u110 110),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4418,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5756 u100 100),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u112 (R u104 Z2478 104) 112),(R (R Z7112 u24 24) u110 110),(R u112 (R u104 Z2478 104) 112),(R u112 (R u104 Z2478 104) 112)⟩,Z3341⟩,⟨⟨Z708,(R Z4572 u100 100),Z708,Z708⟩,⟨(R Z1494 u94 94),Z6640,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2675,Z7317,Z2675,Z2675⟩,Z3708⟩,⟨⟨Z896,Z4910,Z896,Z896⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6850 u110 110),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2940 121),Z7483,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4144,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,(R Z5069 u120 120),Z935,Z935⟩,⟨Z1821,(R Z6905 u24 24),Z1821,Z1821⟩,⟨(R u121 Z2977 121),Z7565,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4304,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1133,Z5181,Z1133,Z1133⟩,⟨Z2231,(R Z6996 u98 98),Z2231,Z2231⟩,⟨Z3219,(R Z7740 u98 98),Z3219,Z3219⟩⟩,⟨⟨Z605,Z4464,Z605,Z605⟩,⟨(R u27 Z1374 27),(R Z5992 u98 98),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2578,Z7183,Z2578,Z2578⟩,Z3443⟩,⟨⟨Z764,Z4616,Z764,Z764⟩,⟨Z1516,(R Z6753 u94 94),Z1516,Z1516⟩,⟨Z2766,(R Z7364 u110 110),Z2766,Z2766⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4180,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1011 u24 24),Z5089,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R Z6926 u110 110),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z3073,(R Z7620 u110 110),Z3073,Z3073⟩⟩,⟨⟨Z475,Z4352,Z475,Z475⟩,⟨(R Z1173 u24 24),(R Z5376 u100 100),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u112 Z2268 112),Z7021,(R u112 Z2268 112),(R u112 Z2268 112)⟩,⟨Z3264,(R Z7766 u98 98),Z3264,Z3264⟩⟩,⟨⟨Z665,Z4506,Z665,Z665⟩,⟨(R u91 Z1393 91),(R Z6308 u94 94),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2632,(R (R Z7238 u94 94) u98 98),Z2632,Z2632⟩,Z3539⟩,⟨⟨(R u72 Z805 72),(R Z4678 u120 120),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u27 Z1572 27),Z6789,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2850,Z7419,Z2850,Z2850⟩,Z3875⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4218,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1038,Z5112,Z1038,Z1038⟩,⟨Z2128,(R Z6947 u24 24),Z2128,Z2128⟩,⟨Z3105,(R (R Z7654 u24 24) u110 110),Z3105,Z3105⟩⟩,⟨⟨Z508,Z4386,Z508,Z508⟩,⟨(R u72 Z1230 72),Z5537,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u112 Z2414 112),(R Z7058 u98 98),(R u112 Z2414 112),(R u112 Z2414 112)⟩,⟨(R u112 Z3300 112),Z7823,(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨Z682,Z4542,Z682,Z682⟩,⟨(R u91 Z1426 91),(R Z6534 u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2656,(R Z7282 u110 110),Z2656,Z2656⟩,Z3614⟩,⟨⟨(R u112 Z822 112),(R Z4712 u120 120),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R Z1631 u24 24),(R (R Z6829 u94 94) u98 98),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u57 Z2917 57),(R Z7451 u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4064⟩⟩,⟨⟨⟨(R Z298 u102 102),Z4266,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1100,Z5139,Z1100,Z1100⟩,⟨Z2175,(R (R Z6972 u24 24) u98 98),Z2175,Z2175⟩,⟨Z3172,(R (R Z7696 u94 94) u98 98),Z3172,Z3172⟩⟩,⟨⟨(R u91 Z558 91),Z4428,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1307,(R Z5776 u100 100),Z1307,Z1307⟩,⟨(R u57 Z2490 57),(R Z7130 u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3373⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R Z4580 u100 100),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨Z1499,Z6714,Z1499,Z1499⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z7333 u24 24) u98 98),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3721⟩,⟨⟨Z911,Z4929,Z911,Z911⟩,⟨(R u38 Z1724 38),Z6854,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 Z2945 121),Z7498,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4122,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,(R Z4981 u100 100),Z922,Z922⟩,⟨Z1774,(R Z6870 u110 110),Z1774,Z1774⟩,⟨(R u57 Z2950 57),(R (R Z7512 u94 94) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R Z4276 u100 100),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1105,(R Z5151 u100 100),Z1105,Z1105⟩,⟨Z2201,(R Z6979 u24 24),Z2201,Z2201⟩,⟨Z3180,(R (R Z7720 u94 94) u110 110),Z3180,Z3180⟩⟩,⟨⟨Z580,Z4438,Z580,Z580⟩,⟨Z1331,(R Z5853 u120 120),Z1331,Z1331⟩,⟨Z2541,Z7141,Z2541,Z2541⟩,Z3386⟩,⟨⟨Z726,Z4590,Z726,Z726⟩,⟨Z1505,Z6724,Z1505,Z1505⟩,⟨(R u101 Z2729 101),(R (R Z7343 u94 94) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4154,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z967 91),Z5074,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1832,Z6912,Z1832,Z1832⟩,⟨(R u121 Z2982 121),(R Z7575 u24 24),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u104 (R u72 Z399 72) 104),Z4314,(R u104 (R u72 Z399 72) 104),(R u104 (R u72 Z399 72) 104)⟩,⟨(R Z1143 u94 94),(R Z5189 u120 120),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2239,Z7002,Z2239,Z2239⟩,⟨Z3239,(R Z7752 u98 98),Z3239,Z3239⟩⟩,⟨⟨Z612,(R Z4476 u100 100),Z612,Z612⟩,⟨(R u91 Z1381 91),(R Z6064 u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2590 u98 98),(R Z7192 u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3475⟩,⟨⟨Z775,Z4632,Z775,Z775⟩,⟨Z1521,Z6760,Z1521,Z1521⟩,⟨Z2797,Z7378,Z2797,Z2797⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4190,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1019,Z5096,Z1019,Z1019⟩,⟨(R u38 (R u37 Z1914 37) 38),Z6932,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨Z3089,(R (R (R Z7637 u24 24) u94 94) u110 110),Z3089,Z3089⟩⟩,⟨⟨Z488,Z4362,Z488,Z488⟩,⟨Z1181,Z5405,Z1181,Z1181⟩,⟨(R u101 Z2320 101),(R Z7026 u110 110),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3271,Z7779,Z3271,Z3271⟩⟩,⟨⟨Z671,(R Z4516 u100 100),Z671,Z671⟩,⟨(R u27 Z1399 27),(R Z6412 u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2645,(R (R Z7251 u98 98) u110 110),Z2645,Z2645⟩,Z3569⟩,⟨⟨(R u72 Z811 72),Z4688,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u91 Z1590 91),Z6809,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2861,(R Z7429 u24 24),Z2861,Z2861⟩,Z3883⟩⟩,⟨⟨⟨Z175,Z4232,Z175,Z175⟩,⟨(R (R Z1065 u5 5) u53 53),(R Z5117 u100 100),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z2140,Z6956,Z2140,Z2140⟩,⟨(R u121 Z3136 121),(R (R Z7674 u24 24) u110 110),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4402,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u72 Z1239 72),Z5599,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R Z2434 u103 103),(R Z7076 u110 110),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R Z3312 u120 120),(R Z7833 u110 110),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z687,Z4552,Z687,Z687⟩,⟨Z1447,(R Z6550 u98 98),Z1447,Z1447⟩,⟨Z2661,(R Z7297 u98 98),Z2661,Z2661⟩,Z3620⟩,⟨⟨(R u65 Z862 65),Z4722,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1651,(R (R Z6842 u98 98) u110 110),Z1651,Z1651⟩,⟨(R u121 Z2931 121),Z7469,(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4082 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4130,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z928,Z5059,Z928,Z928⟩,⟨(R (R Z1791 u33 33) u39 39),Z6881,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u57 Z2954 57),(R (R Z7525 u98 98) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4284,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1115,(R Z5155 u100 100),Z1115,Z1115⟩,⟨Z2220,(R Z6985 u94 94),Z2220,Z2220⟩,⟨(R Z3205 u110 110),(R Z7731 u94 94),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z589,Z4450,Z589,Z589⟩,⟨(R Z1355 u94 94),(R Z5865 u120 120),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2560,Z7156,Z2560,Z2560⟩,Z3432⟩,⟨⟨Z733,Z4602,Z733,Z733⟩,⟨Z1509,Z6729,Z1509,Z1509⟩,⟨(R u101 Z2738 101),(R Z7353 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4166,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z979 91),Z5082,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1843 u40 40),Z6917,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7591 u98 98) u110 110),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4322,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1147 u94 94),Z5197,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2253,Z7007,Z2253,Z2253⟩,⟨Z3246,(R (R Z7757 u98 98) u110 110),Z3246,Z3246⟩⟩,⟨⟨Z617,Z4490,Z617,Z617⟩,⟨(R u91 Z1385 91),(R Z6078 u110 110),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2594,(R Z7205 u98 98),Z2594,Z2594⟩,Z3510⟩,⟨⟨Z780,Z4640,Z780,Z780⟩,⟨(R u27 Z1558 27),(R Z6773 u110 110),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2804 u102 102),(R Z7386 u110 110),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4202,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1028,Z5101,Z1028,Z1028⟩,⟨(R u121 Z2093 121),Z6937,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3096,(R (R (R Z7646 u24 24) u98 98) u110 110),Z3096,Z3096⟩⟩,⟨⟨Z498,Z4372,Z498,Z498⟩,⟨Z1195,(R Z5414 u120 120),Z1195,Z1195⟩,⟨Z2382,Z7035,Z2382,Z2382⟩,⟨Z3279,Z7787,Z3279,Z3279⟩⟩,⟨⟨Z675,Z4524,Z675,Z675⟩,⟨(R u27 Z1403 27),(R Z6460 u24 24),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2649,(R Z7255 u98 98),Z2649,Z2649⟩,Z3577⟩,⟨⟨Z815,(R Z4696 u120 120),Z815,Z815⟩,⟨(R u91 Z1597 91),Z6816,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2881 u24 24),(R Z7440 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z4050⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4244,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1073,Z5129,Z1073,Z1073⟩,⟨(R (R Z2164 u98 98) u110 110),(R Z6961 u98 98),(R (R Z2164 u98 98) u110 110),(R (R Z2164 u98 98) u110 110)⟩,⟨(R u121 Z3143 121),(R Z7682 u24 24),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4412,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5750,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u112 (R u104 Z2469 104) 112),Z7104,(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,⟨Z3335,Z7852,Z3335,Z3335⟩⟩,⟨⟨Z691,(R Z4560 u100 100),Z691,Z691⟩,⟨Z1470,(R Z6562 u98 98),Z1470,Z1470⟩,⟨Z2665,Z7304,Z2665,Z2665⟩,Z3647⟩,⟨⟨Z878,Z4730,Z878,Z878⟩,⟨(R Z1656 u94 94),(R Z6846 u98 98),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2935 121),(R Z7474 u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4138,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z932,Z5064,Z932,Z932⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6895 u110 110),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2974 121),Z7549,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),(R Z4298 u120 120),(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1127,Z5171,Z1127,Z1127⟩,⟨Z2225,(R Z6992 u98 98),Z2225,Z2225⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7737 u98 98),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z595,Z4458,Z595,Z595⟩,⟨(R u27 Z1364 27),Z5872,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2567,(R Z7177 u94 94),Z2567,Z2567⟩,Z3437⟩,⟨⟨Z739,Z4610,Z739,Z739⟩,⟨Z1513,Z6749,Z1513,Z1513⟩,⟨(R u101 Z2746 101),(R Z7358 u98 98),(R u101 Z2746 101),(R u101 Z2746 101)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4174 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,Z5086,Z989,Z989⟩,⟨(R u101 Z1901 101),(R Z6922 u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7596 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z459,Z4336,Z459,Z459⟩,⟨(R Z1169 u24 24),Z5282,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u112 Z2261 112),Z7018,(R u112 Z2261 112),(R u112 Z2261 112)⟩,⟨Z3260,(R Z7761 u98 98),Z3260,Z3260⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R Z4500 u120 120),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1390 91),Z6230,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2621,(R Z7231 u24 24),Z2621,Z2621⟩,Z3517⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z4648,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R u27 Z1565 27),(R Z6782 u94 94),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2813,Z7408,Z2813,Z2813⟩,Z3868⟩⟩,⟨⟨⟨Z141,Z4212,Z141,Z141⟩,⟨Z1035,Z5109,Z1035,Z1035⟩,⟨(R u121 Z2109 121),Z6942,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z3101,(R (R Z7650 u24 24) u98 98),Z3101,Z3101⟩⟩,⟨⟨Z505,Z4380,Z505,Z505⟩,⟨Z1200,Z5443,Z1200,Z1200⟩,⟨(R u112 Z2409 112),Z7049,(R u112 Z2409 112),(R u112 Z2409 112)⟩,⟨Z3294,(R Z7818 u110 110),Z3294,Z3294⟩⟩,⟨⟨Z679,Z4536,Z679,Z679⟩,⟨(R u91 Z1423 91),(R (R Z6496 u94 94) u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2653,Z7276,Z2653,Z2653⟩,Z3598⟩,⟨⟨(R u112 Z819 112),Z4706,(R u112 Z819 112),(R u112 Z819 112)⟩,⟨(R Z1627 u24 24),(R (R Z6823 u24 24) u110 110),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7447 u98 98) u110 110),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z4058⟩⟩,⟨⟨⟨Z247,Z4256,Z247,Z247⟩,⟨Z1093,Z5136,Z1093,Z1093⟩,⟨(R (R Z2168 u98 98) u110 110),Z6968,(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨Z3155,(R (R Z7692 u94 94) u98 98),Z3155,Z3155⟩⟩,⟨⟨(R u91 Z554 91),Z4420,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5757 u100 100) u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u112 (R u104 Z2479 104) 112),(R Z7113 u24 24),(R u112 (R u104 Z2479 104) 112),(R u112 (R u104 Z2479 104) 112)⟩,Z3351⟩,⟨⟨(R Z718 u94 94),(R (R Z4574 u100 100) u120 120),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1495 u94 94),(R Z6660 u110 110),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2677,(R Z7321 u94 94),Z2677,Z2677⟩,Z3713⟩,⟨⟨Z898,(R Z4911 u100 100),Z898,Z898⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6851,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2941 121),(R Z7489 u24 24),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4146,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,Z5070,Z936,Z936⟩,⟨Z1822,(R Z6906 u94 94),Z1822,Z1822⟩,⟨(R u121 Z2978 121),(R (R Z7567 u24 24) u94 94),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z4306,(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨Z1134,Z5182,Z1134,Z1134⟩,⟨Z2232,(R Z6997 u98 98),Z2232,Z2232⟩,⟨Z3232,(R (R Z7748 u98 98) u110 110),Z3232,Z3232⟩⟩,⟨⟨Z606,Z4466,Z606,Z606⟩,⟨(R u27 Z1377 27),Z6016,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2580,Z7184,Z2580,Z2580⟩,Z3446⟩,⟨⟨Z771,Z4618,Z771,Z771⟩,⟨Z1517,(R Z6754 u98 98),Z1517,Z1517⟩,⟨Z2768,Z7365,Z2768,Z2768⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4182,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1012 u24 24),Z5090,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u38 (R u37 Z1910 37) 38),Z6927,(R u38 (R u37 Z1910 37) 38),(R u38 (R u37 Z1910 37) 38)⟩,⟨Z3074,Z7630,Z3074,Z3074⟩⟩,⟨⟨Z478,(R Z4354 u120 120),Z478,Z478⟩,⟨Z1175,(R Z5377 u100 100),Z1175,Z1175⟩,⟨(R Z2273 u100 100),(R Z7022 u110 110),(R Z2273 u100 100),(R Z2273 u100 100)⟩,⟨Z3265,(R Z7767 u98 98),Z3265,Z3265⟩⟩,⟨⟨Z666,Z4508,Z666,Z666⟩,⟨(R u27 Z1395 27),(R Z6310 u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2639,(R (R Z7242 u94 94) u110 110),Z2639,Z2639⟩,Z3563⟩,⟨⟨(R u112 Z807 112),(R Z4680 u120 120),(R u112 Z807 112),(R u112 Z807 112)⟩,⟨(R u91 Z1580 91),Z6797,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7420,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,Z3879⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4220,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1040,Z5113,Z1040,Z1040⟩,⟨Z2130,(R Z6948 u94 94),Z2130,Z2130⟩,⟨(R u57 Z3106 57),(R (R Z7667 u24 24) u110 110),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z509,Z4388,Z509,Z509⟩,⟨Z1232,(R (R Z5547 u100 100) u120 120),Z1232,Z1232⟩,⟨(R u112 Z2415 112),Z7061,(R u112 Z2415 112),(R u112 Z2415 112)⟩,⟨(R u112 Z3302 112),Z7824,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨Z683,Z4544,Z683,Z683⟩,⟨(R u91 Z1427 91),(R Z6536 u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2657,Z7283,Z2657,Z2657⟩,Z3615⟩,⟨⟨(R u112 (R u72 Z823 72) 112),(R Z4714 u120 120),(R u112 (R u72 Z823 72) 112),(R u112 (R u72 Z823 72) 112)⟩,⟨Z1640,(R Z6830 u94 94),Z1640,Z1640⟩,⟨(R u57 Z2923 57),(R Z7452 u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z4066⟩⟩,⟨⟨⟨Z300,Z4268,Z300,Z300⟩,⟨Z1101,Z5140,Z1101,Z1101⟩,⟨Z2191,(R Z6973 u24 24),Z2191,Z2191⟩,⟨Z3173,(R Z7701 u94 94),Z3173,Z3173⟩⟩,⟨⟨Z560,(R Z4430 u100 100),Z560,Z560⟩,⟨Z1324,(R (R Z5779 u100 100) u120 120),Z1324,Z1324⟩,⟨(R u121 Z2516 121),(R (R Z7131 u98 98) u110 110),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3378⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R Z4582 u100 100),(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨Z1501,Z6715,Z1501,Z1501⟩,⟨(R Z2695 u120 120),(R Z7336 u24 24),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3722⟩,⟨⟨Z914,Z4934,Z914,Z914⟩,⟨Z1726,(R Z6863 u110 110),Z1726,Z1726⟩,⟨Z2946,Z7500,Z2946,Z2946⟩,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4124,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,Z5003,Z924,Z924⟩,⟨Z1775,(R Z6871 u110 110),Z1775,Z1775⟩,⟨(R u57 Z2951 57),(R Z7519 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u72 Z331 72),Z4278,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1112,(R Z5152 u100 100),Z1112,Z1112⟩,⟨Z2214,(R Z6981 u24 24),Z2214,Z2214⟩,⟨Z3181,(R (R Z7721 u94 94) u110 110),Z3181,Z3181⟩⟩,⟨⟨Z583,Z4440,Z583,Z583⟩,⟨Z1347,Z5854,Z1347,Z1347⟩,⟨Z2553,(R Z7152 u110 110),Z2553,Z2553⟩,Z3390⟩,⟨⟨Z728,Z4592,Z728,Z728⟩,⟨Z1506,(R Z6725 u110 110),Z1506,Z1506⟩,⟨(R u101 Z2732 101),(R (R Z7347 u94 94) u110 110),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4156,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z971 91),Z5076,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1833,Z6913,Z1833,Z1833⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7578 u94 94) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u72 Z400 72),Z4316,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1144,Z5190,Z1144,Z1144⟩,⟨Z2243,(R Z7003 u110 110),Z2243,Z2243⟩,⟨Z3240,(R (R Z7754 u98 98) u110 110),Z3240,Z3240⟩⟩,⟨⟨Z613,Z4478,Z613,Z613⟩,⟨(R u91 Z1382 91),Z6066,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2591 u98 98),(R Z7196 u110 110),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3488⟩,⟨⟨Z776,(R Z4634 u120 120),Z776,Z776⟩,⟨Z1526,Z6762,Z1526,Z1526⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7383 u110 110),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4192,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1025,(R Z5098 u120 120),Z1025,Z1025⟩,⟨(R u38 (R u37 Z1915 37) 38),Z6933,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨Z3092,(R (R Z7640 u24 24) u94 94),Z3092,Z3092⟩⟩,⟨⟨Z491,Z4364,Z491,Z491⟩,⟨Z1183,(R Z5408 u120 120),Z1183,Z1183⟩,⟨(R u101 Z2322 101),Z7031,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3273,Z7780,Z3273,Z3273⟩⟩,⟨⟨Z672,Z4518,Z672,Z672⟩,⟨(R u27 Z1400 27),Z6414,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2646,(R Z7252 u98 98),Z2646,Z2646⟩,Z3570⟩,⟨⟨(R u112 (R u72 Z812 72) 112),Z4690,(R u112 (R u72 Z812 72) 112),(R u112 (R u72 Z812 72) 112)⟩,⟨(R u91 Z1591 91),Z6813,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2864,(R (R Z7434 u94 94) u98 98),Z2864,Z2864⟩,Z3884⟩⟩,⟨⟨⟨Z181,(R Z4238 u120 120),Z181,Z181⟩,⟨(R (R Z1066 u5 5) u53 53),Z5125,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z2141,Z6958,Z2141,Z2141⟩,⟨(R u121 Z3137 121),(R (R Z7675 u24 24) u110 110),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4406 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u72 Z1241 72),(R Z5747 u120 120),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u112 (R u104 Z2466 104) 112),Z7082,(R u112 (R u104 Z2466 104) 112),(R u112 (R u104 Z2466 104) 112)⟩,⟨Z3320,(R Z7835 u110 110),Z3320,Z3320⟩⟩,⟨⟨Z688,(R Z4554 u100 100),Z688,Z688⟩,⟨Z1455,(R Z6554 u98 98),Z1455,Z1455⟩,⟨Z2662,Z7300,Z2662,Z2662⟩,Z3633⟩,⟨⟨(R u65 Z866 65),Z4724,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1653 u94 94),(R Z6843 u98 98),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2932 121),Z7470,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4084 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4132,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,Z5061,Z929,Z929⟩,⟨Z1811,Z6887,Z1811,Z1811⟩,⟨(R u57 Z2955 57),(R Z7527 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u72 Z385 72),Z4290,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1122,Z5159,Z1122,Z1122⟩,⟨Z2221,(R (R Z6986 u94 94) u110 110),Z2221,Z2221⟩,⟨(R Z3206 u94 94),(R Z7734 u98 98),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z590,Z4452,Z590,Z590⟩,⟨(R Z1356 u94 94),(R Z5869 u120 120),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2562,Z7157,Z2562,Z2562⟩,Z3433⟩,⟨⟨Z735,Z4604,Z735,Z735⟩,⟨Z1510,Z6731,Z1510,Z1510⟩,⟨(R u101 Z2740 101),(R Z7355 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4168,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z980 91),Z5083,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1844 u40 40),Z6918,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7593 u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4324,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1148,(R Z5258 u100 100),Z1148,Z1148⟩,⟨(R u112 Z2255 112),Z7008,(R u112 Z2255 112),(R u112 Z2255 112)⟩,⟨Z3251,(R (R Z7758 u98 98) u110 110),Z3251,Z3251⟩⟩,⟨⟨Z618,Z4492,Z618,Z618⟩,⟨(R u91 Z1387 91),(R Z6080 u110 110),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2600,Z7211,Z2600,Z2600⟩,Z3512⟩,⟨⟨Z783,Z4642,Z783,Z783⟩,⟨(R u27 Z1559 27),Z6774,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7388,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4204,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1029,Z5103,Z1029,Z1029⟩,⟨(R u121 Z2096 121),Z6939,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z3098,(R (R Z7647 u24 24) u98 98),Z3098,Z3098⟩⟩,⟨⟨Z499,Z4374,Z499,Z499⟩,⟨Z1197,Z5431,Z1197,Z1197⟩,⟨Z2401,Z7037,Z2401,Z2401⟩,⟨Z3282,Z7788,Z3282,Z3282⟩⟩,⟨⟨Z676,Z4530,Z676,Z676⟩,⟨(R u27 Z1404 27),(R (R Z6470 u24 24) u110 110),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2650,(R Z7259 u110 110),Z2650,Z2650⟩,Z3578⟩,⟨⟨(R u112 Z816 112),Z4698,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨(R u91 Z1598 91),(R (R Z6819 u24 24) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7443 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z4052⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4246,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1075,Z5132,Z1075,Z1075⟩,⟨(R (R Z2165 u98 98) u110 110),Z6964,(R (R Z2165 u98 98) u110 110),(R (R Z2165 u98 98) u110 110)⟩,⟨(R u121 Z3144 121),(R Z7683 u24 24),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4414,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5751,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u112 (R u104 Z2470 104) 112),(R (R Z7108 u24 24) u98 98),(R u112 (R u104 Z2470 104) 112),(R u112 (R u104 Z2470 104) 112)⟩,Z3337⟩,⟨⟨Z698,(R Z4566 u100 100),Z698,Z698⟩,⟨Z1487,(R Z6564 u98 98),Z1487,Z1487⟩,⟨Z2666,Z7307,Z2666,Z2666⟩,Z3651⟩,⟨⟨Z883,Z4732,Z883,Z883⟩,⟨Z1657,(R Z6847 u98 98),Z1657,Z1657⟩,⟨(R u121 Z2937 121),(R Z7475 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4140,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,Z5065,Z933,Z933⟩,⟨(R Z1817 u103 103),Z6901,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2975 121),(R Z7553 u110 110),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u72 Z390 72),(R Z4300 u120 120),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1128,(R Z5179 u120 120),Z1128,Z1128⟩,⟨Z2226,(R Z6994 u98 98),Z2226,Z2226⟩,⟨(R (R Z3210 u94 94) u110 110),(R Z7738 u98 98),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨Z598,Z4460,Z598,Z598⟩,⟨(R u27 Z1365 27),Z5954,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2568,(R Z7178 u98 98),Z2568,Z2568⟩,Z3439⟩,⟨⟨Z754,Z4612,Z754,Z754⟩,⟨Z1514,Z6750,Z1514,Z1514⟩,⟨Z2753,(R Z7359 u98 98),Z2753,Z2753⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4176 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,Z5087,Z999,Z999⟩,⟨(R u101 Z1902 101),Z6923,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z3052,Z7601,Z3052,Z3052⟩⟩,⟨⟨Z471,Z4346,Z471,Z471⟩,⟨(R Z1170 u24 24),Z5341,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u112 Z2262 112),Z7019,(R u112 Z2262 112),(R u112 Z2262 112)⟩,⟨Z3262,(R Z7763 u98 98),Z3262,Z3262⟩⟩,⟨⟨Z647,Z4502,Z647,Z647⟩,⟨(R u91 Z1391 91),(R Z6254 u98 98),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2626,(R (R Z7232 u24 24) u110 110),Z2626,Z2626⟩,Z3519⟩,⟨⟨(R (R Z802 u8 8) u48 48),Z4674,(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R u27 Z1566 27),(R Z6783 u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2815,(R Z7413 u98 98),Z2815,Z2815⟩,Z3873⟩⟩,⟨⟨⟨Z161,(R Z4214 u100 100),Z161,Z161⟩,⟨Z1036,Z5110,Z1036,Z1036⟩,⟨Z2112,Z6943,Z2112,Z2112⟩,⟨Z3102,(R (R Z7651 u24 24) u98 98),Z3102,Z3102⟩⟩,⟨⟨Z506,(R Z4382 u100 100),Z506,Z506⟩,⟨Z1228,Z5452,Z1228,Z1228⟩,⟨(R u112 Z2411 112),Z7051,(R u112 Z2411 112),(R u112 Z2411 112)⟩,⟨(R u112 Z3296 112),(R Z7819 u110 110),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨Z680,(R Z4538 u120 120),Z680,Z680⟩,⟨(R u91 Z1424 91),(R Z6500 u94 94),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2654,(R Z7279 u110 110),Z2654,Z2654⟩,Z3603⟩,⟨⟨(R u72 Z820 72),Z4708,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R Z1628 u24 24),(R Z6824 u24 24),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u57 Z2915 57),(R Z7448 u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z4060⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z4260,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1094,Z5137,Z1094,Z1094⟩,⟨(R (R Z2169 u98 98) u110 110),Z6970,(R (R Z2169 u98 98) u110 110),(R (R Z2169 u98 98) u110 110)⟩,⟨Z3158,(R (R Z7693 u94 94) u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z555 91),Z4424,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5774 u100 100),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u112 (R u104 Z2481 104) 112),(R Z7121 u94 94),(R u112 (R u104 Z2481 104) 112),(R u112 (R u104 Z2481 104) 112)⟩,Z3353⟩,⟨⟨(R Z719 u110 110),(R (R Z4576 u100 100) u120 120),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1496 u94 94),Z6692,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2682,Z7325,Z2682,Z2682⟩,Z3715⟩,⟨⟨Z901,Z4912,Z901,Z901⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6852,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2942 121),(R Z7490 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4106 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4148,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z941 27),Z5071,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1826,(R Z6907 u98 98),Z1826,Z1826⟩,⟨(R u121 Z2979 121),(R (R Z7568 u24 24) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z4308,(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨Z1137,Z5184,Z1137,Z1137⟩,⟨Z2233,(R Z6998 u98 98),Z2233,Z2233⟩,⟨Z3233,(R Z7749 u98 98),Z3233,Z3233⟩⟩,⟨⟨Z607,Z4468,Z607,Z607⟩,⟨(R u91 Z1378 91),Z6044,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2582,Z7186,Z2582,Z2582⟩,Z3469⟩,⟨⟨Z772,Z4620,Z772,Z772⟩,⟨Z1518,Z6755,Z1518,Z1518⟩,⟨Z2771,Z7366,Z2771,Z2771⟩,Z3830⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4184,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z1014 u24 24),Z5091,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u38 (R u37 Z1911 37) 38),Z6928,(R u38 (R u37 Z1911 37) 38),(R u38 (R u37 Z1911 37) 38)⟩,⟨Z3075,Z7631,Z3075,Z3075⟩⟩,⟨⟨Z481,(R Z4356 u120 120),Z481,Z481⟩,⟨Z1176,(R (R Z5378 u100 100) u120 120),Z1176,Z1176⟩,⟨(R u101 Z2313 101),(R Z7023 u110 110),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3266,(R Z7776 u110 110),Z3266,Z3266⟩⟩,⟨⟨Z668,Z4510,Z668,Z668⟩,⟨(R u27 Z1396 27),(R Z6328 u110 110),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2641,(R Z7244 u94 94),Z2641,Z2641⟩,Z3564⟩,⟨⟨(R u72 Z808 72),Z4682,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u91 Z1584 91),Z6802,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7424 u24 24) u98 98),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3880⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4222,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1041,Z5114,Z1041,Z1041⟩,⟨Z2132,(R Z6949 u98 98),Z2132,Z2132⟩,⟨(R u57 Z3112 57),(R Z7669 u24 24),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z510,Z4392,Z510,Z510⟩,⟨(R u72 Z1233 72),Z5578,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u112 Z2418 112),Z7067,(R u112 Z2418 112),(R u112 Z2418 112)⟩,⟨Z3303,Z7825,Z3303,Z3303⟩⟩,⟨⟨Z684,Z4546,Z684,Z684⟩,⟨(R u91 Z1428 91),(R Z6542 u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2658,Z7285,Z2658,Z2658⟩,Z3616⟩,⟨⟨Z830,(R Z4716 u120 120),Z830,Z830⟩,⟨Z1641,(R (R Z6833 u94 94) u110 110),Z1641,Z1641⟩,⟨(R u57 Z2924 57),(R Z7455 u110 110),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z4070⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z4270,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1102,Z5145,Z1102,Z1102⟩,⟨Z2193,(R Z6975 u24 24),Z2193,Z2193⟩,⟨Z3174,(R (R Z7712 u94 94) u110 110),Z3174,Z3174⟩⟩,⟨⟨Z565,(R Z4432 u100 100),Z565,Z565⟩,⟨Z1328,(R Z5780 u100 100),Z1328,Z1328⟩,⟨(R u121 Z2529 121),(R Z7132 u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3382⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R Z4584 u100 100),(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨Z1502,(R Z6719 u24 24),Z1502,Z1502⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R Z7337 u24 24) u110 110),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3750⟩,⟨⟨Z916,Z4957,Z916,Z916⟩,⟨(R Z1736 u33 33),Z6864,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u57 Z2947 57),(R (R Z7502 u24 24) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4126,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z925,(R Z5012 u100 100),Z925,Z925⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6872 u110 110),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u57 Z2952 57),(R Z7521 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u72 Z334 72),Z4280,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1113,(R (R Z5153 u100 100) u120 120),Z1113,Z1113⟩,⟨Z2217,(R (R Z6982 u94 94) u98 98),Z2217,Z2217⟩,⟨Z3186,(R (R Z7722 u94 94) u110 110),Z3186,Z3186⟩⟩,⟨⟨Z587,Z4446,Z587,Z587⟩,⟨Z1353,(R Z5857 u120 120),Z1353,Z1353⟩,⟨Z2554,Z7153,Z2554,Z2554⟩,Z3412⟩,⟨⟨Z731,Z4598,Z731,Z731⟩,⟨Z1507,Z6726,Z1507,Z1507⟩,⟨(R u101 Z2734 101),(R Z7349 u94 94),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4158,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z973 91),(R Z5078 u100 100),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1834,Z6915,Z1834,Z1834⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7585 u94 94),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4318,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1145 u94 94),Z5191,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u112 Z2250 112),Z7004,(R u112 Z2250 112),(R u112 Z2250 112)⟩,⟨Z3241,(R (R Z7755 u98 98) u110 110),Z3241,Z3241⟩⟩,⟨⟨Z614,Z4480,Z614,Z614⟩,⟨(R u91 Z1383 91),Z6073,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2592 u98 98),Z7197,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3508⟩,⟨⟨Z777,(R Z4636 u120 120),Z777,Z777⟩,⟨Z1553,(R Z6768 u94 94),Z1553,Z1553⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z7384 u110 110),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4194,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1026,Z5099,Z1026,Z1026⟩,⟨Z2064,(R Z6935 u94 94),Z2064,Z2064⟩,⟨Z3094,(R (R Z7643 u24 24) u98 98),Z3094,Z3094⟩⟩,⟨⟨Z495,Z4366,Z495,Z495⟩,⟨Z1189,Z5409,Z1189,Z1189⟩,⟨(R Z2325 u110 110),Z7033,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3275,(R Z7782 u110 110),Z3275,Z3275⟩⟩,⟨⟨Z673,Z4520,Z673,Z673⟩,⟨(R u27 Z1401 27),(R (R Z6454 u24 24) u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2647,(R Z7253 u98 98),Z2647,Z2647⟩,Z3572⟩,⟨⟨(R u112 Z813 112),Z4692,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨(R u91 Z1592 91),Z6814,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2870,(R Z7437 u94 94),Z2870,Z2870⟩,Z3885⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4240 u120 120),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R Z1068 u5 5) u53 53),Z5127,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z2147,(R Z6959 u24 24),Z2147,Z2147⟩,⟨(R u121 Z3138 121),(R (R Z7676 u24 24) u110 110),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4408 u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u72 Z1244 72),(R Z5748 u120 120),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u112 Z2467 112),Z7092,(R u112 Z2467 112),(R u112 Z2467 112)⟩,⟨Z3331,(R Z7839 u110 110),Z3331,Z3331⟩⟩,⟨⟨Z689,(R Z4556 u100 100),Z689,Z689⟩,⟨Z1461,(R Z6556 u98 98),Z1461,Z1461⟩,⟨Z2663,(R Z7301 u110 110),Z2663,Z2663⟩,Z3642⟩,⟨⟨(R u65 Z868 65),Z4726,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R Z1654 u94 94),(R Z6844 u98 98),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2933 121),Z7472,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4134,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z930,Z5062,Z930,Z930⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6891 u98 98),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u57 Z2956 57),(R Z7528 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4292,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1124,Z5163,Z1124,Z1124⟩,⟨Z2222,(R Z6988 u94 94),Z2222,Z2222⟩,⟨(R (R Z3207 u94 94) u110 110),(R (R Z7735 u98 98) u110 110),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨Z591,(R Z4454 u120 120),Z591,Z591⟩,⟨Z1357,(R Z5870 u120 120),Z1357,Z1357⟩,⟨Z2563,Z7173,Z2563,Z2563⟩,Z3434⟩,⟨⟨Z737,(R Z4606 u120 120),Z737,Z737⟩,⟨Z1511,(R Z6738 u98 98),Z1511,Z1511⟩,⟨(R u101 Z2742 101),(R (R Z7356 u98 98) u110 110),(R u101 Z2742 101),(R u101 Z2742 101)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4170,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z982 91),(R Z5084 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1898 101),(R Z6920 u24 24),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7594 u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4328,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1160,(R Z5269 u100 100),Z1160,Z1160⟩,⟨(R u112 Z2256 112),(R Z7016 u110 110),(R u112 Z2256 112),(R u112 Z2256 112)⟩,⟨Z3258,(R Z7759 u98 98),Z3258,Z3258⟩⟩,⟨⟨Z621,Z4496,Z621,Z621⟩,⟨(R u91 Z1388 91),Z6088,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2616,Z7225,Z2616,Z2616⟩,Z3514⟩,⟨⟨Z789,Z4644,Z789,Z789⟩,⟨(R u27 Z1560 27),Z6775,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2806,Z7396,Z2806,Z2806⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4206,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1030,Z5106,Z1030,Z1030⟩,⟨(R u121 Z2102 121),(R Z6940 u110 110),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3099,(R (R Z7648 u24 24) u98 98),Z3099,Z3099⟩⟩,⟨⟨Z501,Z4376,Z501,Z501⟩,⟨Z1198,Z5432,Z1198,Z1198⟩,⟨(R (R (R Z2404 u39 39) u45 45) u48 48),Z7038,(R (R (R Z2404 u39 39) u45 45) u48 48),(R (R (R Z2404 u39 39) u45 45) u48 48)⟩,⟨Z3291,Z7791,Z3291,Z3291⟩⟩,⟨⟨Z677,Z4532,Z677,Z677⟩,⟨(R u91 Z1421 91),(R Z6480 u24 24),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2651,Z7263,Z2651,Z2651⟩,Z3589⟩,⟨⟨(R u72 Z817 72),Z4700,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1606,(R Z6820 u24 24),Z1606,Z1606⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7444 u98 98),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z4054⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4248,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1089,(R Z5134 u120 120),Z1089,Z1089⟩,⟨(R Z2166 u110 110),(R Z6965 u110 110),(R Z2166 u110 110),(R Z2166 u110 110)⟩,⟨(R u121 Z3149 121),(R (R Z7690 u94 94) u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4416,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5752,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u112 Z2471 112),(R Z7111 u24 24),(R u112 Z2471 112),(R u112 Z2471 112)⟩,Z3339⟩,⟨⟨Z702,(R Z4568 u100 100),Z702,Z702⟩,⟨Z1493,Z6588,Z1493,Z1493⟩,⟨Z2667,(R Z7310 u98 98),Z2667,Z2667⟩,Z3658⟩,⟨⟨Z894,Z4904,Z894,Z894⟩,⟨(R Z1658 u94 94),Z6849,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2939 121),(R Z7476 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4142,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,Z5067,Z934,Z934⟩,⟨Z1820,Z6902,Z1820,Z1820⟩,⟨(R u121 Z2976 121),Z7564,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u72 Z391 72),Z4302,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1131,Z5180,Z1131,Z1131⟩,⟨Z2227,(R (R Z6995 u98 98) u110 110),Z2227,Z2227⟩,⟨Z3211,(R Z7739 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z604,Z4462,Z604,Z604⟩,⟨(R u27 Z1371 27),(R Z5990 u98 98),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2574,(R Z7182 u110 110),Z2574,Z2574⟩,Z3441⟩,⟨⟨Z761,Z4614,Z761,Z761⟩,⟨Z1515,(R Z6752 u24 24),Z1515,Z1515⟩,⟨Z2764,(R Z7360 u98 98),Z2764,Z2764⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4178,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1005,Z5088,Z1005,Z1005⟩,⟨(R u101 Z1903 101),Z6925,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z3069,(R Z7619 u110 110),Z3069,Z3069⟩⟩,⟨⟨Z472,Z4348,Z472,Z472⟩,⟨(R Z1172 u24 24),(R Z5373 u100 100),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2265,Z7020,Z2265,Z2265⟩,⟨Z3263,(R Z7764 u98 98),Z3263,Z3263⟩⟩,⟨⟨Z656,Z4504,Z656,Z656⟩,⟨(R u91 Z1392 91),(R Z6256 u98 98),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2627,(R Z7236 u24 24),Z2627,Z2627⟩,Z3536⟩,⟨⟨(R (R Z803 u8 8) u48 48),Z4676,(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R u27 Z1571 27),(R Z6787 u110 110),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2824,Z7416,Z2824,Z2824⟩,Z3874⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4216 u100 100),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1037,(R Z5111 u120 120),Z1037,Z1037⟩,⟨Z2117,Z6946,Z2117,Z2117⟩,⟨Z3103,(R Z7653 u24 24),Z3103,Z3103⟩⟩,⟨⟨Z507,(R Z4384 u100 100),Z507,Z507⟩,⟨Z1229,Z5462,Z1229,Z1229⟩,⟨(R u112 Z2412 112),(R Z7056 u24 24),(R u112 Z2412 112),(R u112 Z2412 112)⟩,⟨Z3297,(R Z7820 u110 110),Z3297,Z3297⟩⟩,⟨⟨Z681,(R Z4540 u120 120),Z681,Z681⟩,⟨(R u91 Z1425 91),(R (R Z6512 u94 94) u110 110),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2655,(R Z7281 u110 110),Z2655,Z2655⟩,Z3613⟩,⟨⟨(R u112 (R u72 Z821 72) 112),(R Z4710 u120 120),(R u112 (R u72 Z821 72) 112),(R u112 (R u72 Z821 72) 112)⟩,⟨Z1629,(R Z6826 u24 24),Z1629,Z1629⟩,⟨(R u57 Z2916 57),(R Z7450 u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4062⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4264,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1095,(R Z5138 u100 100),Z1095,Z1095⟩,⟨Z2170,(R (R Z6971 u24 24) u94 94),Z2170,Z2170⟩,⟨Z3166,(R (R Z7694 u94 94) u98 98),Z3166,Z3166⟩⟩,⟨⟨(R u91 Z557 91),Z4426,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5775 u100 100) u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u112 (R Z2484 u110 110) 112),(R Z7127 u94 94),(R u112 (R Z2484 u110 110) 112),(R u112 (R Z2484 u110 110) 112)⟩,Z3372⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R Z4578 u100 100),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R Z1498 u94 94),Z6696,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2688,Z7329,Z2688,Z2688⟩,Z3716⟩,⟨⟨Z908,Z4928,Z908,Z908⟩,⟨(R u38 Z1723 38),Z6853,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u121 Z2944 121),(R Z7491 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4108 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4150 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z945 27),Z5072,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1827,Z6910,Z1827,Z1827⟩,⟨(R u121 Z2980 121),(R Z7571 u24 24),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z4310,(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨Z1140,(R Z5187 u120 120),Z1140,Z1140⟩,⟨Z2237,(R Z6999 u98 98),Z2237,Z2237⟩,⟨Z3234,(R Z7750 u98 98),Z3234,Z3234⟩⟩,⟨⟨Z609,Z4470,Z609,Z609⟩,⟨(R u91 Z1379 91),(R Z6060 u94 94),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2585,(R Z7190 u24 24),Z2585,Z2585⟩,Z3470⟩,⟨⟨Z773,Z4626,Z773,Z773⟩,⟨Z1519,(R Z6758 u110 110),Z1519,Z1519⟩,⟨(R u38 Z2772 38),Z7368,(R u38 Z2772 38),(R u38 Z2772 38)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4186,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1015 u24 24),(R Z5092 u100 100),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u38 (R u37 Z1912 37) 38),Z6930,(R u38 (R u37 Z1912 37) 38),(R u38 (R u37 Z1912 37) 38)⟩,⟨Z3076,(R (R (R Z7633 u24 24) u94 94) u98 98),Z3076,Z3076⟩⟩,⟨⟨Z482,Z4358,Z482,Z482⟩,⟨Z1177,(R Z5379 u100 100),Z1177,Z1177⟩,⟨(R u101 Z2316 101),(R Z7024 u110 110),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3268,Z7777,Z3268,Z3268⟩⟩,⟨⟨Z669,Z4512,Z669,Z669⟩,⟨(R u27 Z1397 27),(R Z6364 u98 98),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2642,(R Z7248 u98 98),Z2642,Z2642⟩,Z3566⟩,⟨⟨Z809,Z4684,Z809,Z809⟩,⟨(R u91 Z1585 91),Z6804,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z7427 u24 24),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4224,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1042,Z5115,Z1042,Z1042⟩,⟨Z2135,Z6952,Z2135,Z2135⟩,⟨(R u57 Z3118 57),(R Z7671 u24 24),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z511,Z4398,Z511,Z511⟩,⟨(R u72 Z1235 72),Z5580,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2420,(R Z7072 u98 98),Z2420,Z2420⟩,⟨(R u112 Z3306 112),Z7827,(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩,⟨⟨Z685,Z4548,Z685,Z685⟩,⟨(R u91 Z1429 91),(R (R Z6546 u98 98) u110 110),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2659,(R Z7295 u24 24),Z2659,Z2659⟩,Z3617⟩,⟨⟨(R u1 Z836 1),(R Z4718 u120 120),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1642,(R Z6835 u94 94),Z1642,Z1642⟩,⟨(R u57 Z2926 57),Z7457,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4078⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4272,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1103,Z5146,Z1103,Z1103⟩,⟨Z2194,(R (R Z6976 u24 24) u110 110),Z2194,Z2194⟩,⟨Z3178,(R (R Z7718 u94 94) u110 110),Z3178,Z3178⟩⟩,⟨⟨Z576,Z4434,Z576,Z576⟩,⟨Z1329,(R (R Z5783 u100 100) u120 120),Z1329,Z1329⟩,⟨(R u121 Z2532 121),(R Z7133 u98 98),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3384⟩,⟨⟨Z724,(R Z4586 u100 100),Z724,Z724⟩,⟨Z1503,(R Z6721 u98 98),Z1503,Z1503⟩,⟨(R (R Z2698 u100 100) u120 120),(R Z7338 u24 24),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3754⟩,⟨⟨Z918,Z4970,Z918,Z918⟩,⟨Z1765,Z6865,Z1765,Z1765⟩,⟨(R u57 Z2948 57),(R (R Z7506 u24 24) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4116⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26252 ok26252)
