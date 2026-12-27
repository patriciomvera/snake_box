import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s33066 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 140748897910826) (lf 57349)) (node (lf 1335331) (lf 9329049644) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 1117018059967332380) (lf 12953575583) (lf 12953575583)) (node (lf 15772442787) (lf 1933491) (lf 15772442787) (lf 15772442787))) (node (node (lf 10268778629) (lf 3522871) (lf 10268778629) (lf 10268778629)) (node (lf 128105521160357) (lf 1035933476740448320) (lf 128105521160357) (lf 128105521160357)) (node (lf 5973286921) (lf 963862686750916648) (lf 5973286921) (lf 5973286921)) (node (lf 136904835915945) (lf 10335911962) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 810731505810817156) (lf 3506553) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 62126769446959) (lf 1117019160754192486) (lf 62126769446959) (lf 62126769446959)) (node (lf 122610110881943) (lf 9150449853951027707962) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056371) (lf 103363622961166) (lf 2056371) (lf 2056371))) (node (node (lf 981886983751221386) (lf 125353654517788) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 3825541145) (lf 864783491727163420) (lf 3825541145) (lf 3825541145)) (node (lf 16846151899) (lf 806237800914829320) (lf 16846151899) (lf 16846151899)) (node (lf 17248985325) (lf 7969759136447480545306) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 1204363) (lf 3277077) (lf 14765490236) (lf 1204363)) (node (lf 88255274414894044227608610) (lf 95666840666158) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 96718788228421268288176160) (lf 7084333437505344225310) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1099008066820260004) (lf 5460875831733246869512) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10671480967) (lf 3260741) (lf 10671480967) (lf 10671480967)) (node (lf 1342104577746755618) (lf 109960491827272) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1695883) (lf 1008905279020367916) (lf 1695883) (lf 1695883)) (node (lf 16846282987) (lf 129753379078180) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546503) (lf 756688309610414104) (lf 10671546503) (lf 10671546503)) (node (lf 483379) (lf 954846689523630104) (lf 483379) (lf 483379)) (node (lf 66526963769431) (lf 9150539929242110165056) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007269) (lf 6936669407425293664276) (lf 2007269) (lf 2007269))) (node (node (lf 86441664369572614550798358) (lf 878307491057238046) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 67624059232299) (lf 900815587817930780) (lf 67624059232299) (lf 67624059232299)) (node (lf 1576312652513853470) (lf 135804182691928) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 2089087) (lf 8191093047033168429088) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074084997) (lf 3244321) (lf 122060286967896) (lf 11074084997)) (node (lf 1368103) (lf 1035926879670681652) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595480224) (lf 9150620975343705309214) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076843046387410583718) (lf 96766150443016) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 87970460827784) (lf 3277145) (lf 87970460827784) (lf 87970460827784)) (node (lf 61026049810447) (lf 1117009268907638868) (lf 61026049810447) (lf 61026049810447)) (node (lf 14295916691) (lf 136347495825452) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452495) (lf 120959567757382) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 84122774184073) (lf 1008913529116033048) (lf 84122774184073) (lf 84122774184073)) (node (lf 134702322458773) (lf 7822284261949826400280) (lf 134702322458773) (lf 134702322458773)) (node (lf 103972048137830297449857048) (lf 9150593976835685220424) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 113643749955258445950943288) (lf 6936741465019331723284) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8191075032088930599054) (lf 107213658357800) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9224218816401005428890) (lf 900822184887795740) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9371954918371161194702) (lf 1044916485397217300) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9408965512754617893054) (lf 130852622024736) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355901063) (lf 3326251) (lf 15973843054) (lf 13355901063)) (node (lf 57727649128485) (lf 102263910432826) (lf 57727649128485) (lf 57727649128485)) (node (lf 113812943986823) (lf 7084387486198430908456) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129454227497) (lf 9530605582) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 15944596496403) (lf 3244399) (lf 15944596496403) (lf 15944596496403)) (node (lf 131404458746027) (lf 123154631360608) (lf 131404458746027) (lf 131404458746027)) (node (lf 134705007206549) (lf 9371810779537410097204) (lf 134705007206549) (lf 134705007206549)) (node (lf 958563) (lf 1044957168736731230) (lf 958563) (lf 958563))) (node (node (lf 7969822190145161576596) (lf 95666840125468) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466519) (lf 9371954879332323426328) (lf 1466519) (lf 1466519)) (node (lf 136903762026649) (lf 1117010363386036310) (lf 136903762026649) (lf 136903762026649)) (node (lf 8523833403) (lf 15838904340) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625612834976808796184) (lf 1116999921246863400) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557187765) (lf 109958679560220) (lf 106115557187765) (lf 106115557187765)) (node (lf 141302345490649) (lf 1112519961656279088) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304358772929) (lf 15839035428) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 286727) (lf 3260681) (lf 1062952877964099632) (lf 286727)) (node (lf 15235063971) (lf 139647305891884) (lf 15235063971) (lf 15235063971)) (node (lf 17114325179) (lf 136347495825436) (lf 17114325179) (lf 17114325179)) (node (lf 7047258149) (lf 16577839214) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261243017) (lf 3178813) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160329) (lf 1116999922857476160) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502125705) (lf 8486529186987256873000) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108474212521) (lf 1044919785341386778) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 954862087049461892) (lf 3416479) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 62126769446953) (lf 136348770959472) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976533143) (lf 1116994970223247418) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 8560181040999756775438) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537051025429) (lf 9329049628) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416622761) (lf 1035920280117379100) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675162) (lf 1112516660436992008) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17248919741) (lf 8560181047596826542106) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 1597587) (lf 3408153) (lf 130854501072956) (lf 1597587)) (node (lf 99517145063587) (lf 878304193998700596) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197744801) (lf 9371756724247253647390) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029808365639) (lf 81372987424776) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7600842271574514024582) (lf 3211591) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1053944579064422538) (lf 1144024265844047944) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1794187) (lf 900822184887795756) (lf 1794187) (lf 1794187)) (node (lf 15906726117) (lf 999892585160622122) (lf 15906726117) (lf 15906726117))) (node (node (lf 1253401) (lf 810731505138958360) (lf 1253401) (lf 1253401)) (node (lf 1466515) (lf 756688303235072024) (lf 1466515) (lf 1466515)) (node (lf 66526426882073) (lf 9150593972437638709312) (lf 66526426882073) (lf 66526426882073)) (node (lf 16443547829) (lf 8781343814799604269076) (lf 16443547829) (lf 16443547829))) (node (node (lf 105014166282395) (lf 963857191004717086) (lf 105014166282395) (lf 105014166282395)) (node (lf 94905178124558541550665770) (lf 1144009971319816220) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025162959) (lf 127555362455656) (lf 123710025162959) (lf 123710025162959)) (node (lf 115457138711701987074490430) (lf 96767761055776) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1105927) (lf 3227941) (lf 140751984918616) (lf 1105927)) (node (lf 11745435815) (lf 1116999922052169780) (lf 11745435815) (lf 11745435815)) (node (lf 1728707) (lf 837761893560320040) (lf 1728707) (lf 1728707)) (node (lf 62129454243941) (lf 8560181037701221892104) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 96767761809544) (lf 3244383) (lf 96767761809544) (lf 96767761809544)) (node (lf 97318524510375) (lf 1008923977362178134) (lf 97318524510375) (lf 97318524510375)) (node (lf 8043744303020015894674) (lf 864786793483468846) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1144045712696983726) (lf 1802380) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 119307280507017) (lf 83572212760600) (lf 119307280507017) (lf 119307280507017)) (node (lf 9002839869819446395028) (lf 8265042148516679974936) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441764505) (lf 1035937872975020104) (lf 119311441764505) (lf 119311441764505)) (node (lf 136905641238745) (lf 96766955749396) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8191210140077751713934) (lf 878304193193394216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222026797) (lf 1144016568389681180) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918370892693662) (lf 12013797408) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023808577) (lf 1062977066146529312) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 22541666164743) (lf 3211569) (lf 1071978771869712478) (lf 22541666164743)) (node (lf 89464347826477860678582308) (lf 1144016569262653498) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7896134315035445444742) (lf 837761897184313384) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642313) (lf 693635715870965780) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46731190542357) (lf 3441009) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010555477762724118670) (lf 1144037459983581280) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1098997070630109332) (lf 9150539922645040398388) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 111830139851395718072385586) (lf 5682263785514463297550) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269787) (lf 102263909990428) (lf 1269787) (lf 1269787)) (node (lf 1368215) (lf 810734797835190300) (lf 1368215) (lf 1368215)) (node (lf 136903761928345) (lf 1144037459111051360) (lf 136903761928345) (lf 136903761928345)) (node (lf 2056379) (lf 8560289130689348747284) (lf 2056379) (lf 2056379))) (node (node (lf 10625756967207516225560) (lf 107214463729708) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 105565801365684) (lf 116555749425180) (lf 105565801365684) (lf 105565801365684)) (node (lf 141302345474209) (lf 13289021510) (lf 141302345474209) (lf 141302345474209)) (node (lf 1157564758855778496) (lf 96768432144426) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 122057602613296) (lf 1138821)) (node (lf 8338730055520019054755) (lf 900815592314437678) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9371810785588751483038) (lf 6420223629252828135454) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 130307497681061) (lf 135805257089128) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1269899) (lf 3350935) (lf 1269899) (lf 1269899)) (node (lf 8560118005452542083208) (lf 954873085252239432) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 118760746303624) (lf 9150620980841263448104) (lf 118760746303624) (lf 118760746303624)) (node (lf 1049465172316979368) (lf 10738565152) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5838675991) (lf 3441023) (lf 5838675991) (lf 5838675991)) (node (lf 11216124835161333678124) (lf 1144050654123114616) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9076798002144061472918) (lf 8265042170506912530496) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121131061) (lf 127552879132686) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022454287) (lf 139647305891868) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526425) (lf 102258474057756) (lf 12953526425) (lf 12953526425)) (node (lf 15101305045) (lf 135801095684138) (lf 15101305045) (lf 15101305045)) (node (lf 16443482301) (lf 127553684439066) (lf 16443482301) (lf 16443482301)))) (node (node (node (lf 1409359877) (lf 3195163) (lf 118760544075846) (lf 1409359877)) (node (lf 125905424130181) (lf 900827139937992756) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197728417) (lf 9150449838557864919070) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108608643271) (lf 8781316786604770230280) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10805698697) (lf 3342663) (lf 10805698697) (lf 10805698697)) (node (lf 33538393350187) (lf 1008922874092453972) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040714439) (lf 1144019866924613676) (lf 16040714439) (lf 16040714439)) (node (lf 62129856897071) (lf 972874285931233328) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 48929945329673) (lf 878307490654584856) (lf 48929945329673) (lf 48929945329673)) (node (lf 93089501971846011145191444) (lf 864774695634173976) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 66526426865737) (lf 1035933474928508992) (lf 66526426865737) (lf 66526426865737)) (node (lf 974951) (lf 8191075026037589147668) (lf 974951) (lf 974951))) (node (node (lf 122606352326799) (lf 1026907585788018718) (lf 122606352326799) (lf 122606352326799)) (node (lf 103916399583387) (lf 954862082686615580) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025097375) (lf 806237801317482510) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304358887615) (lf 1062952876890357792) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4764852231) (lf 3424553) (lf 15973711982) (lf 4764852231)) (node (lf 11745419399) (lf 878307492936286266) (lf 11745419399) (lf 11745419399)) (node (lf 6778691657) (lf 1035920280117411880) (lf 6778691657) (lf 6778691657)) (node (lf 66528037642343) (lf 127552476479496) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5570207763) (lf 3490145) (lf 5570207763) (lf 5570207763)) (node (lf 97318524477583) (lf 117657073221718) (lf 97318524477583) (lf 97318524477583)) (node (lf 7852433429) (lf 8264979113515059462196) (lf 7852433429) (lf 7852433429)) (node (lf 9372022478413690945710) (lf 15973056622) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 119307280490633) (lf 1143997877564981272) (lf 119307280490633) (lf 119307280490633)) (node (lf 93696104730989123072213014) (lf 7896161310237346398232) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 136903762043081) (lf 8265105231896812109908) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956185273) (lf 8560136008302017871892) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 53328528793629) (lf 900827139132686376) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064438813) (lf 1008911876090232860) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690018337) (lf 129754385907748) (lf 53332690018337) (lf 53332690018337)) (node (lf 70926621089889) (lf 990888686051000356) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 9740205152082650513412) (lf 3375413) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318121824421) (lf 954868683447631936) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 864783494948585512) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820872) (lf 120956212314132) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 83418980732527781374738436) (lf 3359091) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781505959783715618958) (lf 125353654616164) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232775721031) (lf 9150593965840568942644) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007251) (lf 8781316789903305113614) (lf 2007251) (lf 2007251))) (node (node (lf 1270046982769180699) (lf 109960491499548) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1515577) (lf 1008893184392282140) (lf 1515577) (lf 1515577)) (node (lf 9150562459341049888920) (lf 1117018059967430756) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16846250171) (lf 7305631313796454940698) (lf 16846250171) (lf 16846250171))) (node (node (lf 12953329823) (lf 107215269134380) (lf 12953329823) (lf 12953329823)) (node (lf 8523358271) (lf 1117010363385823260) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214430691488) (lf 1802291) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3260675) (lf 8781496949281563050026) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138823) (lf 3326223) (lf 140749300564016) (lf 1138823)) (node (lf 55528357437477) (lf 1008901983371526190) (lf 55528357437477) (lf 55528357437477)) (node (lf 70922862567457) (lf 756691606333358110) (lf 70922862567457) (lf 70922862567457)) (node (lf 134706081079461) (lf 9396355080) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 148436083138566) (lf 3522881) (lf 148436083138566) (lf 148436083138566)) (node (lf 32438747504683) (lf 1026930675532202056) (lf 32438747504683) (lf 32438747504683)) (node (lf 127557845983368) (lf 837768490630152236) (lf 127557845983368) (lf 127557845983368)) (node (lf 15906726115) (lf 1071944681640542240) (lf 15906726115) (lf 15906726115))) (node (node (lf 10268893319) (lf 3178881) (lf 10268893319) (lf 10268893319)) (node (lf 12953460911) (lf 83565836730392) (lf 12953460911) (lf 12953460911)) (node (lf 48934106603593) (lf 9371846814931498893376) (lf 48934106603593) (lf 48934106603593)) (node (lf 2040053) (lf 1062968268845416462) (lf 2040053) (lf 2040053))) (node (node (lf 52229017165839) (lf 878297595452440606) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711622809) (lf 125351036813340) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001951) (lf 1146931) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153058959936684220) (lf 1044956070164627482) (lf 1153058959936684220) (lf 1153058959936684220)))) (node (node (node (lf 172037) (lf 3490079) (lf 15839313990) (lf 172037)) (node (lf 1026913085091496068) (lf 1008905281906409524) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 141300197630113) (lf 1008893185466564638) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526599) (lf 990882087102087176) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879424137) (lf 3408215) (lf 11879424137) (lf 11879424137)) (node (lf 26941189349391) (lf 1035944471856726100) (lf 26941189349391) (lf 26941189349391)) (node (lf 16040714383) (lf 1117015860944044076) (lf 16040714383) (lf 16040714383)) (node (lf 1648386740367253550) (lf 120958896668732) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 84628054252196339615170568) (lf 954870333587488792) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103916265447589) (lf 7084360455804573614104) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287234073) (lf 954873079682203720) (lf 53332287234073) (lf 53332287234073)) (node (lf 2023655) (lf 90169885884436) (lf 2023655) (lf 2023655))) (node (node (lf 122606218076303) (lf 107212987826206) (lf 122606218076303) (lf 122606218076303)) (node (lf 138001260044443) (lf 98963563118620) (lf 138001260044443) (lf 138001260044443)) (node (lf 140202699579599) (lf 738671710735466516) (lf 140202699579599) (lf 140202699579599)) (node (lf 9445881521099734106334) (lf 14765260832) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13355786375) (lf 3195179) (lf 130856782774366) (lf 13355786375)) (node (lf 1384489) (lf 963872584167505978) (lf 1384489) (lf 1384489)) (node (lf 56630687899719) (lf 8412499016312405999656) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500754985) (lf 1044956068956667912) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403111059) (lf 3211625) (lf 10403111059) (lf 10403111059)) (node (lf 131403519221903) (lf 1144031966183538774) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510330785941) (lf 7822284277342989189172) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926084153393) (lf 129756868739160) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 119309428072601) (lf 92368305192988) (lf 119309428072601) (lf 119309428072601)) (node (lf 1515671) (lf 8265105198911463276568) (lf 1515671) (lf 1515671)) (node (lf 136904298930389) (lf 1008923971792142422) (lf 136904298930389) (lf 136904298930389)) (node (lf 9445854497302812229816) (lf 118757188632596) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 35736342732825) (lf 1035935127954047016) (lf 35736342732825) (lf 35736342732825)) (node (lf 33538661785629) (lf 1116998268757737500) (lf 33538661785629) (lf 33538661785629)) (node (lf 1585337444088872992) (lf 1071955129014272042) (lf 1585337444088872992) (lf 1585337444088872992)) (node (lf 116061638510494949099438144) (lf 118758262374436) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 10268778631) (lf 3522869) (lf 10268778631) (lf 10268778631)) (node (lf 101716705222821) (lf 1008911878976176192) (lf 101716705222821) (lf 101716705222821)) (node (lf 57730333745223) (lf 8486403086197690269736) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835916005) (lf 1153002877863591956) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 83418980840616371656237060) (lf 3408249) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737416622125) (lf 1144039659006836836) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215052822) (lf 1144013269855240244) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023635) (lf 93468018163726) (lf 2023635) (lf 2023635))) (node (node (lf 120409073901723) (lf 117657073008668) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639541) (lf 1144001175226662940) (lf 8120639541) (lf 8120639541)) (node (lf 14832853203) (lf 1144050653250650224) (lf 14832853203) (lf 14832853203)) (node (lf 17249034429) (lf 90170288537626) (lf 17249034429) (lf 17249034429))) (node (node (lf 15100813465) (lf 123154631229484) (lf 15100813465) (lf 15100813465)) (node (lf 8523341871) (lf 1117015860944044060) (lf 8523341871) (lf 8523341871)) (node (lf 15772459235) (lf 14899634270) (lf 15772459235) (lf 15772459235)) (node (lf 3449251) (lf 122057199960106) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 1044956071238369322) (lf 155653)) (node (lf 2885984291) (lf 13087146028) (lf 2885984291) (lf 2885984291)) (node (lf 17114341567) (lf 126451354222620) (lf 17114341567) (lf 17114341567)) (node (lf 8634112179769926238370) (lf 1933431) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 11342651529) (lf 3359035) (lf 11342651529) (lf 11342651529)) (node (lf 128104447385737) (lf 105562445316160) (lf 128104447385737) (lf 128104447385737)) (node (lf 7047028745) (lf 9150548923247225389096) (lf 7047028745) (lf 7047028745)) (node (lf 128108608430249) (lf 972862191303327770) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 954846693886673028) (lf 3539321) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737416605737) (lf 1117019164512288870) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441649815) (lf 1008908578629353530) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 8191201123528620867598) (lf 1859795) (lf 1859795))) (node (node (lf 8043618172539877081226) (lf 125357412614172) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639529) (lf 900812289282998300) (lf 8120639529) (lf 8120639529)) (node (lf 14967070875) (lf 846775145363636232) (lf 14967070875) (lf 14967070875)) (node (lf 17248985309) (lf 96767358402586) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 1335435) (lf 3293461) (lf 122058407919676) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 1116988374428614702) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691421857) (lf 783713204097630238) (lf 106115691421857) (lf 106115691421857)) (node (lf 1099008067021611172) (lf 78074452492296) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 11745353871) (lf 3293509) (lf 11745353871) (lf 11745353871)) (node (lf 1342104577880973346) (lf 109964249923656) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1794243) (lf 1116991671687872556) (lf 1794243) (lf 1794243)) (node (lf 16040943787) (lf 846770197829746730) (lf 16040943787) (lf 16040943787))) (node (node (lf 14429708439) (lf 83572212203544) (lf 14429708439) (lf 14429708439)) (node (lf 1482931) (lf 1026904284635299864) (lf 1482931) (lf 1482931)) (node (lf 53332287348761) (lf 8265105220901695832128) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007253) (lf 84672327663636) (lf 2007253) (lf 2007253))) (node (node (lf 86441664369572614550765582) (lf 900806796221415454) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 34638576050203) (lf 954858784151683100) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576329145255452702) (lf 14765416588) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 70927023726687) (lf 1062939682750627872) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 10000375941) (lf 3277089) (lf 127557845188696) (lf 10000375941)) (node (lf 3154452519) (lf 98965375549492) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933327044768) (lf 1116979577060458526) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870068535266164902) (lf 990888684171952136) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96766553849992) (lf 3342681) (lf 96766553849992) (lf 96766553849992)) (node (lf 61026049777679) (lf 1144030862913814612) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698602707) (lf 139646433361964) (lf 14698602707) (lf 14698602707)) (node (lf 140203773452463) (lf 129755660779590) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 119307280507029) (lf 1026904287253135384) (lf 119307280507029) (lf 119307280507029)) (node (lf 6936804533563976614036) (lf 864774698855563288) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509781) (lf 8486529204579442917448) (lf 123709622509781) (lf 123709622509781)) (node (lf 113643749955258445950812216) (lf 93468420816916) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8191210140627843104918) (lf 878297596123529256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9224227823600260169882) (lf 1008908577555300380) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8265145767599913156766) (lf 1112519959777230868) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2105473) (lf 140748226822176) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13356032135) (lf 3440943) (lf 17181802624) (lf 13356032135)) (node (lf 31338833158153) (lf 107214866874426) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023060679) (lf 7379535391378320605224) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738633) (lf 972855594233561102) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 29138736029715) (lf 3285391) (lf 29138736029715) (lf 29138736029715)) (node (lf 131403384971407) (lf 123158389456992) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269854716114) (lf 9371846808334429126708) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 958547) (lf 129757271392350) (lf 958547) (lf 958547))) (node (node (lf 7969822186296669536392) (lf 107214061027356) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564839) (lf 1143997876692451352) (lf 1564839) (lf 1564839)) (node (lf 136904298930377) (lf 1035951067114553440) (lf 136904298930377) (lf 136904298930377)) (node (lf 2089211) (lf 130851816718356) (lf 2089211) (lf 2089211))) (node (node (lf 10625756950164884652056) (lf 1144006673658003496) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953559227) (lf 1117002666804314140) (lf 12953559227) (lf 12953559227)) (node (lf 123710025179297) (lf 1112497972228702268) (lf 123710025179297) (lf 123710025179297)) (node (lf 17249018081) (lf 130852890460196) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 286739) (lf 3293449) (lf 108863462883376) (lf 286739)) (node (lf 11476983971) (lf 139651063988268) (lf 11476983971) (lf 11476983971)) (node (lf 12819226783) (lf 139646433361948) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 17181335680) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454317793297612932) (lf 3195197) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6789194545579406164104) (lf 1144019867797536832) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595147913) (lf 1026913081534218280) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835670185) (lf 129752707989530) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 954862087250813060) (lf 3359103) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11215908654132681343016) (lf 136352529055856) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9076798002144061571270) (lf 1144016568390123578) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 118756785979406) (lf 2007157) (lf 2007157))) (node (node (lf 33537319477269) (lf 13087146012) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416622745) (lf 92366493253660) (lf 12416622745) (lf 12416622745)) (node (lf 123709890978005) (lf 1153019920025387016) (lf 123709890978005) (lf 123709890978005)) (node (lf 17248788669) (lf 118757591285786) (lf 17248788669) (lf 17248788669)))) (node (node (node (lf 1597603) (lf 3473689) (lf 140750105870396) (lf 1597603)) (node (lf 125905424130211) (lf 864790093830291508) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557171377) (lf 7379535385880762466334) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214782563847118798886) (lf 990873291008933896) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9597722761) (lf 3227975) (lf 9597722761) (lf 9597722761)) (node (lf 1053944578863022218) (lf 1144024269602144328) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1925259) (lf 1008908577555300396) (lf 1925259) (lf 1925259)) (node (lf 15906717924) (lf 1044928581434409002) (lf 15906717924) (lf 15906717924))) (node (node (lf 18143619751945) (lf 878300893584719896) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482805) (lf 6641584554839210524696) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 9371954901322555981888) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443416757) (lf 6051252713483388846100) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606352326811) (lf 963877533244899358) (lf 122606352326811) (lf 122606352326811)) (node (lf 94905178124558541550665754) (lf 837768490630152220) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862871) (lf 135805256433768) (lf 140202833862871) (lf 140202833862871)) (node (lf 115457101795695841518534718) (lf 1062946279820492832) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1006706695) (lf 3260709) (lf 14899970142) (lf 1006706695)) (node (lf 15503532199) (lf 1144013270727770164) (lf 15503532199) (lf 15503532199)) (node (lf 1859779) (lf 864783491727196200) (lf 1859779) (lf 1859779)) (node (lf 66527500755045) (lf 118756383326216) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1204243) (lf 3277151) (lf 1204243) (lf 1204243)) (node (lf 105015240155307) (lf 1026938372113596502) (lf 105015240155307) (lf 105015240155307)) (node (lf 1744981) (lf 9371954891426951331886) (lf 1744981) (lf 1744981)) (node (lf 1076488969238724782) (lf 14899314782) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 88520954912905) (lf 107212585173016) (lf 88520954912905) (lf 88520954912905)) (node (lf 9002857884217955877012) (lf 8412616101106624823320) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509769) (lf 9150620998433449492552) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641238713) (lf 7305757411287486660628) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1318945) (lf 864783496760524840) (lf 1318945) (lf 1318945)) (node (lf 35738222026781) (lf 900825483422728220) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371950412022486253726) (lf 16577200160) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023743073) (lf 6936741473815424745508) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 40134926082057) (lf 3244337) (lf 1153049062720667752) (lf 40134926082057)) (node (lf 89464347790445215167578120) (lf 1144021520219095098) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 8486430125394151096454) (lf 9150422822457658785832) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 720657313635237908) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 46732801155093) (lf 3457393) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 1144037463741677664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098999269653364884) (lf 9371900851529957670964) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023669) (lf 5903624714399380570126) (lf 2023669) (lf 2023669))) (node (node (lf 32437673631771) (lf 107214866432028) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023591) (lf 864777994168942620) (lf 2023591) (lf 2023591)) (node (lf 9150593986187843240136) (lf 9372063005305799114848) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 17114816747) (lf 1062971567783002132) (lf 17114816747) (lf 17114816747))) (node (node (lf 10625756967207516209176) (lf 102263909990444) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1564735) (lf 1117009263874179100) (lf 1564735) (lf 1564735)) (node (lf 141302345441441) (lf 16577511494) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162371) (lf 990888686453653546) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 127555160834096) (lf 1204357)) (node (lf 1351717) (lf 900827139535339566) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 6862945487022662680606) (lf 1581121) (lf 1581121)) (node (lf 134706081112293) (lf 1112519965414375528) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 1400971) (lf 3375425) (lf 1400971) (lf 1400971)) (node (lf 8560118009301034123400) (lf 963880280748900424) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 127556839325832) (lf 1116985074618597416) (lf 127556839325832) (lf 127556839325832)) (node (lf 1117020816129196200) (lf 120957017620512) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5838725143) (lf 3473791) (lf 5838725143) (lf 5838725143)) (node (lf 11216124835161333661736) (lf 1144050657881211000) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9076798001593970114710) (lf 8412616123096857378880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564565) (lf 15838855182) (lf 7852564565) (lf 7852564565))) (node (node (lf 52229017165851) (lf 139651063988252) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711688377) (lf 105557411594268) (lf 16711688377) (lf 16711688377)) (node (lf 123160135155924) (lf 103366106644540) (lf 123160135155924) (lf 123160135155924)) (node (lf 15906611389) (lf 15838953498) (lf 15906611389) (lf 15906611389)))) (node (node (node (lf 2483101701) (lf 3244315) (lf 14765572166) (lf 2483101701)) (node (lf 125906229436549) (lf 954862086377865268) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115288670369) (lf 9371810767442782191646) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777095) (lf 84671522357256) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879440521) (lf 3391829) (lf 11879440521) (lf 11879440521)) (node (lf 33538124898341) (lf 1008922877850550356) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893165199) (lf 1144024264971190316) (lf 13893165199) (lf 13893165199)) (node (lf 69826572574767) (lf 129754184384560) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 31338296188937) (lf 900803497686532120) (lf 31338296188937) (lf 31338296188937)) (node (lf 93091568025198314593337380) (lf 954846689523761176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972287513) (lf 1116998268758130752) (lf 48933972287513) (lf 48933972287513)) (node (lf 974935) (lf 1062937482922033172) (lf 974935) (lf 974935))) (node (node (lf 122608365609119) (lf 1026927928028200990) (lf 122608365609119) (lf 122608365609119)) (node (lf 138001394393259) (lf 1008905279020367900) (lf 138001394393259) (lf 138001394393259)) (node (lf 140202833862815) (lf 12013649934) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358756543) (lf 108862389141536) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 9597689991) (lf 3457321) (lf 17181671552) (lf 9597689991)) (node (lf 15503581351) (lf 900822189384204346) (lf 15503581351) (lf 15503581351)) (node (lf 827477) (lf 92366493286440) (lf 827477) (lf 827477)) (node (lf 62129454243913) (lf 15838806024) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 131403519221927) (lf 1117010364661170262) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544308436063486623764) (lf 837768494254080052) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 70926084202601) (lf 17181016192) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 119309428007061) (lf 1144021517937393688) (lf 119309428007061) (lf 119309428007061)) (node (lf 1515699) (lf 8265096191712208519192) (lf 1515699) (lf 1515699)) (node (lf 119311441666201) (lf 9150548947436481200212) (lf 119311441666201) (lf 119311441666201)) (node (lf 136904835801273) (lf 1062952876085051412) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 35736342749209) (lf 1008898684836642856) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738221977645) (lf 1026926274868150300) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010329633) (lf 846775147645337642) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926621089857) (lf 103365099356196) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 79791760605869319544422404) (lf 3391797) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 92919941079177) (lf 954870336271843392) (lf 92919941079177) (lf 92919941079177)) (node (lf 5973286983) (lf 7822320299542938452008) (lf 5973286983) (lf 5973286983)) (node (lf 108807456308923179341512744) (lf 999880490532716564) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 83418980840616371656237074) (lf 3391859) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8781505959233624260750) (lf 125357412712548) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151174) (lf 9371954894725486215220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007219) (lf 84671925010446) (lf 2007219) (lf 2007219))) (node (node (lf 1270046982634954770) (lf 109964249595932) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 4362543157) (lf 1035914782559158300) (lf 4362543157) (lf 4362543157)) (node (lf 9150593986187843141784) (lf 1144039658134306916) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16846119099) (lf 87971265249306) (lf 16846119099) (lf 16846119099))) (node (node (lf 15100813471) (lf 109964249595948) (lf 15100813471) (lf 15100813471)) (node (lf 4228341807) (lf 1144031961552699420) (lf 4228341807) (lf 4228341807)) (node (lf 1859683) (lf 1802419) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 108863060230186) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 1044956071641022512) (lf 1204359)) (node (lf 55528894308389) (lf 1026916381881040942) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862469153) (lf 9150341752166807830558) (lf 70922862469153) (lf 70922862469153)) (node (lf 1099008067021611234) (lf 120955675410440) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 148437156880390) (lf 3547567) (lf 148437156880390) (lf 148437156880390)) (node (lf 10994520702001000833058) (lf 1026930679290298440) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1695939) (lf 864790088797028396) (lf 1695939) (lf 1695939)) (node (lf 16846266603) (lf 1153009474933358624) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429659287) (lf 83572212072472) (lf 14429659287) (lf 14429659287)) (node (lf 12953460905) (lf 810731499300290584) (lf 12953460905) (lf 12953460905)) (node (lf 66526426882133) (lf 8265096213702441074752) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712114405) (lf 5903651739295679725588) (lf 16712114405) (lf 16712114405))) (node (node (lf 52228882915343) (lf 810734803673841694) (lf 52228882915343) (lf 52228882915343)) (node (lf 1531963) (lf 136347495268380) (lf 1531963) (lf 1531963)) (node (lf 69825498701855) (lf 1466508) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153058959399813308) (lf 9445777885523826507802) (lf 1153058959399813308) (lf 1153058959399813308)))) (node (node (node (lf 303109) (lf 3522847) (lf 140750776959046) (lf 303109)) (node (lf 8412526037914533249156) (lf 1008913530995081268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7121298999747529801888) (lf 9150593953745941037086) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143297191) (lf 8560027915313891016712) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879587981) (lf 3424599) (lf 11879587981) (lf 11879587981)) (node (lf 61026184060971) (lf 116557561593940) (lf 61026184060971) (lf 61026184060971)) (node (lf 1071978770998018190) (lf 1144037459110920236) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140203773485287) (lf 1044938477039059004) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 84628054252200188107210760) (lf 963853892469833752) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 101716973625493) (lf 8412526029114077249560) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769369) (lf 8265105225299742343240) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023639) (lf 7969732111551181389844) (lf 2023639) (lf 2023639))) (node (node (lf 122606218043535) (lf 1116979578335592478) (lf 122606218043535) (lf 122606218043535)) (node (lf 7010609527555859234970) (lf 1116991671687872540) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 122609976598687) (lf 846758101792555028) (lf 122609976598687) (lf 122609976598687)) (node (lf 9445881521099734106302) (lf 122056528871456) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10134610055) (lf 3244331) (lf 15839592552) (lf 10134610055)) (node (lf 57727112241189) (lf 1008908580441292858) (lf 57727112241189) (lf 57727112241189)) (node (lf 1468220762355195910) (lf 7084360464600666636328) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 57731273269289) (lf 1071977666720940040) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 14161240211) (lf 3309929) (lf 14161240211) (lf 14161240211)) (node (lf 96218744414351) (lf 1026943869671735392) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007239381) (lf 8265006135112823734324) (lf 134705007239381) (lf 134705007239381)) (node (lf 1657395039200723048) (lf 122060555780190) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 119309428007049) (lf 107213658325020) (lf 119309428007049) (lf 119309428007049)) (node (lf 2023609) (lf 9150548914451132366872) (lf 2023609) (lf 2023609)) (node (lf 123709622493337) (lf 9150593984532266614870) (lf 123709622493337) (lf 123709622493337)) (node (lf 9187586568371679461560) (lf 14765162516) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 53328528777241) (lf 92368305782824) (lf 53328528777241) (lf 53328528777241)) (node (lf 11658630518499585720364) (lf 1144019866924613660) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 123710025212121) (lf 12013928496) (lf 123710025212121) (lf 123710025212121)) (node (lf 17249067257) (lf 14765293604) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 11342520455) (lf 3359031) (lf 11342520455) (lf 11342520455)) (node (lf 97318121808009) (lf 1008913531800387648) (lf 97318121808009) (lf 97318121808009)) (node (lf 48933166964745) (lf 900812291967615016) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608659657) (lf 720660612170121242) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 99516071190675) (lf 3424633) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695688749) (lf 1144039662764933220) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610110882003) (lf 9372062981116543303732) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023603) (lf 7969759129850410778638) (lf 2023603) (lf 2023603))) (node (node (lf 837756402512576650) (lf 117660831105052) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362543145) (lf 92361929850908) (lf 4362543145) (lf 4362543145)) (node (lf 16846135515) (lf 98415687041032) (lf 16846135515) (lf 16846135515)) (node (lf 16846266589) (lf 6494019610548032061466) (lf 16846266589) (lf 16846266589))) (node (node (lf 123708011454617) (lf 123158389325868) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341855) (lf 1144037459110920220) (lf 8523341855) (lf 8523341855)) (node (lf 15369789603) (lf 15570722920) (lf 15369789603) (lf 15369789603)) (node (lf 3482023) (lf 127554758180906) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3211529) (lf 9445777894319919530026) (lf 286725)) (node (lf 11208532131) (lf 136348770959404) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 1117019159478976540) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 2023660) (lf 1876069) (lf 1876069))) (node (node (lf 13490135177) (lf 3391803) (lf 13490135177) (lf 13490135177)) (node (lf 128105521225897) (lf 107215269527616) (lf 128105521225897) (lf 128105521225897)) (node (lf 57730333745161) (lf 1008898683024703528) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835899593) (lf 120956614967322) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 954862087250813074) (lf 3187075) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 62125695672361) (lf 1144040758518464614) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976631495) (lf 1035930176393625658) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 1062952875682398222) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236565) (lf 126453166161948) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120639513) (lf 954855485616750620) (lf 8120639513) (lf 8120639513)) (node (lf 14698569883) (lf 12013600776) (lf 14698569883) (lf 14698569883)) (node (lf 17248985277) (lf 103364428267546) (lf 17248985277) (lf 17248985277)))) (node (node (node (lf 1597579) (lf 3326229) (lf 127555966140476) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 1116999921649516590) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691323553) (lf 7084360459103108497438) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 5682263782215928414216) (lf 1892455) (lf 1892455))) (node (node (lf 13892837519) (lf 3342661) (lf 13892837519) (lf 13892837519)) (node (lf 837765199679471754) (lf 1117002668079775816) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1925315) (lf 1144013269854748716) (lf 1925315) (lf 1925315)) (node (lf 15772442795) (lf 11409653802) (lf 15772442795) (lf 15772442795))) (node (node (lf 14429642887) (lf 107212584615960) (lf 14429642887) (lf 14429642887)) (node (lf 1532083) (lf 83570400133144) (lf 1532083) (lf 1532083)) (node (lf 66526426882121) (lf 8412724209487914467392) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007221) (lf 8559982885914686996500) (lf 2007221) (lf 2007221))) (node (node (lf 88521357615255) (lf 900827138461597726) (lf 88521357615255) (lf 88521357615255)) (node (lf 67623924883483) (lf 963865983540641820) (lf 67623924883483) (lf 67623924883483)) (node (lf 140202833862875) (lf 16577691788) (lf 140202833862875) (lf 140202833862875)) (node (lf 115457138711704186634747966) (lf 93469226123296) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 15839461464) (lf 11074117765)) (node (lf 6912548903) (lf 107214464221236) (lf 6912548903) (lf 6912548903)) (node (lf 9445602263833815416992) (lf 1144001175227334686) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870067985174806694) (lf 103363220307976) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 96767761825932) (lf 3162463) (lf 96767761825932) (lf 96767761825932)) (node (lf 91277957943850287122169894) (lf 1144030866671910996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 1144050653250650156) (lf 14430134419) (lf 14430134419)) (node (lf 140203773255855) (lf 1071965572361470022) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 88520954929289) (lf 1026927927625547800) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002857885867424759972) (lf 7822320290746845429784) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441764553) (lf 1026930673720262728) (lf 119311441764553) (lf 119311441764553)) (node (lf 113643491687329514818043960) (lf 8560054943508725055508) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8191210140627843104910) (lf 810740301231980584) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548349) (lf 102262098051100) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161194654) (lf 12013748250) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023808625) (lf 8781623044573571514400) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 7305658333200028598407) (lf 3457327) (lf 140753461313646) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 1116994971498381370) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023109831) (lf 8412553059507934543912) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738601) (lf 1044913188271620110) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 29139004465171) (lf 3309935) (lf 29139004465171) (lf 29139004465171)) (node (lf 131403384938639) (lf 1117015862219309152) (lf 131403384938639) (lf 131403384938639)) (node (lf 990910679573217428) (lf 8265096207105371308084) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1007699) (lf 1153043559793819742) (lf 1007699) (lf 1007699))) (node (node (lf 7969822190145161576584) (lf 98965375057948) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564823) (lf 756691601501437980) (lf 1564823) (lf 1564823)) (node (lf 123709622395033) (lf 9150621011627589025888) (lf 123709622395033) (lf 123709622395033)) (node (lf 2056427) (lf 140747421515796) (lf 2056427) (lf 2056427))) (node (node (lf 87046201075363972919820312) (lf 1144021519011135528) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12685107381) (lf 1144024264971190300) (lf 12685107381) (lf 12685107381)) (node (lf 141302345474265) (lf 12617932860) (lf 141302345474265) (lf 141302345474265)) (node (lf 17249018049) (lf 140748495257636) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1161947396767268868) (lf 3326217) (lf 118759067680816) (lf 1161947396767268868)) (node (lf 15235080355) (lf 878300895061114926) (lf 15235080355) (lf 15235080355)) (node (lf 17114325167) (lf 1144050653250650140) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132963) (lf 17181892736) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1155211) (lf 3244349) (lf 1155211) (lf 1155211)) (node (lf 8560118009301034123428) (lf 1144021520621748288) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906121) (lf 9150611973642008690728) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117020816129425608) (lf 1153006176398475290) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 91882494649641645491191848) (lf 139647305891952) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 9076798002144061571222) (lf 7822320312737077985344) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131109) (lf 14765113358) (lf 8121131109) (lf 8121131109))) (node (node (lf 1302559) (lf 136348770959388) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 1116985074618007580) (lf 16711622837) (lf 16711622837)) (node (lf 15101305051) (lf 135800693030948) (lf 15101305051) (lf 15101305051)) (node (lf 16443613405) (lf 14765211674) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 7158066364012550996100) (lf 3490073) (lf 1062968271932424252) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 878307492533633076) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557105825) (lf 8265006123018195828766) (lf 106115557105825) (lf 106115557105825)) (node (lf 108203214782563847118569510) (lf 8191020976244990836744) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10805698701) (lf 3260743) (lf 10805698701) (lf 10805698701)) (node (lf 8633913991695749628042) (lf 963886877818667092) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1053962173398139018) (lf 1116994970222805036) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 1957999) (lf 1153014972491497514) (lf 1957999) (lf 1957999))) (node (node (lf 48930482233365) (lf 837753102903230488) (lf 48930482233365) (lf 48930482233365)) (node (lf 33538930286629) (lf 7379454317788934766616) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769429) (lf 1026926275673751616) (lf 66526963769429) (lf 66526963769429)) (node (lf 991351) (lf 6936696429023057936404) (lf 991351) (lf 991351))) (node (node (lf 88521357582479) (lf 1008893187278503966) (lf 88521357582479) (lf 88521357582479)) (node (lf 105016045559979) (lf 864790088797028380) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025162911) (lf 16577822860) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358985951) (lf 103364830920736) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 15571058792) (lf 4764803079)) (node (lf 11745419427) (lf 1144021519816441908) (lf 11745419427) (lf 11745419427)) (node (lf 696393) (lf 900812289283031080) (lf 696393) (lf 696393)) (node (lf 57731273498697) (lf 14765064200) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1543675923) (lf 3318163) (lf 1543675923) (lf 1543675923)) (node (lf 97318524510351) (lf 1026938375871692886) (lf 97318524510351) (lf 97318524510351)) (node (lf 5973385299) (lf 1144009971320356910) (lf 5973385299) (lf 5973385299)) (node (lf 1144045712696787118) (lf 15570403432) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 119307817394325) (lf 1116976279800709144) (lf 119307817394325) (lf 119307817394325)) (node (lf 466983) (lf 900803495874592792) (lf 466983) (lf 466983)) (node (lf 136904298930391) (lf 1117002666804641864) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641107641) (lf 103364025614356) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 18144022470681) (lf 878307491728326696) (lf 18144022470681) (lf 18144022470681)) (node (lf 33539064504365) (lf 954868679756480540) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 12013830180) (lf 1843297) (lf 1843297)) (node (lf 70927023743041) (lf 93469494558756) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 9740061028098481635332) (lf 3260721) (lf 1153052362329292910) (lf 9740061028098481635332)) (node (lf 89464347826477860678582280) (lf 900825487919087680) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8486466154191170060422) (lf 7379562412976084877352) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129453998121) (lf 846758103201841172) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781442908838841073806) (lf 1035953267949748324) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098999269854716052) (lf 8265105214304626065460) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 2056437) (lf 81373390077966) (lf 2056437) (lf 2056437))) (node (node (lf 10404224882845128286226) (lf 105562444922908) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 2023575) (lf 900806791724777500) (lf 2023575) (lf 2023575)) (node (lf 8265118743802991411352) (lf 1035953266137808996) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 17114816731) (lf 8781650059574266019860) (lf 17114816731) (lf 17114816731))) (node (node (lf 10805829785) (lf 107214866432044) (lf 10805829785) (lf 10805829785)) (node (lf 4362592315) (lf 1008923970718318620) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214564941984) (lf 1112516664597741638) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195139) (lf 8191147095726255112234) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3260687) (lf 15839133744) (lf 1335429)) (node (lf 29139809902627) (lf 954858787842981934) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738221944865) (lf 7084306415907579953182) (lf 35738221944865) (lf 35738221944865)) (node (lf 130307766132901) (lf 666609719791747080) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9463480452) (lf 3408193) (lf 9463480452) (lf 9463480452)) (node (lf 8560118009301034107016) (lf 1008916277022687304) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1044953874296258696) (lf 1144006672785473576) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1117020815994978472) (lf 1044923083876270112) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10268893331) (lf 3506559) (lf 10268893331) (lf 10268893331)) (node (lf 106114751783081) (lf 711652306021744664) (lf 106114751783081) (lf 106114751783081)) (node (lf 1777753) (lf 900825486107148352) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 130851414065166) (lf 7852564533) (lf 7852564533))) (node (node (lf 18144022421519) (lf 756691608145297438) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416524441) (lf 109955994976284) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 135802303643708) (lf 1826911) (lf 1826911)) (node (lf 1153058959936815324) (lf 130852219371546) (lf 1153058959936815324) (lf 1153058959936815324)))) (node (node (node (lf 73733) (lf 3277083) (lf 122059079008326) (lf 73733)) (node (lf 810740302977712260) (lf 954870335466537012) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 141300197695665) (lf 8265096195010743402526) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777063) (lf 87970057289736) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879587983) (lf 3539285) (lf 11879587983) (lf 11879587983)) (node (lf 33538393350181) (lf 1026937272601968724) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040845519) (lf 1008923970718318636) (lf 16040845519) (lf 16040845519)) (node (lf 69826438291503) (lf 12617613372) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 48930482233353) (lf 900827138058944536) (lf 48930482233353) (lf 48930482233353)) (node (lf 93091568025198314593337364) (lf 1143997876691894296) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426865689) (lf 1144019866925006912) (lf 66526426865689) (lf 66526426865689)) (node (lf 2040055) (lf 8781370836397368541204) (lf 2040055) (lf 2040055))) (node (node (lf 87421577519247) (lf 1035914785042776094) (lf 87421577519247) (lf 87421577519247)) (node (lf 138001394393243) (lf 1026919677798285340) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699612375) (lf 16577052686) (lf 140202699612375) (lf 140202699612375)) (node (lf 140204578824415) (lf 8560181050895361425440) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 10134560903) (lf 3522857) (lf 127558247841886) (lf 10134560903)) (node (lf 15503515783) (lf 900827140340645946) (lf 15503515783) (lf 15503515783)) (node (lf 1459221260487163908) (lf 1116985074618040360) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 62129454243881) (lf 130851011411976) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403094675) (lf 3359079) (lf 10403094675) (lf 10403094675)) (node (lf 105015240155279) (lf 1117010368419266646) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510599237843) (lf 9150422829054728552500) (lf 121510599237843) (lf 121510599237843)) (node (lf 62129856913457) (lf 120960775716952) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 101715631349897) (lf 86870746972188) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564857) (lf 954846691403137048) (lf 1564857) (lf 1564857)) (node (lf 136903762043033) (lf 9150593983432754987092) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445854497302812360920) (lf 108861583835156) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 53328528793625) (lf 1026913083346157608) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738221977629) (lf 1035933474257109020) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010280481) (lf 12013879338) (lf 70925010280481) (lf 70925010280481)) (node (lf 70926620958785) (lf 1062952877158793252) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9740205152083657170950) (lf 3424565) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 128104984289447) (lf 963875882702389312) (lf 128104984289447) (lf 128104984289447)) (node (lf 7047028807) (lf 7896107275837910876200) (lf 7047028807) (lf 7047028807)) (node (lf 108807751456828358694338600) (lf 129752305336340) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 83418980840614172431630340) (lf 3252619) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1450033) (lf 1117018061242564708) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 9371972909123995729972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056439) (lf 87970459942926) (lf 2056439) (lf 2056439))) (node (node (lf 1270046982769172498) (lf 116557561364508) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 3825639465) (lf 86868935032860) (lf 3825639465) (lf 3825639465)) (node (lf 9150593986187708924056) (lf 1117019159479058534) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 17249034477) (lf 8560009910810986151962) (lf 17249034477) (lf 17249034477))) (node (node (lf 123708011454623) (lf 116557561364524) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228341791) (lf 1026943867054456860) (lf 4228341791) (lf 4228341791)) (node (lf 6913040483) (lf 1802359) (lf 6913040483) (lf 6913040483)) (node (lf 3326211) (lf 118758665027626) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 108864268189756) (lf 1335431)) (node (lf 55528894341157) (lf 1026927929101942830) (lf 55528894341157) (lf 55528894341157)) (node (lf 96716463925156082222497824) (lf 837756396002181150) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1062977070778040484) (lf 1044912088491556872) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 148437157003279) (lf 3195205) (lf 148437157003279) (lf 148437157003279)) (node (lf 1342097980676988962) (lf 1035937874786959432) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1794255) (lf 900818886352863276) (lf 1794255) (lf 1794255)) (node (lf 15906726059) (lf 11007000612) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671546515) (lf 107212584484888) (lf 10671546515) (lf 10671546515)) (node (lf 105564995961000) (lf 864774695634042904) (lf 105564995961000) (lf 105564995961000)) (node (lf 48934106603545) (lf 8412670166292385923136) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712114389) (lf 6051225691885624573972) (lf 16712114389) (lf 16712114389))) (node (node (lf 52228882882575) (lf 837756401438113822) (lf 52228882882575) (lf 52228882882575)) (node (lf 34638710399019) (lf 139646432804892) (lf 34638710399019) (lf 34638710399019)) (node (lf 69825364418591) (lf 1146999) (lf 69825364418591) (lf 69825364418591)) (node (lf 1126034063100707004) (lf 6272631663363885400096) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 9463472261) (lf 3178785) (lf 1062971571138445382) (lf 9463472261)) (node (lf 1026919682161262724) (lf 1026919680415924276) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 9445602264933595545776) (lf 9371954882630858309662) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870068535266394310) (lf 6494019600652427411464) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11879587977) (lf 3490135) (lf 11879587977) (lf 11879587977)) (node (lf 61026184060943) (lf 116561319690324) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 126451354222636) (lf 5839167571) (lf 5839167571)) (node (lf 131407411994799) (lf 129754989690940) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84628054252200188107194376) (lf 963877532842246168) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 134702591025301) (lf 810731503327019032) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426767385) (lf 9150548940839411433544) (lf 66526426767385) (lf 66526426767385)) (node (lf 2039929) (lf 990882087907393556) (lf 2039929) (lf 2039929))) (node (node (lf 122608365592719) (lf 1144001176099864606) (lf 122608365592719) (lf 122608365592719)) (node (lf 9224227824150620029098) (lf 1144013269854748700) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202699579551) (lf 12013699092) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881521099733975230) (lf 127554087092256) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208351879) (lf 3260715) (lf 130857453863016) (lf 11208351879)) (node (lf 57727112241161) (lf 1026922978950807610) (lf 57727112241161) (lf 57727112241161)) (node (lf 1468229558448218118) (lf 7379508369780556333096) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 66528037642341) (lf 666610819571810318) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7748434236364146507923) (lf 3162479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384971431) (lf 1026943873429831776) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510599237781) (lf 864790092018352180) (lf 121510599237781) (lf 121510599237781)) (node (lf 13577380161132323209264) (lf 127558113919080) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 6789122479188201341064) (lf 9328492572) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564851) (lf 1008889886931681304) (lf 1564851) (lf 1564851)) (node (lf 136903762026697) (lf 1035945569556414550) (lf 136903762026697) (lf 136903762026697)) (node (lf 9445854497302006923448) (lf 122055723565076) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 53330676293661) (lf 107213658914856) (lf 53330676293661) (lf 53330676293661)) (node (lf 11658630518499585720348) (lf 954873077803057180) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 141302345490653) (lf 16577331248) (lf 141302345490653) (lf 141302345490653)) (node (lf 17249067233) (lf 122056797306916) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 92919001325703) (lf 3408183) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104984289445) (lf 1026926277485690944) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259986953) (lf 9150485872852442087464) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608659625) (lf 738675010679635994) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 99516071190661) (lf 3449251) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737416622121) (lf 126453166243942) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311441748167) (lf 8265006138411358617658) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056419) (lf 96766553096206) (lf 2056419) (lf 2056419))) (node (node (lf 981871590588432522) (lf 123154631229468) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362543129) (lf 810740295393411100) (lf 4362543129) (lf 4362543129)) (node (lf 14832853147) (lf 666607519627640840) (lf 14832853147) (lf 14832853147)) (node (lf 16846266557) (lf 6936741468317866606618) (lf 16846266557) (lf 16846266557))) (node (node (lf 15101075617) (lf 125353654517804) (lf 15101075617) (lf 15101075617)) (node (lf 12953575611) (lf 1035953265466703900) (lf 12953575611) (lf 12953575611)) (node (lf 15772475619) (lf 16577790056) (lf 15772475619) (lf 15772475619)) (node (lf 3514795) (lf 15839084586) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155655) (lf 3227913) (lf 103365904662576) (lf 155655)) (node (lf 11476967587) (lf 136352529055788) (lf 11476967587) (lf 11476967587)) (node (lf 12819325087) (lf 1144040757645852700) (lf 12819325087) (lf 12819325087)) (node (lf 6778806309) (lf 15973376110) (lf 6778806309) (lf 6778806309))) (node (node (lf 13490266249) (lf 3506491) (lf 13490266249) (lf 13490266249)) (node (lf 128104984289417) (lf 1116998270033264704) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906183) (lf 9150593959243499175976) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835899561) (lf 999883789067599898) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7822230218758660702340) (lf 3219847) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446957) (lf 1144040762276560998) (lf 62126769446957) (lf 62126769446957)) (node (lf 118211661586583) (lf 9150620990736868098106) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 108861181181966) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477275) (lf 126456924258332) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526453) (lf 1026913080728420380) (lf 12953526453) (lf 12953526453)) (node (lf 16846119067) (lf 16577003528) (lf 16846119067) (lf 16846119067)) (node (lf 17248919773) (lf 108861986488346) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 1335443) (lf 3375385) (lf 15839232060) (lf 1335443)) (node (lf 88255274414894044227608580) (lf 1144009972192886830) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197744817) (lf 8264952079822667284510) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029942616135) (lf 7305577260705321746440) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 13892968591) (lf 3162439) (lf 13892968591) (lf 13892968591)) (node (lf 1053937981793255562) (lf 1117002671837872200) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1925339) (lf 864793387331960876) (lf 1925339) (lf 1925339)) (node (lf 16846250155) (lf 972870987396349994) (lf 16846250155) (lf 16846250155))) (node (node (lf 7895918115861830975622) (lf 878297595049787416) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466531) (lf 1143997876691763224) (lf 1466531) (lf 1466531)) (node (lf 48934106505241) (lf 1008911877164236864) (lf 48934106505241) (lf 48934106505241)) (node (lf 16443547861) (lf 1062934184387100692) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521357615247) (lf 954849991749959710) (lf 88521357615247) (lf 88521357615247)) (node (lf 94902964506261946789871642) (lf 1116988373152940060) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 123710025195679) (lf 135804585345118) (lf 123710025195679) (lf 123710025195679)) (node (lf 115457138711704186634616894) (lf 7969759139746015428640) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 130856380121176) (lf 11074183301)) (node (lf 6912598055) (lf 1116991672963498036) (lf 6912598055) (lf 6912598055)) (node (lf 1630403) (lf 810740295393443880) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 108860778528776) (lf 1908841) (lf 1908841))) (node (node (lf 96767761825928) (lf 3211615) (lf 96767761825928) (lf 96767761825928)) (node (lf 91277957943850287122137102) (lf 1008923973604081750) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698569875) (lf 7822284274044454305838) (lf 14698569875) (lf 14698569875)) (node (lf 1144045712696983758) (lf 14496661592) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 119307817394327) (lf 1035911486507892760) (lf 119307817394327) (lf 119307817394327)) (node (lf 9002857885867424759956) (lf 7896107267041817853976) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136903762043093) (lf 9150611991234194735176) (lf 136903762043093) (lf 136903762043093)) (node (lf 113643749955258445145505848) (lf 8781415872393642328084) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8191210140627843072142) (lf 878300894658461736) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738222026805) (lf 1116994970222805020) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161129118) (lf 16577151002) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023808609) (lf 1062971568588308512) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1122313) (lf 3178801) (lf 1062971572346404952) (lf 1122313)) (node (lf 57727649128457) (lf 1116999922454822970) (lf 57727649128457) (lf 57727649128457)) (node (lf 8486466157489772093634) (lf 8486340035802906968104) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 57731139051561) (lf 1152999579328708622) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 29139004497941) (lf 3342703) (lf 29139004497941) (lf 29139004497941)) (node (lf 131404458745999) (lf 1117015865977405536) (lf 131404458745999) (lf 131404458745999)) (node (lf 9003002018649834406036) (lf 8412670159695316156468) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 811091) (lf 140753327194240) (lf 811091) (lf 811091))) (node (node (lf 7969822190145161560200) (lf 107214463729692) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 2023615) (lf 783713199668314140) (lf 2023615) (lf 2023615)) (node (lf 136904298930329) (lf 1117015860944175200) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056411) (lf 8781623037976501747732) (lf 2056411) (lf 2056411))) (node (node (lf 10625756967207516225564) (lf 98965375057964) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953559221) (lf 1008922871206674460) (lf 12953559221) (lf 12953559221)) (node (lf 123709890961569) (lf 16577429564) (lf 123709890961569) (lf 123709890961569)) (node (lf 17248821441) (lf 1153051257985826852) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1106053) (lf 3162383) (lf 14765391920) (lf 1106053)) (node (lf 15235113123) (lf 864786795295408174) (lf 15235113123) (lf 15235113123)) (node (lf 17114325151) (lf 756691601769955358) (lf 17114325151) (lf 17114325151)) (node (lf 128108474425509) (lf 1112516665805701208) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1171595) (lf 3277117) (lf 1171595) (lf 1171595)) (node (lf 8560081976655523119240) (lf 954873081494143048) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 127557845983430) (lf 1035920280788975656) (lf 127557845983430) (lf 127557845983430)) (node (lf 1117020816129425576) (lf 891800696545394720) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 2080579607) (lf 3408255) (lf 2080579607) (lf 2080579607)) (node (lf 11216124826914795126824) (lf 139651063988336) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9076770979996205891734) (lf 7896107289032050409536) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131093) (lf 122055320911886) (lf 8121131093) (lf 8121131093))) (node (node (lf 18144022454295) (lf 136352529055772) (lf 18144022454295) (lf 18144022454295)) (node (lf 12953526441) (lf 98959536521244) (lf 12953526441) (lf 12953526441)) (node (lf 14832853205) (lf 98417700339754) (lf 14832853205) (lf 14832853205)) (node (lf 16443613373) (lf 122056126218266) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 1089541) (lf 3162395) (lf 1044956072446328892) (lf 1089541)) (node (lf 125906229469349) (lf 900818890849321012) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197728433) (lf 864777997390446622) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407277777123) (lf 8559955857719852957704) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 11879440525) (lf 3293511) (lf 11879440525) (lf 11879440525)) (node (lf 26941055131685) (lf 963886881576763476) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 105560632983596) (lf 14966972615) (lf 14966972615)) (node (lf 69826572574823) (lf 11812306992) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 31337759285257) (lf 864774700667502616) (lf 31337759285257) (lf 31337759285257)) (node (lf 33538661720085) (lf 810731499300421656) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287332377) (lf 9150611986836148224064) (lf 53332287332377) (lf 53332287332377)) (node (lf 1040503) (lf 87970862596116) (lf 1040503) (lf 1040503))) (node (node (lf 122606352326807) (lf 1008913529518686238) (lf 122606352326807) (lf 122606352326807)) (node (lf 105016045559963) (lf 900818886352863260) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862863) (lf 140749501988992) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304358887647) (lf 8191201133424225517600) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1543626759) (lf 3375401) (lf 1933532) (lf 1543626759)) (node (lf 15503515811) (lf 864793392365174842) (lf 15503515811) (lf 15503515811)) (node (lf 827465) (lf 1026913080728453160) (lf 827465) (lf 827465)) (node (lf 57731273498665) (lf 122054918258696) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812111379) (lf 3342687) (lf 1812111379) (lf 1812111379)) (node (lf 131403519221931) (lf 1035945571368353878) (lf 131403519221931) (lf 131403519221931)) (node (lf 5973385237) (lf 7084387492795500675124) (lf 5973385237) (lf 5973385237)) (node (lf 1144045712428351662) (lf 1933452) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 101715094446217) (lf 1116999920173121560) (lf 101715094446217) (lf 101715094446217)) (node (lf 516135) (lf 9150485864056349065240) (lf 516135) (lf 516135)) (node (lf 123709622509721) (lf 1144024264971518024) (lf 123709622509721) (lf 123709622509721)) (node (lf 141303956185305) (lf 8191201126827155750932) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 35736342749213) (lf 900812293779554344) (lf 35736342749213) (lf 35736342749213)) (node (lf 33539064504349) (lf 963875879145439260) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329689) (lf 16577232932) (lf 70925010329689) (lf 70925010329689)) (node (lf 70927023611969) (lf 96768029491236) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 9740205143286557491204) (lf 3309873) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 89464347826477860678565896) (lf 900827140743299136) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8486466157489704943750) (lf 7822284270745919422504) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500509225) (lf 9933258772) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 83417800140907063963435012) (lf 3539313) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781505959783715651726) (lf 1035953271707844708) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761367) (lf 1008905280094470196) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 8559955861018387841038) (lf 2007267) (lf 2007267))) (node (node (lf 1270031589472165906) (lf 107215269134364) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 9076653869361316282518) (lf 963857187447488540) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9150593986187843240088) (lf 9150621013826612281444) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 17114816699) (lf 6936696432321592819738) (lf 17114816699) (lf 17114816699))) (node (node (lf 106113677910169) (lf 105562444922924) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592287) (lf 117655261069340) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564909216) (lf 14496981080) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227907) (lf 103365502009386) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3293455) (lf 130853695766576) (lf 1597573)) (node (lf 29140078370853) (lf 963865987097739310) (lf 29140078370853) (lf 29140078370853)) (node (lf 70922862567473) (lf 8486258965512056012830) (lf 70922862567473) (lf 70922862567473)) (node (lf 134705812644005) (lf 738667313829806088) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1171471) (lf 3440961) (lf 1171471) (lf 1171471)) (node (lf 1400875) (lf 1008916280780783688) (lf 1400875) (lf 1400875)) (node (lf 1044953874296258696) (lf 95665028186156) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040960235) (lf 129753110642720) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671562903) (lf 3539327) (lf 10671562903) (lf 10671562903)) (node (lf 11879702697) (lf 756688302966538264) (lf 11879702697) (lf 11879702697)) (node (lf 53332287348821) (lf 9150485886046581620800) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852433461) (lf 140747018862606) (lf 7852433461) (lf 7852433461))) (node (node (lf 34636831121423) (lf 783713205909569566) (lf 34636831121423) (lf 34636831121423)) (node (lf 16711622825) (lf 116553870049308) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 108863664783430) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153058959936815292) (lf 1062968269650722842) (lf 1153058959936815292) (lf 1153058959936815292)))) (node (node (node (lf 2483200005) (lf 3293467) (lf 127556637229126) (lf 2483200005)) (node (lf 1026919682362613922) (lf 963869285632622644) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 141300197695649) (lf 8265105202209998159902) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608413863) (lf 90169080578056) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805682313) (lf 3359063) (lf 10805682313) (lf 10805682313)) (node (lf 1433647) (lf 1026937276360065108) (lf 1433647) (lf 1433647)) (node (lf 14966972559) (lf 123152819290156) (lf 14966972559) (lf 14966972559)) (node (lf 1648379043718676526) (lf 972880883000999996) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 84628054252200188107210772) (lf 954846693215076376) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 93091568007182266614972436) (lf 6641611576436974796824) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526963769417) (lf 9372062987713613070400) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089207) (lf 6936714443421567451156) (lf 2089207) (lf 2089207))) (node (node (lf 105014032031887) (lf 86870747643934) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911211163) (lf 1035926877187244060) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699612319) (lf 1071955127135223822) (lf 140202699612319) (lf 140202699612319)) (node (lf 140203773386943) (lf 118757993938976) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 15839510622) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 954865384912748602) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 6862972514117985091624) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 140746616209416) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14161191059) (lf 3424615) (lf 14161191059) (lf 14161191059)) (node (lf 131404458762415) (lf 1144031962425442390) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311307530389) (lf 7379562419573154644020) (lf 119311307530389) (lf 119311307530389)) (node (lf 70926084202545) (lf 999917873928061016) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 119307817394313) (lf 107212987154460) (lf 119307817394313) (lf 119307817394313)) (node (lf 1515687) (lf 9150539907251877609496) (lf 1515687) (lf 1515687)) (node (lf 123709622493385) (lf 1117009263874408532) (lf 123709622493385) (lf 123709622493385)) (node (lf 9445854497302812360888) (lf 8781541973183208931348) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 53330676293663) (lf 1026927928699289640) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221912093) (lf 105560632983580) (lf 35738221912093) (lf 35738221912093)) (node (lf 1585337444088922200) (lf 16577282090) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 70926084087873) (lf 108862657576996) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 9740205152083657170948) (lf 3506485) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 128104447402121) (lf 963877535526600768) (lf 128104447402121) (lf 128104447402121)) (node (lf 4899528713) (lf 8412616109902717845544) (lf 4899528713) (lf 4899528713)) (node (lf 108807751488355205353373736) (lf 1071938084570775572) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 83418980840616371454885892) (lf 3375481) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 26941189365801) (lf 1117018065000661092) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511405016791359471638) (lf 1116991671688364084) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023651) (lf 90169483231246) (lf 2023651) (lf 2023651))) (node (node (lf 102815008776339) (lf 116561319460892) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825639449) (lf 1116979577059786780) (lf 3825639449) (lf 3825639449)) (node (lf 14967087323) (lf 1144040757645934694) (lf 14967087323) (lf 14967087323)) (node (lf 17249034461) (lf 1062937483324686362) (lf 17249034461) (lf 17249034461))) (node (node (lf 12953329817) (lf 116561319460908) (lf 12953329817) (lf 12953329817)) (node (lf 8523341883) (lf 123152819290140) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 2023644) (lf 15504023779) (lf 15504023779)) (node (lf 3416479) (lf 14765342762) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597575) (lf 3227925) (lf 118759872987196) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 1035923581135798318) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 96718788228421268288241712) (lf 864777994169057310) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1099005867797004452) (lf 129751768432648) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1215997190170861574) (lf 3227973) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1342104577880981547) (lf 1035937878545055816) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1925327) (lf 954862082686615596) (lf 1925327) (lf 1925327)) (node (lf 16040943843) (lf 120957286055972) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429642899) (lf 711652313336627224) (lf 14429642899) (lf 14429642899)) (node (lf 434227) (lf 900803493189877784) (lf 434227) (lf 434227)) (node (lf 53332287348809) (lf 954868681635692608) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712114357) (lf 6272586620770541846548) (lf 16712114357) (lf 16712114357))) (node (node (lf 52231030431759) (lf 864777999202385950) (lf 52231030431759) (lf 52231030431759)) (node (lf 33539064422427) (lf 810743593928343580) (lf 33539064422427) (lf 33539064422427)) (node (lf 1576329145255452758) (lf 2023564) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 1153055660864929980) (lf 90170691190816) (lf 1153055660864929980) (lf 1153055660864929980)))) (node (node (node (lf 10000343173) (lf 3211553) (lf 14765719640) (lf 10000343173)) (node (lf 1026919682362613892) (lf 1026927929504596020) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 9445602264933595545760) (lf 1035914783230836766) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870068535266394278) (lf 93467615510536) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 792721504878035080) (lf 3539287) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 61026049810471) (lf 1117009265149542484) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430150867) (lf 1117019159478976556) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 13288702022) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88520954929301) (lf 1008889888743620632) (lf 88520954929301) (lf 88520954929301)) (node (lf 103915996881045) (lf 9371756720948718764056) (lf 103915996881045) (lf 103915996881045)) (node (lf 103971162662587912732344344) (lf 1008916275210747976) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 70926621024345) (lf 8560027921910960783380) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 7010483411371519295630) (lf 1144021518340046878) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9224227824150620029082) (lf 864793387331960860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699514015) (lf 16577101844) (lf 140202699514015) (lf 140202699514015)) (node (lf 9445881518900173848766) (lf 15839002656) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13355835527) (lf 3309867) (lf 140753058660456) (lf 13355835527)) (node (lf 26940786647049) (lf 1026927929907249210) (lf 26940786647049) (lf 26940786647049)) (node (lf 118211393167559) (lf 7822230227550390878248) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454227529) (lf 738668413609869326) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1220629) (lf 3211631) (lf 1220629) (lf 1220629)) (node (lf 105015105904783) (lf 1035951068926492768) (lf 105015105904783) (lf 105015105904783)) (node (lf 134704738771093) (lf 9150449850652492824628) (lf 134704738771093) (lf 134704738771093)) (node (lf 1007733) (lf 130856648802414) (lf 1007733) (lf 1007733))) (node (node (lf 7969714099905612644488) (lf 13086588956) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1466535) (lf 9150593950447406153752) (lf 1466535) (lf 1466535)) (node (lf 119311307448473) (lf 9150621006130030886998) (lf 119311307448473) (lf 119311307448473)) (node (lf 2056315) (lf 127553281785876) (lf 2056315) (lf 2056315))) (node (node (lf 53330676293657) (lf 1116985075893731368) (lf 53330676293657) (lf 53330676293657)) (node (lf 11658630518499183001628) (lf 1008916274136809500) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 123710025212065) (lf 1112516663121346608) (lf 123710025212065) (lf 123710025212065)) (node (lf 17249067201) (lf 127554355527716) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 110511187370119) (lf 3424567) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168319113) (lf 1026927930309902400) (lf 101716168319113) (lf 101716168319113)) (node (lf 7047159881) (lf 8486466136592473571368) (lf 7047159881) (lf 7047159881)) (node (lf 136904835915977) (lf 846761401736724506) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 117110136316053) (lf 3473785) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695688745) (lf 126456924340326) (lf 62125695688745) (lf 62125695688745)) (node (lf 122610110881991) (lf 864793390553235514) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056403) (lf 1062946278612533262) (lf 2056403) (lf 2056403))) (node (node (lf 981886983952621706) (lf 123158389325852) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8120705081) (lf 837761893560287260) (lf 8120705081) (lf 8120705081)) (node (lf 14967070931) (lf 806229004821676040) (lf 14967070931) (lf 14967070931)) (node (lf 16846135485) (lf 93468823470106) (lf 16846135485) (lf 16846135485))) (node (node (lf 1008911880453079192) (lf 125357412614188) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575599) (lf 125351842578460) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 1933363) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 130853293113386) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p33066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37443844a819502128400c846b14da01ac6c28e4706de11642808a74a25f12a425081ed0aaa170a895c73705de44ac206912f22521d8c3de9133226b12a42508091011e0064008848d011605242aa81bf0b8544ce047808d018144be895808f011a0064008912f0ace158c898c08b018144be2068737011e02343b187bb0d861a4c24680c0a25b023c04680c4a257023c046831d018944a654387d715c9449e39085f70e7212ac250802300220c64366864506be0d8c384843f0efa0f9c7abc2350c4138560108011020518b60468e14870311647ab42ef8c5a12ac2508a2107022c24365867f0cf20bba882c7fd10590bbe57880111542276c0118019140208e410c91051292022c17751058ac244121c0c381161144968788a648b7b16f40e442ef80d60bba87dc3250e6e1dbc3844381870243ea891c1cb0181447e53e845114e144761ae8708a237446c10c82171479446e4fe821b13cd20ae53e821913dd1fee191834487030bd44ed82430ff60e042ae8561154201ac4a44381811a023c03380c1039612a42508abb07022a8403589490aaa159c0f68ad115c226dc2e185930b32412a1c0c7490ea61cd432385150ac619fc2b4855115c22bf44a48ad10e6204441c08801116e423c2ca85990b2e26dc586840f0f7d0e061c08827109e04dc13480df01d6084c521834986460d223fdc9db04860bd432380190022145488d911f0ace15644a4808b15760e0413688530ff620ac88e511f811a447c2b08ec9224312a42c9511f803200440458093011e395471182c11c7d4476047808d0182072c09e80e91311446e32385150ac619fc2b4855d0aa22b8457e894915762b443988381097a0444136884f10a620043fd88b7105613d42e9813aa233008c0088238a22f114455c511595961144556511380320044888c1510115443e0468eb287530c841d4462d8c5a43ea886c48d01154426047808d2212030a87dc08f011a006400890fb220e442e045910982ae0312883c08f21ff023406150fb811e023424680c28c5b43ec35684a90942023c04682d713b62c2439a862d00ce43fc550806b129215542b3831915c22a0c06087cf03da2c342e187630f7943fe17a86470cfe1a142b48afd15e225243988245070241bc46a88011402213c10c82688c5b276c17a86ad0c8e18b4550867f0d0a15a457e8af112921cc4122838120de09b446a890d109d18b639a89db05ae0bd435686470956128428a90ff0cf21b1c57e8731048a0c64541837b04da213c42988010ff62354415862d08b22b442a6855515c225240ef813b0ec6043c881c7bd0b7a26da87fc4710d221b0c87f51018f9e2a0a87fcb0d21fe2b843e79100a1ff441c57850fb8126023c88190ff0e72094c17983ff16122a0c33c90fb15e22b84883c559220b114455d51038126023c1768b0915421cd42b18ae121f6440618c8a82a1ff024c04782ed05ea191c28a89db16122bf412287350e620c64541837b21f62b842b385590a9a252455d8ad100d6044422c84bd04da13dc42790fd921a22da87dc7cf161a103470bc7630f750bbe0468e1685db0bb41b182eea1f31a7487bc093040e0a9a87ac3950236058a879c20504ad2086471882098c312fc2744c5b8afa05f23cfc325077a1bd41b7434386460d0a3cdc79f0dda1e6a5c0cb8118b60f3c63050f1864a1da41e04b2596862cf41ea8b24a1b30c941dd46238e6a43c230ec73521b1111639c824f0bfe18fa0b3c61d0dde188a0afc16706b2057a220c44506aa1102878c3970e3a1d6a877cd2b1ad21f4c6b550ed872a05941b48290a1d70d541b182908fc31f8420187bca1d30e5414950e7872207bc0b24435886a109c1b748db89fe11a23f9c7f311b5227e47a889e90ff0e3c149886386c610f227cc73309f10b1e163835110c623f443f446b888e11aa872c735072e1d72276cb1115ca1f3c54344e589ca1bc427650e38dda1bfc27150e18e5e0fe43d482c710cb244c4768864a1bf0e5408d8164852b092c321428f851e0d5c14a50dd872e1d6a86dc117022a170c254802ca1af435c5ab8b5b0a2e2d7a86cc3990eb5435e5a88b590a362d4a5a8c5210a5a2d4286ac2530bee18fa869c71b0ea943461ca908aa15711f485550cf920a215a866c387087d432e0c890c980a20262863c7210e114316019826500e1217e3f9885ea1871a5c25650c18296040285fc8a3109b233442650bd8afe1c2285dc78d0e1142e6849829c90b3241c42c50b78096026a85ac05121670af404d50b18136424e8498858a15f160c25650ad8076097c23b90ab809a01c2854c2bb0539429e38c8758a14b00ec13086090445428e1c88442a143242447948a7920a229a84fc35110e2243443d509d80a2026a846c40f0ec6423284dc905101d42660a2836ea12f241441750959062424e4838810909323d442448d191a62342848c3ed06420a641e483a8a11f12f427a508d8e6e16cc3ee87bca1171ce4125836e874f0c8414c83c9074d4226204876f077d421e25c80a8845708ac118802ca10b0e440fb8164a1071cdc361908184a6191283fd07f1aea1984648507f8c92193c649507d8c9219346a6507b849618fa83cc553050941de2858513023615d283ac373063e08741e98332850b046c2864275850a09d41b7507380c211ba838c373078e107a837c5f50c55) (ReplayFast.packedGroup 6 0x2440478a75136a0f1c19a88730fee20a409b81cb03a606fc4d4482b87260d5c1aa82ef035e024c047892d13be29d44da882b0486285c17986c315a21f3456b49df835e0bbc4968acf01d60084008838d0732041c3a68393004600642a8808b13be29b40358e2f0cce29f46e8c5f7046a187a4efc01100320e642a8808b0a9a06bc177892d159e03ac38b8021071a041c1b8835906ae0d5439a84a10122023c01285151ba21bf432088db0392277c3b1894693bf2a5471689ac928f1da443b492d925a0084008838d0732041c1ac83550122023c4ef81c9128d37461aa8353012602441e1854d159e03ac38b83710a2a374443b912195d23e763e68ae090ef0c7c3e781df14d204dc1e3882d066a1ff443b4dd186aa0d4c0498091078615442a6874d0e6a0bbc3dd87bd0d8613ec38485f71ba21f5c5308a21048620aa567c399072624bc49d854d153b24fc3eb8948925b0084008838d0732041c1aa8353012602441228f9d105624b44dac35506a6024c048910d14b1251e00c8011128e2b3c4da80eb0aa2022c54e8e2d80d638b24efc02100220e341cc81070032277c4a38acf01d6154427f808b153a41a60358e2f1c4f11d471349df804200441c68399020e0d541a98093012209147ce882b20d224b64ef892d221b1da41e149df81d6277a834c35906aa0d4c25484a1012602440478a5907861dbc2e085cb0bc606fa4efc39906aa0d4c0498091003200442a8854d0116277c54a8a530f9e0f0c3b78aa89f3b0e641c98019002229d4497855101d6022c53689df80d6196c717482b8e2e0c7c1cc837107da0f1c1a8887b100221c419a833301d6085c49142ef835e277c4ed87350032004441589d30ace158c0458e3d05de1cd43e689e30e321d8c3ab83550f7938f6047808d0bc60302415c7350fae0bbe4e5839304af1c643ab41af85de095c4ef882b1c7a06ba475c8ed11d538f639a85670aaa274c3eb89cb1433100c3b1913d0f7906be41587490ea612ac047808d221a03040618a1913a61f5c4e58403063210b43b181af0f2e19e43554a19804200642a681fd0bc644e2415c08f011a278c3e587cd13a6272c2b3910d2255095e177825710562c443e587cd15ca2a1c25484a1011e02340128021003207f406080c5091a443434986950722156c2a784c908d2449a415c08f011a00840088a191efa38f43e68a790ace15642b1892f221a29c453680c100d6178c0f9899f105625b271ec08f011a00840088ae90ace15642b1910d12a22b0c55480c100d6178c0f989bd020638f44c84f7d8fae1f2c5454a199efa159c2aa8561095212842e08091011e44240fb91410632052489081c114321f2c4c889bd15ae07442cc8fba943312ac25086cd095217044d68a1915d22b1c359859d20d13df60498091011e02348869107018207c418c842503fa10b486c8a090f9625f44d68a1913f23df452d4a09812602444c889bd144e28247be8a689057040c71e4257811e02347ce910d018644fc7ce910d226e20ac20180930122095c899842d21b229940f88319131a26ec5118a051efb05ac1e882991ef9095e886867f0aa2450a0d7c7370956128401180190d96095c3df87bb035e4516380836ea287100c39b84ab0952128489981f10632170c36587bea27f3e7489b882b227e1d8c88684030e6e1eec8a184ab09421b2c18c9106835f008400c8501035d450e39b84030f7a1eec3a48753221a008c00886790c5e18d48999143064608ec88d8dcca287008400c870906de13ec0d7c1af024d44fe88687370ae625342ba86930d2a2a9439384bf0bee01ac6c291358ec61c22886c019002244327ced1371056100c048808f0722450c0a48157037e110c21f8319227e44d47ce8ae4a27f1cdc25584a10f7a1efc380913f0d953e760498023002226ec5028a2307ce0f8c5238235131a299410b81d105323e728a1c82b2283023c04681f701812b7e5638adf08b22a5289ec4a90942024404780250046006400885c321b607bc0df51379056100c250808f011a009400c91370aca07ec1c885670ab6153c349869508d2110c5698abf0bee0bd48418a230486030439987370c8e0244047851500ce444c0a481bf1376044c89e884f100222dc84785950f7a1efc380913f8c6a0dba89ec26d04d60dd41098a4722771ca41a4513780320044886882b011e0234895c1fd018138f60748e2c90571cdc17784ab0952128401280212256072c89b882b0bc607e471e85630a96155c543894d15a61324184837b0e6604443b187bd0f720d741f5840d08121b2c3178a2314ca1c2412183210e4a0d44523887b078e2004449841c9c7b0bbc8959137105607e42f18e3d0ea615348838021003244e60f9812722720c72716c091011e3884716819b1c4944e639b840d0f7a1efc38082d306dd38f639b8093150e2534552830900d61d8c3de840d0812288c532831d140a0a6471e513780320044897c48d1e6f055c045482b85de44a4895910710560c726e8cab115b6114454a482b8ec61cdc20687bb0f7a1b0c169875309521284897882b0fae24fc6e885c30aa2140454a836f00d636126e8c93f13f2008c0108011035e0dbc4be8323064a0f5c11a8a3902020fa410b8a8181ce3cda415c7490ea612ac254802500460084008892f15021a142ae855104721aac301882b0992)) (q (ReplayFast.packedGroup 6 0xfbc55f84a9011a21dc2c98565129a03a47374ab18122023473448778122023443b87f914822a760c28e8494830234738487784ba17cc55283ef157e21444a685650aa621dc0f789dfa2522c2243bcad315ca12a4250808d1376170c2cc8eda90a302340748e708ff3023474945f384ba0fbc17781af09521fe42c985f313bd213e20184428ff309740d782ef07de21dc4a68a41029211c400c81572226019c1c58025157e128428a854f15a611a425e910905ea1ccc1918091011e008c008872506920d1c10983c507ce0f9411c898d150e29942f9837b07da09bc427885110021fe445b8897083a073c4dd81c1037e16541b1836709e62b3c22c8b00948309740d782ef07de21dc4a684a9011e02342f989df0b2607e406049df811a3b7249dc5f70c3521de0088471003204a4045812908e215d449d806b157e21dc4c680e91c5524ee047808d125b179c0604877825238521f7c25d05de06bc00c801107de156c2ab894d154a022c43b43bb87fa0eea478c08d1c3921de035808d1c3a17ce3368b088b7b1cac1f385910f310fbe12e83ef16111546048808f024616f21f7cae50e560c8c3e5912916220e1c1f38763068e13743cc425d835e1cd412e83a507de1c742ac87570be628e21f7c1af04ba154417783ef074a28e439a87190eae17ce1c9892d14550fbe1d28a3309de128401280190022159c2b1808b08d224a4517806b157229041f7845114790fbe39a871b159e0d5c3ab43a58e6a1c7c1c6875684bb06bc39a825705de0dd419585510e6613bc39a81af09521284048808f0042004428a835306aa0d641c9874d07320fbc2b1855d020e24ec1d28a7114f224bc38b80eb022217cc527825d15161d8c3de85950b86423c0df88b703962004413813684bb1ccc27784a909421e842cb83f70b8209747b445f38126024488643a589de009401084a909920044195810706b20d541a98733153a044443b8ab1097a1c5c07583a50be61da452d45f38e2e0dd418f87330122023c1f683c704ba0cd47778f2510e2200445b908f0b2a066c0e489ac874b0dd418f809301220f0c3848a5b0be60fb41e3825d066a3d147928871074a200447886e890ef04441aa835309de21da4a3d0fd104d21de3e78025004212a4264837513be1bf457e871701d621dc87d894695fb1d8c561487786ea1c5c075876310ed277e049809107860cac25483e9136b164c3cc493b8aa213bc01283ef0aba158c1cc839305de0dd439a81af0942006428a89df08de35f454e835706aa0d4c1ba831f0e66024c048811115fa2ac449d89b50f9e04ec56188270ec620041e1887b14ae0fb41a84d7d94e224bc57ec4bd0e2e03ac088813910521fdc45984d293bf0fbc2ae856307321d341c982ef06ea0cac18f8551035e008c0088515105608ec4ef8a71125e29f438b80eb0222086c09c8337152728dc41449df804200441958107153a04444ef8ab115c22b6c075866104363cfa4efc375063e077c3eb813b15762bc4414871701d6086c3fb8873066d20ae01180111ba10fbe1cc83930aa213bc39a82ef035e128401280190022022c23483ef0ab220ac549806b157201ac2508019004a11a41ab89de959f17dc32049df93be19b472849df8656008c0088afd0c8217dc11d8af10436277a55cc65b08b23922549ca6d152a1f5c550482b953a24ba1f7c55109de0064008839901160e4c177837506561cd40d7808f011a0084083856d105624bc49b8a17123e0fbc0608717063e023c04681cb0186246c17a83d501da107419a8895146f24244394a1786b20d54048808f037e178c0e4482b804a13bc250801908d20d5c1aa8375063e1ccc28a811110562a3c538806b127626d409d8827100221ec1a883f107da0fbc5618a57134e16cc50ac76f0f7926d61ac83550122023c0e581d3037e269a49dc24504862ae450a86430d862aec3e68ac29057044427784a100320094234835906aa0dd43998091011e145438b80eb20d229b44158e3d0392268c1f7825d1ed23bbc0cd8f2484bb0dd418f826504ba427c19b482b82220d641aa87330122023c09c8e211c4a209c40088b7211e16540cd81c91345154639a82ef035e128401280210032004438c875707320e342a885590a9a158c0838aad146e24ec2348a93011603ac8344551835e1cd438c8757072620ac2a889b4905706bc39a87190eae20ac1cc839305de0064008808b142e151c4da4ac791fa214250bc7350eae0e341cc835906aa024404780210022041c2b68a1714722ac449f8a9501d6043c0358e2f158e26b250bc7350eae0e642b6838d07260d641aa8091011e285c51589290f9e043c52585bd1335285e00880210e6a1d5c1c68399020e0e4c1ac83550122023c50b8a71125e29b4075810f00d635f44cf4ac7958e072250bc01100421cd43ab838d0732041c1ac83550122023c3eb87cf159e043c50b89a70b7a2b0a6dcc90d11a9285e048808f021e03ac50b8aa9137a01ac6bec1c91c5e2b1e27f8e26942f1d8c88149df8cce38ea415c3931056151c2ac89b594ea2b1c3eb8ad0905726d41c9882b155a29c42a68ab10fae2aea4dac38d072628ac51b854d147224b63eb8a4290570084008838d0732041c1c982ef035e008c00c85150e2e20ac56780eb1b8224b42a8808b1afa099411a8db8925b0c7c1b8835906aa) (ReplayFast.packedGroup 6 0x100c3dd86ad12d20e0c01080110a2a283c1f3810310a221c418f87111c421b0c3738984941f100c3b1872d1ba210fc3cc83870e161d1447b8801116e21447108975211e25e2438c3c507ce21c4428ca3310a225924f7c7a1011e023400c80111292276c541840312d23b74060808b1502155c1e283e71c2a21c452142f78e5a023c04680190022145420987d306fe29644a48ad11572043c0e9813b0182209c04588010aae22dc8478aba858f1d8c39b87e10f7a1ee41f58409081e10343568a5905ee0b1c49787d312910bde4e587d313b50b1e08783850e5a024c048831d05ee1f4c5308a2114020c8412182fd05320b1c7bd819b1fd90bde5278a0f05ee27ba52cc99f0fa626da46ac091011e3bac798819b1e3521ee17a80c48dcf1cb432c82450e8a23dc400887b116e23541a8862b0dce13d452c83f513513bbe48688f69573023c0468ab891db0e0c39688ec9dbb024c04783191d3f110c1ab82e89cdb024404785b3038125a60498091064a1dbc1e14871870a1cb428a831f0e2238844b0896912aa090c1f9810f06a221ec400887111ee0cd43a280eb1cd719bc4ba855712e12ba6088810f135107660ec89f9035e1f440ec8a0091ff2a2c3ea8ae883b306bc0ec88fe9c7b225c47dc8fd11f50fbe1f781ae8697103c27d85c285ef024c17b82991fd5076628a81af03b20d2c1e2802300220f9c11a8e3d002200840808e6905de392433589889cd328e43e88a429c93085c177866b1e7a039c4a44e3d8022008428a81af03b20d2c1f38101124238ee4ac89c51c43039c520434b86961f443e38a809c3b1b0c1794dd1804200443b187991b771c8c3928106950312ac586879b0ec61aac390879893cf2b843e28ae886970eec52d89d312fa0f4457087c50cd62ba41778763113228e20ecc4a903b2164a0eac1d5133d0c16882890083b70c8c1a541d9835e145426e84db03b2076c3c9830511ff0fbc41581ae86631f1c3e48a78860b0f140d7802300220f9c2168235066206bc88788ff060a1f444e948ff8a2a276c47f82ef148523fe323866502ce2bc20edc33113be076c1dd88ff0fa2276c0118011046a37421ddc09301220c941dd48ff8046004411a8a8086630cc44fc48ed84da1d14429c85311da23fa198c7d11401076e1918387068d07660498091066243c40ed81d913ce023451c893f12fa296c07383cf1cd90766048809321e2023c191834706aa0d641c381bf1c3a24fc4be8a5b14f226b40ec83cb1b7538763ea89ee83b7024404990f1011e076c191834706aa0d641c381bf07de024449f897d14b629e44d683d703b236ee0b58f6e83b7024404990f10046004411a81db1503274c51c893f12fa085c6dd8a8083b7008c00882350fa2076c6e8c091012643c452182171fa636ee1ec83cd12d1076e4908959138a076c1ec80e71e590cc60468793066224844e989590faa076c4e583e71ba22712198c3311b7627e44f3c08d12ba248c4f381db1ba3039c7354dbb87ce27bc3ea89f886630cc41f389df87de20ae53c87d315c10fbe3e883a38faa2a0a198c3c50046004411a833114720bbc323866502ce2b6a198c7d11486085c17786470cca059c4c0894303b6039c79542ef87061cb418f8711042e09763a2833304b728dc47c41c582a203020d7c9df05de09741f78a4706ea06bc2548515131a38ec0e281cb0bce164c26d8e21129a039c12d8dd110e61fdc4148137027a04440358e1d15a5096e52380e706ea0c7c04980910a2a43c453283cf1ea236ec7a08f2110560e8c552854515a6044409b8827105220043fb887b10e60d4412d83309c43277c1f78e3b038a179c12e8e209c7700840088e2f89ba04220e2c25d131a277c1f78a4705de06bc048808f1c5e071471d8ae503b607440ee894d13762a1c08b8401037d38ee2508025003200442ad85570a8625340458aa508d2039c83441c5931a291c2548091011e008c0088abf0b2603b42ed81c1137607344a68565154a281411a8b09042e19b479f41c183820d940e24e2f84ba0fbc0d78a47131a38bc0468e6a9057196c3338b0110562bd2717c4a1011a009400c80ed01ce2afc4a685490abe11a45528e8f08ea3a526e0cf7508ea3dc24efc25d1b82277c716c98d1c572904712c7f90122023454e49df85de09741f78dc11c4a0084008898d0202156c2a481431c56156c4ef4e2b95a62b9452384a90942024404780230022281411a82171432170458881c10b2e26ec0e88fa094331cdc50c4e2584ba0fbc7124e278046004411a4e25957e291c0108011131a04240768a409c3702344c680ed1ce1370670d825d05de0fbc6e08e2183ee277a70dc25d05de0fbc6e085151c36263270ec5451549386e4a681cb148e0dd40738d7d1ba221cc3fb8829026e04440878ad3137607c42768551881e15426e8c3c506ea0c7c6e84dc18396291c1ba831f131a07e44a680e71afa0f146e088290fee21cc6e8c331042e28126e0c515027a04dc0358111154a152c5694d7d931a291c04980911afa0f3c8924d7d931a291c04680210022253457ec10101ce39b21f7c25d07de263255cc06701812266392879890ef22fc20e85f38ffe22621f7c25d0be62a941f782ef035e12a4048808d0042004443b810302a205342b285931d0a3a4c76e8e1b030e099475c833f1d3d21de12e85f3154a))) (q (q (ReplayFast.packedGroup 6 0x1aac2508093011e0234340831b225a108c061827705d21b2c88789b58dae41824d3c01107ce008c11e838f134e0c6c14649a98e6a095a4d3c4ab09420d8c1b5824904961b2c70b83ef04ae1ffa4d1cb110f962b924cdc15703fd26561ca8985810605724b4c4d50e11259610e825d8e5a0de412e434b8ec61eec1a5911c92bb43ec1f448ff8506030a1a5c76309521284316834b0f7504f6086813d06460e243928345045e0d1c25584a90d561e6c177c4dd0b2504f608682ef027a1cd41cb87190eae1a2c34388ff15762a842288af092ab1ef43168921881a1b2a47fc0110122024c87884ab00461aac11e879712aa1d8c3e581af95f22aa42288ac2827b04341d1838f11fe06bc57287cb027a2c420d7c2ef004600444b2823d035d23fe177895c874723fc57083a3161123fe89488ff0fa229e20d7c2ef0122024c878810d124225744b28ae50f9606bc58849658e4212a41f78763136925762548ae116121f1c2c98a809243255449087d10faa2574541838f087a100c1f7492189561aac5328a4715ea2484502495d92aa024c47f87d1148629845788a831402087418a83cd1f960a64510495589561aac52d8a3915b627e4490c21d079a3f5247fc7d30faa2b82276c2991f950cc619884ec916722cc8908a7891673df48808b0c905309f406142ef8e46024404990f1021a12ac17788290ec61e5c43c81af961206bc89448798e6e0e5c3ab882b8d0e1aaa414c10d095212840108011105213b439a83970aba15842a3875702021704340887910563e7453c4829821a12a4250802500320e3c41487ff0e6a15742b085470eae11a42e0868110f220ac52d8a3912fa24fc56f83cf01ce3d2a43cc4a1003200942348a691496264456b8aa912a22c141e780e708b23d2a415c7cb12922b44521898914c2039c2cb83cf1e9d20a60108011020215843ffcae516221f2c58442ef93be0bbc1f7c9e70fa21f1c58642ef821a06be1c7813d88060c6c21e410d821a0fbc414410d905606bc41487c70fa21ffc09e810d0a2a0e444ed8b0d080610fc1e283e714020bbc73448718e5a1c3c84787451dde22da415c1af10521f543e387d1027a043454189db161a248c2a98a1890531ffc09e810d035e274c41489e70722145450c84030aa610fc54a83c507ce19bc4fc82ef147120a60d7813d10551ffe09e81af0ffe20a4415482d8e4a0d22414c7ff07dd209e089908e86630cc447f47ff83ee04323feca4b01da2b0a3dcc40912d10b1e3ff887883b30c7c19a413d821a07e409e810d0a9e15942ad81af058e0762316c7370ec61ee20ecc72d0122023c28a8a410bb607042798995134e268c4d483830e1e0762279c08d11aa39cc048808f0332064c77442c782a244ca0ecc66f097a1d1426988f9039b2424459413d821a073409e8958839b04342a785650ab606bc3968515070604f44ba897112f21c3c337874511ee200445b81f9097a1cb40e68459130a1ce40ec89550226423c2ca859d13221d8c3f0896d0fa626220ecc091011e070408b85b3037e264420087c912d90736048808f09ee13cc08985950382255209ec08d03f204f40c28e90827b02440468e8082770c1409c410d858e06bc08689510f8a2522086c1d9124207f455c81af070a24840ec8021002214543fe813d021a037c080810302720f9c1c38543087e1004574410d83b2248428a81af070a1ff409e88f1021a04e4048808f00320044520862d0bb6022c0e0854b15d104360ec89210a2a06bc1c287fd027a0b1c048808f011a073450b81c10802176c0df843f021a0f14438813b153a14544b2895d01d639ac17741cd870a12a42508515039a259407589750b22150c2e585ec839b039c4cd810f039a04ea09ec1cb03ea04f409d80df021e23c44aa80e713351ff60d7838512420b1c0ec872d0a2a20a441687f70ffa22cc48088270e1e1d144e584cb0042004408188f11389272e3e2866b13c52716387851513b6290c49180eb0a96134c25e8ad0904f0b1c0d7882715861f1455d48f186460f9c1c38725068d209e4e289cb105a1ff448081af070a248416381d90e7a1cb400c80110a2a1c8c2c885570116209c3e2866b0e8a23c4388869514960c8c1f38387068a27be30a879a904f2c342a185570a2a20b43fe8901104e200445b83850e5a0244047892315a21d1408886e309ea16542ce81c1136d272e16381af13c61f144ed49c5924207f40ec493795521f1455049238cd619bc5504921858e06bc49082c7035e2a2c3e28a8292431f4c3e48b0c8b7b008400881030122023c0e0896d14e224bc17b899e858f07640d7802100221cdc3b182c70bce176c2c88e6d0fc2040c52c85bd12da29c449782f7839a0bda2dec0210022040c3e9894913122aec0e982f781d22352163c1af03b20b1c2ca85e30b5616cc17b85bd1242272c20188711ba210fc1c38e3a90e32484010801107ce25644e281011c4116f60d781d9058e178c2d985950b560bdc4f785bd14b224bc3fcc96d039a1fe2373c16b1cf516f633587630042004428a892315d2283c37387230b7a1e644cd83c5020221c2491c7630806248c6e8843f0f320e1c48d87231252290407689369247008c0108011078a0f9c080891b1252248c11a8e48941f19ac047808d0032004408786e70aae44c2438ce2105de2572373c7630e6e) (ReplayFast.packedGroup 6 0xd2c35545bd8b221c8c27543458ff20084008833587ce07f40808e2a862b1cdc3b184030f2a272c70b86ab0d9619f41258ace85ef04340d7838f027a0bdc39b876308061f842f1831b08850bde08681af071e04f425584a10126024401280210032004417b8257066a0c8c39283e711e20d2c8788345020615942a781fb0d5611a4220843f0f2e0c54138836708021bf43208a090f8a214219ac7f90122023c010801102120cd42f385db038216f43e287fd09e626f22dec091011e070455f8a47137603b427943358042004408487f91c56178c0fd81f5066a2afc43b89ba866b07d40fd85e30042004408487c5158621dc4de42f7827a06bc08680210022145432382f70d0e0d2c08485bd104e35f43e28334904f1fe40fe8e2b0f26274a3fcc98d0f8a26422dec10d035e04f418d81fb071e110c1b2898487030d940ae434b8e420e3c19183e7045e0d1217bc647021a06bc09e851505ee1f145618af9066a15942288936866b2b0c38789910e5a024c04880210022040c4a888f1070a03a45258745063e23e43fb8873066a0f141e790f114d10bde25584a90942024c047802100220e040c685bd0d8e1fe41a5810311e2209c345854d0b9621e443b8ab515862a3c17b8aac90f3128425586c7130225c44c882f712f121de04888791eba3c8c0cd887690f303a4076892890ef023c0468e5c904f008400881030122023c5888abf131a253446a882701d23ca4778819b1ed916f63408683157e2bd42288aa48703024404783810d0226ec0fa8401038206fc08b88d4870312ac2508093011e1b1c1a587f90702289c5618af9160a1ac422885bc8703008400887f9020623c42508019104e16f4238846b0d1a153488a82f7147a2bb455a894301d60e02413c6b30d5e287a3fcc5670aca1a322dec091011e0084008810311e216f42b189bb11aa07d40e045bd80420044081808d145e2a3c49980eb1ced0bde2508025003213bc237911708b21abc17b434b862a0bb217bc08d1d8906be0d7813d021a0bdc1a5899f211a2a2c3e285bc86970bdc0d7813d021a0d2c2deca870d161564343911f14d90d2e17b81af027a043425587c515161d8c1a587230b221e542de85e3116619f435545bd8ab624bc2c887f886971d8c39b8647095612a401280210a2a29c41a58a750992044c2de85950bb621c41bc8a2b0e4a1e5435583231003183438445bd94e222cc33e8683104e29f21a5c54b0b5629b4459867d08a229f217bc1af027a043428a8257150e1cb43e28a8b0e6e1d8c846899f05ee1bbc38587230e4a1c845388a2b14fa0de432e874511ee200445b834b0f7a22cc1b1864108ae16f453a854b104f114453645bd822612f427b434b8b2a16ac4138a7485ef42344cf87b9149e095c54382f714da19a41a5896c885b096c0ec434b812202340b58e8885ef159449782f70bb6178c3fc42f78aae009401084a90a9613242b287630e6e12ac3de88b306ba1c242fb842d0bce16f212bc73504ad06be09e810d0952009401085150fa606bc39b87630f720d2c12b8a6507da21e42ab85650a962afc4a68ad309920df40888733097a23543de88b306c6103c20689bb1446074c17b83010dde1c943208a4708ae0f1c43b84f691ab176c2f18e151c590bde39b8257129a2afc3b184ab004200443de88b306ba1c242fb842d0bce263408182f6885b1d8c21648798e6e0d2c12b8763095621e412588d50bce178c3de835d12aa1e5435584a1004a00642fb8acf0e1213f42344955954a1c8c390896491ab21e455287b914ca1d8c39b84a1004a008400c80111cda26ec4aa88db08d21ef431685430a9e13f41ae8639157e253438481d30e4a291c08380eb11a925560488acf15ea197c4c681cf02d63dd243cc8b30bc616ac2d9885084af0e5c12b4851803212842358091011e2a945808ad31376194c22c8fb51f120644784434b8ec61cdc25484a1004a008400c834b0e421a1c33e8689154a2c0423588b30bb6178c2d5879515a6183422c88510e12132426b8e2c90a302346cb434b8ec60d2c2b185570aca1a0c55f894d1166176c43c8e150e4a386c42848b38ec61cdc25584a112a90d2e25584a9004a008c010834b0d022a9457a89a30e4622ca4d1c763095625942c8842c92cb2bd4459c451157d21e625585db085b1aac3ca434b8ec61cdc301868d0e3215642a684c910f21c243ca835d0bb61ef20d7c7cd0fa604f40868b110e6a0e5c38c87570d1615644d381ae827b04f445984a1021a04f41d183970e6a1c643ab8681004a12ac01189a70c06024c047834b0d961034124831705d104f609e810d071e259439089a713462c244c4842d07dd268e086838f12ca1c844d3813d138a10b41f789a2885b1c841f3838f09561284049808f004a008400c80110e6e1d8c20187bd1c2e272c365824b0cfa17dc56788db09fe122450c861b052604043c9842d1c55272e124831505d127164be87d11319269e39a86870ead259609e83e707c604340118011047a25945218a6115e2280410e898914860244047808d0042004418d9109018a04044a481f101ce26dc0b58f1c92cb043409e89a70c8e12ac355801107ce008c11e83e3078a14544e289cb12ca291c57a821d1fc125963e88a5b14722b6c190871112c9274e0468ece939728143e889f8938b043409e89a70956)) (q (ReplayFast.packedGroup 6 0x316a73dc73521a539de39a90dc9ce71ce486a42958e720a520bfc09102fd05ee048817a830302440c041838122060a155c09305550a9604982a488df111c2374467888e119a735c08f210d02a604780a89cd3111c83943c3864a0f0a1e0c32507811f0639b87c08f771cdc3dd43bd864a0ef2154c09305510ab604982ac854f024c153417d812205f2264c4490991025604680948eb71cd43ad47578e6a1d5a3aac7350ea91efe39b87be81bb0ca406e47598e6a1d621a3c323068d190639c86409cbb1ce484046458e72191231ec7390c791c5638a90749c931ce483d463f8e7218fa321c7390c8511b6223846c88d3111c23446038896180a108c327042128ce39d9078850b1cec142450b8e76142a289c73b0a25143639d850c8a231cec288499f812628ca37dc6fb133d04363e1810c9197238c4654e3b896212b26bec57b1af938b60208207005926ee04789ba9c5712742c948e585a243ca466c8cd11c938863d186b892cb12dc2bb85df12c9386e25c82d90d95385602382389ba3015402b836e936f024c4db46718c4e19c26e0c031026201ba406c89110192b4e04986a3059e0a9a374c04d15a508fe1a886e9214221f211bc23f002a08da6cbc1b506dd35f62bc870896230024036428985120dba538ca711d212c3642f883691030d4444d88809063241c4184b0585c62a1a580cfb9030e3e32574c38f087528ce3528a3295cb15d434a90d10d192b8634a86930bee191256fc26700e92b5e22484ac95a704d423d806e935b02444d64ad1864a4222561c5770b2526ee0d389ba957f1db43de42df85be0dba55cc7b105ce1b321dfc325080e0efa558c35903852ab609a806e95533a4c0c38e848a1f1cec25f85450a1d2a7619283be952b1cec287482f905e03c4482881a951f1a9c38448fd811a081c15548d791fa235a177c5db05dd2a2e13390aa91e723cc3744a878d461b32541c043150303540844a79822e102c0df4a75803a08e241cc8d3107129c60c38e8094d3061c0c58f22903b201403bc907103901d603b800100e929861b2843a94b7045c87345bd8e7616f240fc8f5103d22ee47e88ba94b31a9c3528708949f0784525c82f120a20f2523c6a10d3e1c22521c41503cd290606780ee947300a42564a33841e0ab2517c7b70b8d28ae3d786cc944f255c0f8896e943f0234022809494331da41de4a17895a2856225870892531a8c256488b920e222a42bc92910ad283e1c8843a94030e3c21e49f9840e08d2447c8e3111d210e471884293cf215c482886693c71d3c3f449df8aee171a4edc0530191274e2bb87af0bba171a4e5c6a321ed27163918796937b02444ddc0d518b526de35182ac935b03542c1817c934f1cec39b85ca93471cec39b85c0933f0d7c382863e8e971d2c384483591c620d23c2c7790f0a1c224c8c20704712626214843706dd25b61948327005921be466886e92cb06c42e149558042004c04a49518d3a12b24a6c24520dd17261ca81648b8b172424e85c49293127c25385c2927f047c28649378e6e102450a47bd8e6e1ef2499c7690f2d24be04c806f101f203c494c9051005247e1ac835503912436049808f0ff1201e47a88068ebb1cd43ae490b85d2094c36348d5895212842e383150b8122de777890a913b1f3444e48b38e6a429a44ec7d316210cd61cc90a6862b02440478401024606fa0eac1d514f20c5449f41d583aa0cd449741d583be075244ac0250046004400c84a10236436a441c093011e0ffc74f43ab86420eaa43cc091011e21de1ac8355037d21d64498873921a242a428c735072e1d5a413c19b02dd1ff6483889c8fef103417445bd824612fc28744f3915623d4409441d91fa21d21a5c90d11050d160e580c4866b075c48f431583a6077c4d641f588160ba20d7c09301220f94878413d84961902086c13d021a06bc0fa8a83062a156458487c9161a156c4a481f5150642344db81d30f72298439185910ec61e5439b8557154212ac4c4816b068a38ac2f187bd15620d540738a43066a20b21a2c7230b221d8c3ca87370a86128400c80250aae11a42ad84ab0122008400884d702020c8c38486ab0c1a17dc6e085e311650c560d7810d027a07d45418091011e0c542f385db038226244db81cf011a3a4219ac22f0d550c560d7810d027a07d454184ab095212840488025004200640088989062a38ac08181090ace15942a783230e4a2c242348aa109921f2458687370ec61ee484687950e1229844db86ab0c1a05ac0e78dc0862b06bc4c48abb021a04f40fa8a83012602440e58315066a0d14530832521e21da41f283c514020f0c52183eb080a0dcc38b81d9144221cc17c87f7112a10721a2c13d035e2aec18a8ab102d607cc4db4335804200440a68102862b03a40fc894883eb024c04880210022262418a8abb066a43c45308345069607ec0fa8949020626dc07488f102d6290c1e78f2086971e6c2558021002238ac1a58108868b179c18d8440866b2aec4c48091011e008400883e70212290c07681fd1c56176c0e084f3136d0c564c480210022156c2c883350ab6164439184ab004200443cc879b0dfe0d2c17bc10109d506be09e810d09561284049808f004a008400c8011035e0bdc2ac87230ab616442ab854308d20c541a287990f361bfc1a581010b791fe61ff89ca8697) (q (ReplayFast.packedGroup 6 0x12dc2bb919f1f0a06e4582817f0b9617743b7c76f08121eea8cfd0210aee466425b81691f5a3d3401c80cf22a6407c2ed85c3031a05ba8ccce452256004c007801720423c048cc901d009605a47d68f4d025600e46f28de7233e3e142be8c5b030206342038ec5102620544038843155a01bc0f1901f08e2120c2e688db204a164c0e384d509b61da428187090c6211b28cfcf4d02d23eb4067819122b23b1423884811022407c41888db104e408a8ccc04b02d23eb47a6803908ee456489c8f851006426c8cc8c5aa2d7160c814804b01363b14160818d1fde060c2e185cb077245aa8cec4070301466e16090b11e1146660c68ec4a32f0b0479e5195809a00c423e8eef114a44e28c9c6b72323233440b51598062012c89c8803213645628c7c1911d89463615080cb073606028c5c0cf02d23eb440288031062426c8b99159204612dc7804289824614420adc277051105260ad814906dd46262bb85db0b26136c26a8a178ef6440c50b5187883640aa8c2c38b068d460e2288a7e85cb0b94173836ea3031364881517f8aee176c2c942df85b60b7a8bec51d03c53c7606a81808dd31ba402684f11e3945ee0c08771077945e628284c8a2ef0dbc3a98694a2eb08b40165173832605ba8b8c05b00ba0dba6cbc1b71b2d45be0c081b711a522e625e84f509a6073445c5169a2d2022a8b6c4090ede0ef28b5c3b70bc21eea7a2cf4502dd45a614380c4a2cf220445f5165a1260272556c481155944962239124a2c745540f19161908620528afc803213645528a9c4cf22a5444601f9110a2bb0104045827b0189456e031836ea2b3064404c5157819e03c28aac1990131454e09680f0a2a303548a7c03f229b13740a88102a29713ec2645149858202728a3c6971e4b02447925143841e180a89fd0870e1144f613290aaa27304ac037416982d2408289bc2a705560924899c40505e12536258894ca257025475a51298572026a893c2a72113005404a41699d6a44ac75a80b71c8a409c05d9007143e3f4c12f9129224e37946f3804b02d211dc80e90891022204c4238807090201b480f85e720e202540218f4d01c63fbc898c69d0d55038e10182af043e038c3f741699d6a02ec80380b71c8a012c50f8fd304be449c0b451299d6a44ac8128eb5016e391424180bb200e099c893804b02d344a4038901d1006426c0b48094a25702b478051299d6a02dc7229127009642244078070a24f3ad40178094a113111c8138eb50176401c05b8e450096023478d90892052449634b8e3aa24318dc236511f903e20ca88ec71f222f0e343ac4169802a004c028909d1f42026484482b7057a3fbc0c6817d20523e140b489b6a22b0b24153511383360272886c09101aa0404114802ca2071a6c34c8708a2030404081872b0ff5439e39481daa1bb06ac0be50db841e187a86ac235047218641a350d3831a316a868c45d056e189436550b989e2116a784c2031e1142be256869b2175429e6be87090d3612b2850c2e30559427e27e84c8a133161c1dc81809dbb1a5c2588edca11f3c6c407806ca11315dc2be902320d23e12843c0d7099138560138238821738541a341058216004c08250818af615f454e507d8d3a0a9a837c6190c2241ba83dc77b0e1141e635484aca0ef1614384507585c643e256bc78d0ef635f456b8708a0e7011c11c8027020541c6309860d20df35f42c9877b12d141a60cd80989fdb217c4114feb801211722b6c56f0cfe15b27eac7e90ec61f027e5c4090ede1f02400c61310013ed62fb863e9f430ae484e4f9d858242da7c4c49f0d553df630286aa9ef71a5c3554f75859a43e20aac15521313dc630a86aa9edf081c1554f6d880a2a727b4c20f0e11229645388028feb1fd44524f518f5e17021dfc773077d3d3e1b78121823a04840164f4ba13602627a2c835102a02627a0c0cf02dd3cfe0d488d303013cf685c809e9e631c9c2754f2d84060a72795c63308cd3c9625a90ae9e4301640164f1d9006229c22d4f1b809642ca5a8c20916a13c26160829c9de308140164173819e05ca777c62708b93bae15b82a69dd303540be4edd8c661b2a762c04b013138b6258846896a3183c3178602960b15dc2e184ef08ee116a55cc4b300be02a2517c0d50205286635182a893a70a0c0454169831a05a40cd8ad12046177c2bb84b50b8d2536319846a9213024c02c84471c59241e39d907684bb1c4412e48718a3621c2482c4b9157123d6049895091e712d451747318e62253246dc4af11b51e9e29d8b508c571cc431544f58e6613d23a1c733211d1cb639687428e8f1cb43a347418e5a1d023a2c72d0e8913de39984f68e5f1cbc3d347a98e5e1ea23d5c72f0f551e9639787a491c7192c83e4333863e0cca19bc31f066d23761f69070874f0fcc1d348d3864a286244dc4b91609224625a89d290ab226c42a483b913620ea3fac8910fe921864488860904b22444124819912220623f6c9070fd9211e4838846917b234c45e48c5921223ca442c9091109230647188c08fdf23d43f748ab91ea22aa3f5c9050fd521f648288dc8fe32414462435190fa0d42006c7f100191fb63f6800c8feb1fd400647ef8fde00323f5c7eb00193a7e048808f03810cd639a8334827b1ce409e493f898a24fa70bc7371c2d2b3e39c8ace8fc31cdc3f04c5b8122) (ReplayFast.packedGroup 6 0x12a4020805700592e4e1eb83d907a2333a5c8cb911e962e3c1e38b929e972e441e583cf193531f69038c7d0ca231e2759c04b1e9601c2615c19b073e30aa717c323065238ba64cc6330d960ba402f846f08d6121c2864b91972232641ea8ca68a4f149c759520d88ee40c26aacd552417394424090429ab7345c689866518d92d1e07f8b46848f090c1238c7e9a83374401642e185ba0b841b74d3d84c20cbc1134d3b909220ca5afc60d1af92d6e08f802c96b30c9c1078d7c969f083c1534b498c7211ba5a3c72b0691149e75e82b51d41147e28f8527168e2d242908b4e968f14a42918d408a4f147c69d8b470a7634f228fc51f0a4e2d6429b8b5a8a4f14f429c8d5a8a3f147c292852716bd482623a8ebea0cf014404f4f19a0ce066c78c51fd8336415a8fcd1fd23f14666388919891d323ec4744c038cb2300a903c66b0caa352a648c6530cd219b464852058e721cdc3635203809601c2900c4a7012a005415551ff80c211aa86bc047020135566aa847908fa392a6aad031090a391a33fc67f0aba1d6a6a9c311167e42726a8d095104d1e9e86b87a71aa2148c28e8d549aa3354c2978d5a8f4f14d43d385291aa147f68fe91ff0cda197c64651ffa3fa324c3338d70a3fb19a43378663191547ee6e8808aa3f347e48fd8d450cca35328fdc6610cd6351a8fccc7b18fa197463b51f780be236a8fac05108b924a60498928a3e7060486e817ca3e31e8c2d151ef89e247b6028845aa3d71a741554f3f9e7e05f28f4c181004e0aaa8f3c04d08b5479600780948aab1224045855508d1478e23b8e4aa3c3094c31f51df86d219028eec7630fc316ac3f051db8b0605fa3b2c7650ece12b28ecc3990aaa05928ebc1ed0146071a8eac3f90f49474e007801d0479474615d829ea39f122c02c894ca39b1c443a251cb8ec20eaa8e4c3fd1539471e3878535026e0c1439651c58e4a1da454e90f106aa101487c87faa3871bb437885ab0a1a0d943de4e3d8e1e14d43e48e3d0e5947060758136a37f1d8c3de51bd8aee46ee25a84ac9e8b01447a251b38ed20aaa8d0c207094e15f42bd90f705560b2c54e519d881e1f028bdc4c91f5945ae24f91679292170420787baa257467477450dd880e234a722c5771c8940a625386aaa04b15f42c95023856e4272810c4a70b2538f671e841ea03f17747a8501d806244e2803c4db220505662be8180828f05640a3836e9ea312d47a84f4b9e96200a7f7c1ab1dd13f4e39a868e9f5b440c3554f858b0643727a6c2030fd93c0610182229c8b12dc2e144f5a2ce13d259fd09b10cd2cf60cc809c967712bc2354b378036022a3b8c583038d039675a80e5233e391235dc6a31e49039675a91b101c908568bd84ac82d31a5c36640e59e9a03940b48fad0ee206147c290212256004c62d81b71d6a15f40c08017011a02948d084ac81cb46cc780804b02d23eb401a87711d6a3d340c2812b1f0a40842be91bb203a111c35d88592256004c0078015008a316c0c08fd3031a101c8b584710902120c80f902511b6253481181c722aa0d641b481170246204c1a1846908da201c24f806d04be401c59b90990f8203941538b2f06322cea072c21501ca1fb259dc21704322cf459d8b39167e1f3433c902b0bca15ca59bd0291e023fbc1798f090582085c59b516b82d23eb4095804b006a24ba35dc4470afa012c0b48fad006a3ad4046880510222ab40379155203e11c481185db11b613fc25785c1003645ac23386bb095946ee3b881691f5a40840c28f8502563c04025803508ee01bc401909b1d8a063462d8013225526b60dc89aca1431a8c85051b990b6212411146e988f61ba28dbc5f70e1146d62818468a36746c475a47719d6a1dc48d8c04301290bbe2bb82eea35f20648aa51a780b2111c24488daa347002c14e47718ee23ad48cfc03d012946661bc8740a3170b0484e4b05902220c40b747718ee22c126f3c5fd08dd3796067803923152c9e27f91a50c7e11ba3b8d12b002e003c0098eb5204246640b48fad1e9a3914095808d1bca379c238848108ee120c80f901d204a236c259894d204611ac23490290c6213f48cf8f850afa316c0c084ad235a06dc3b885e50a9e1f04593902aa33f44ac0078e4508ee407423880170902407c46d902302d23eb47a6812b0072033c8b98833103e11340784b059d6a44ac00b8013204246640468b05203a12cc8cf8f850afa316c0c084ad036e46863b883bd11ea409a8cfd1991d6a44ac0228fd302d23eb47a68e450256468481191731066201c8cf51a19e9a033c8cc8b05203a12cc75a912b008a3f4c81081691f5a391409591a7234220148cfd1a300e9462e8a9881b212e05ba582d12b002640848cc81691f5a3d34722812b0072013489c880910862c147c28c5b031a06e40f190230ba6467c8154b05900a20c4722804d1d6a44ac0228fd3002e40847a68039011a05a47d680cf231645cc3f69023040615dc58289291fdd46a68d480f0964f1e8c59351ad8b261c8c3b28708a357121c4a651a9800e01ba8d3ceb5011a15dc8929026a347097c8d151a5888e121c46d51a3815e401a8d0c57702d23eb47a6803900ee454c80f84ff0bb617042e1840f1c2e467e3c39026a2e7033c8b94b059c8a013423b81691f5a3d3401c91391006229c22d84ef100a20c403b90212332))))) (q (q (q (ReplayFast.packedGroup 6 0x15d404191f891db1c643c887830e421c8c3c69215010204fc2d688b50de623b472980bd1f7d23b623880df0396411482d85750ad6046c572869506aa261245ac47101be019c23b8b1b1f7e106482290390aea15ac1c084ff20ae174c69284511a351c2e19782b5171d16b609f8081242a1c943c687230f061e4438c870b01ca16b4267844103ee22d44768b570fa22d52476c53b19d2039c5f548b599ca2d4c0738be68b5b133c28a90150b26105c2bb85ad1a351c2e3c887230f1a4854040813f099e1c2c18d80e5116a2c6c7df470b8f221c84391878d0e4a1c2c09f48b58832175468d470b899e409c11b8fe1065e327c673821918bd146e05c8ece89a715dc25785c0858f02e4248418f8636280209fc78d031e020490a87250e463d84082814d09a63b6409f85cf15863b8a09fc78d031e1c8c39280811ec20414269814d1db21e4475e81f7027e2b0c39287230e321bc428682c70e160f546788ce50a3633b2269c18f0e461c9408281ed03ee04fc0a68081242a1e343c886f10b262a0c05680bb0aee143426985ada0ae173c82244d38e4a1c8c38c82c709a616b47c991fd1e0a3bfc20b870b9a52346c28d8d228b5b3c647cb44d3985a30d461d8c27186e0f5428d902c87bf013423b806e865b09a40e6c8530e89063e04092150e4a1e3439187830f220f7c2c985770afa063c0e691b11d79073639287230e421bb40e6832d09a616b466d91c919420f4466845ad87ae3282269c6ed0e161bc41ea83cf07b2134c68d8d2519fa11441df8a9d126e3444616836506aa34ac0428a3302ca348c28a8bca89a74724655432d8e4a1c64376832d09a616b466f83d7194516b68e48ca307a23352269c3d5079e0f6426991c91959134e68083bf126e30c469b81d10b363f1a196c7250dda1f543e387d1065a0f3c1ec84d3196224dc65344d3970a47242018d0a865b0cb45c2840319f10cb667091bf126e103c6678c2502d607447bb41cd8e4a1c6416381cd17761f445dc41cd8b5a1c8c3908719039a0cb43ea83d317350cb638c8721065a1bb438584d317b247245cd83cd178d134e1bc87d1066e134c51b88f9239916b62ea85cf1f8d134e3328bd708820c6c5c541cd865a08740e68451172d0cb660087d117fd0736196870b0de2182410e8b9b0fa22e5451981cd0a422fba0e6c7d10e8a23e40e68bef172e12f426942c78e4a1c8c39087190e161bc45fc8bf517ce2ecc1bc845117be28cc5f6851b097a134c45a81cd058e23e419b860923990f7e0828593031f3ccc7a984190aee15f47b58f270ba6061c0c98bd116e2045620081c306b210fa040d2150e4a1e3439187210f061e4438c870b0102063c58e8115020a3d8208ac3df088204542d688ed082e3eaa2d6cfb10836402208ad217022a03a42d648ed8316106490b43df80ce02e44768b2107be3a5a590c0b9242e3ad420c8fbe91db0bd418c831b046e3ad4476818b1d2d23b6476832f1d4123b65d88bb517762df45cf84cf048619944764b1d831e1e344d6c0b71d9d063e39187250102041490a878d0e421e440c781fd0bce3d844d68b1b81763b3a540ce1f208926b60728e53202a411420b8131022916b60738cd8822b045458e44cd888e38ea1efc18b1d7908fe1978b1a831f04140c78f611f7e08fc5908453164508fe0958e52831f04147b08fbf0316039208acb3901da2d02040c7190f221e0c390878d0e4a48542c6870b0e4602040fc8a810252173437681150aca057c08c85ef092212645c284af07be0dd44d691c30236118c2d681651dd20dc454e9045204e380c6ff8f931702061c5e68bd317b62dac5df8bd5099a0fec0c78761048a17d411f49ada08a409c729803519ae21044038aad00963c4c4d68f93030e2f645e6851b179d335e0f481eb031a061c7748f92822b1e44390878d0e4a485439180811502173408a85db0a9e0dd409490271ca6415c01a8cd71a1a20f4420909b100e45540378f1308ee40e4637c05f18dd34360f481eb0326062c7c98f6115063b3a66bc04900960134789903918df12cc2344bcb8b3a22e608988b8973312c479541158f221e3490a8a81022a0dd620c80e4822b1e443c181f90e161c6439087230f1a1c9490a858d010204645c2811502be037c3788a8117320dd46898d171ab6335c6868c6d0706086c19b8a3711f2473428d8d0f050a16b47749027030e3e4a1bacbcb19b234746908c6f06ea086c3338337146e23e48e68e1f8902394a5e5c4511a5e14c48224b9997962f342288bd2970b0e4421f45c982362a5208cc36506aa059208ac1f90e321e443c187210e461e3439292150102057c09482590b92437c08c81150212010c02390ed0d1a189470f8b99170a3b0a5ccc469095e17ba5c2c477009a11744528074950307e47df4683809a42e21efc6830b92437c734408183f23efc0428081010604a42e68a8107be0392540c0e5030e062c5408f6115063e4a540ce7515023a2a1efc41903d620fc44583df17062e1c2288b8487bf0f7c5da8b99042e48721efc3df243b025411b8ea087bf086410d83de947328e40c0438187220e0421f521b830205f420383bca433009c11d5217963a2eb40758bcca42b1e343c19062a427066c76252118a6a1c3c39647958b221c8c3ca43358ace0cd2907c5b3081e1efa59dca9516761432903c2050946) (ReplayFast.packedGroup 6 0xdce0ef8e7d14f9077e4fe81d7221d074e0e98a5d0122024c87881d314ba06bc0e98a5d0f722be475a81df085e29f41f882f5078a1f0c0488093147a0dcc20f88971126107443983a7062e2bc450d86b323aa1da43c586df078626040ec836506aa039c71280df19b6250a1d3c09101261da41e184050639077e4fe808d011e443c1d389d50606077c53e43a793fa443c049808f03ae29f43fc8a1b05f62bc20ebc30715e1074e046808f03a629f40eb826d886209b20ebc1d314fa075c0118011074e0c6c11c8ea2874f3ad40eb89fd011a008c008808f0a4e08e43ad80c283bf10c406241d783a629f475a808d0046004404789fd047a075c0ef826d885e03120efc023002208f44fe808d0a4e1d7418c8a1a83af023421c84310a4d074e1cd8eb50122023420989fd07920e9c0eb81df1286074c0f9852a83a728f41b989fd07920fb43e1808d011e39d40e989b1122e20a20efc1d7004600441d3823d147a27f475a87c3011a023c0fc826d1cea26c40ef911b13aa020c06041df812202340478e5e83af0e9c4fe83c908260e6c048808d15b6075c0ef852b936226041f4816b1cfd077e51e808d002200840f6894313020fa457e41d7874e28f44fe8eb50f8639d40eb81df1362250c136c37307920fb4048808f1d3e21e42ca8a79158e045c50d8067010605840df82f913aa037c20788dd048609b457c43a793fa0f241f687c30122023c6878623074e27541bd8303083e224c1a588730a562b6c37389b10a723a7c2ca872f15f215442078acb037e148c44a89428a730c8c255802303da250c29d85390a5e148c57a8a99156a2b2c39a838d0e3e33a433f84bf0c061e12373c3c907da104c3738981031a2b6c0b581ff23960e2c57c8b47156a1f6c73446e795b6075c048808d0dce2602295c3c907da1f0c295882911ff387c4d8482983e639b474f8d1315f114ae8e58d24874f188c4fe83c907da1f0c046808f0a562b6c41480870186030417a8317039607cc50d8421130226c4449816b06960e9a414c52b15b6343c54c8829128614f43f18af4905314ac56d83891a1e020c5a381f9156a437c28c8aca8a570e246878d23153214ac29c8ab5168e250a311c011004608e43ad88291a1e27f41e483ed0f862bc4183841f112621cc6ad8adb11fe348c13e86231531356e88383171436356c692c7dd15f11d6e1c48d0f0506021c0418a99128614f43ad8af491ff343c046808f15b6348c54c88ff0c45348e6918d250d162bd2414c08d011e0dfc1be8af512861c7c04188290c391d6e38f875a9d7b14ec4a14eb589561aaa199c71106653a8e1c38ea18e4a1fea73ec7e51cef0e4c4594ac790f2045c0b2475d947a023404989fd05320f34751426d912e224c20e8ac710e60764136872f0e22191c3e1875d15e9397e72f81911cf939d60468e9694f302440478a788c4714dc2958af50c462ad2734c52d15e923b638888ec9c7709ec11c4e1f82d626026adc6b30f9a1d848ea4d2f881a1efa692cd2315ea1c7c73b4d238a4214b429d8acb156a250c07f808921e9348620286cc9a3b008c008911d21ca08ea68dc89310e61e924cbc19b132d345e867829e922f245c06285f305ea107a689c5950e5d34468b28f089a1f02347634d0d8bbe07fa18ac091011e070425484a1062a1f9c3ef85c08fff0da4179472f8ec21cba1f7c3ef0ffd342e34484989a031d842cd872e99db1c7c6764cfd880210fa0eac1cb1d3e0752678c38d068d33b61c6875a99d30e3438f87fa99cf080c10f4ce583f2164a66fc40521b1336e05e81628b93111c22485c899b31f6c4594cd784a60bc266ad0b500a213cc77748cf9032233a59bc03f166e4532668c02b054d333e04e8cad967e0c42655c2032151329e3c8870898c3151c6304ca38afa328a64fc131193d0ce619c82810469328e1d8817e9943080c1504c9f890a01d262fcf1b057a30ee59f830e986f06dc06a8214986b111c8fb4c3186d20a2a616c1851e81309e1c5834289a713fc2694c25802606025ffc3b705492fd61cf82a097bf0144777419592aa316a027c04f032a026253ac00f14e92f6600e844508d52f56019913c97a701044c848e78d6e218643088e6979f01642354bcd8bee18f2039c073103a03ba5e5c8a500e52eee026847d2156229477741a581b206940be4bb587120d0a5d9c33f04692ec602f894c973f09cc1028234972f1864308870887f70fec3d44b8183323aca0cbc1971d892dae25c805f0c7211aa51cc3b105510ed60488587076a28e25abc697237a2afc2564b398c2a3dea590c0512136229c868809a963b47bc02891af11612c6e026845c95cb106c2ea81ea9587081c15246ef8e061bbc2754a8381b61322500c57711e926161bb91c08e87044c3a148ed86f21cb245ac063224116b6030915a8a37103c0c1445b8372060a09fc39f194d02063c680810a36394a040c78d163616b43c690450e321c8c3c68081027e22d44768fbf031604ac90a8419130a07ac03380df0e421e0c3c8845b0ade0e0450049859082201c80e804b1309280620c8a010fa234bc2298d20940334b42298d1e88b7116c4c2cecf015e3c4a22dc4ef0072012c89c88032136229c8aa845b207213fc82b48ed8f1a1e4481348b58f22039438c87910f061c84391878d242a020409f85ad08e222d44768e53208a)) (q (ReplayFast.packedGroup 6 0x15f40bf48fd80be111c0478045040e3bc401682df050208e411a861706761c2406e86a711f93bc602f8447011e01141038ef1005923f6022820711fa0a041dc82390c2e1c22781c5e5235a12b277fc0ab1d9d3bc655c82a51dcf101c0bb81c29dc73b8c23a84831c8d3b8e81b84771ca13b669048ecc9d7b3b3c0558ebd20b53b0e20d831290fb0c4435b887d10cd3af62418e529d6b164c3c88d7c986f15f461b4ea38afa3c7274fc41903cd39fe0478053008225b270ac23322e914060098e14837739ac00d8182834f1ce439d805f08dd050e0d3817e80b7016c0dd850101a6050c0934e758e7211ba736c0d522de3ba2734ce291c661d6c7274e5f809a27f271ec19302e138ee34e82cd0551389619483250301387e2c390769c3b0aac7b682a6986f023c61b89bc9bcb13f43844d5b802e00ac11a4d3d896e02a2692c7290ff5348e37686fd0c3d347639d812306dd344e39c8fd29a231aac390861e9a031fac4014cdb867e08da648c0371a7931f61bf8e3c9767011c8864b9f858234425c9cb931e952d461c291c6969300e48a94b27895e2c9a556c03515592d1e0c28de484b70de412d4b379cf6347257ec48124192be623991e295eb324463e431f8816475a12ec31f04b910a6200842883bf145c0ef4af180822e7a397c3f70e5d2bb62588b4895b70f948e24acb86f24732563c11b23b12ad62bf914a8e63193c3984a99896e06f420680a894fb0f9c7514a798d3a3dba19ac7e3066929763529142947b1a7c5a8493f8e7624fa50dd09502e9042e0858236942b15f426649fd88ea3bba2aac28700823dc430a82371ef608e41028209093e1e1c4fe801d0aa927f6245848d0c8a4474347455581161a4434a83990c8a155445949e3822e071a4eac3ff05e126c615b90f893371fc42d141a9835210741fe81fe93031ca430d48db888e236a4a1c03f029628ba490c9210d8d245e0208e3a921b177c2c9490b8912444247fc047176523ee40f8840801b208400642a1908a433c15043ad8d3a0eb415448dd80820a0c10388d58c2a08e244bc6450d2122560a88b36912712bc25648859092216a441c0fb005921ee2c684ac90f313fc2438b989053017c8d547ff809645523fbc05f23491de62248a148ebb012c8af8aac8eb706148b9470d82561b9e0c29156877f160c7f7417982f20efa367c25f009600cc364c62300e119fe23b91ec8c47200c2ecd09b225114ae10191968a4f06648b1442983de2e12210c4af096a18f2199c6cf093e1b2212dc33304b6466220ec0d502f50ea622380631de10e9e35f86c509590d2e16789ca85f30244046826d95523ae20efc5990e8503fe39580ff2309075e386866507061d020d7c091012606bc1e290f114ba27f41e8898083a70e1490841cf870619ac3a341af83be1f0c0e985150126023c1368a7d035e2be43dc87db14ba2bd457881d706fe225c44988fb06961cb43a386df0cd619444ea8aed049627f48488a1b081a38720d7c2f903be03943c4877904da29f40e980910046004404987a1075229740d783c3074e08f44c084071362073c73a85eb1336278c87543a984da29f41f881df01ca1e243e180910126023c0eb876111260d2c43991cb0e5e1e942ca86ad0752286c20e89b108161ffc0e4441d83be074c2cd819315b617ac73a43a98ec209b453e83f103ae224c1a5841d07510be60ef826d14fa1f0c049808f05f229741f681d711260d2c439842915f21d841d487a50d5a0bb4210442984da29f417c8a5d03ae224c1a5889711f60fb40ef87c303a61454049808f0fb62bd4578837f0e5a1d1c36f866b0ca227f41d489d515da0a6412587f71435108620e8a1a862b13741a3426d83be023c3f387df15b62be42148a5d07ee09b421084390bb20c5446a890f136222142cd91cb1e0606447d7442183be1f7c57c842914ba0fdc210890f110a472c89681f111fd09b60ef808d011e09b2214c09101260f8c878442183be1f7c57c8af10f8617641fb876108521e9429386b31435075e21081d713f90be60ef8091012643c43b483c313fa1e24202910f05f2286a210c1df0f860fb4295842115b607744c045d983be1f0c3f387df062a2b6c57c89b107ee340229cc8d10bb114ae0e981df0bd614ac3e1808d011e21ec20f452b83a60dfc1be8af50ace250a293c4ab0942024c047890b05d9107614c89fc86e7048c0e441df83a6043425586ab011a3b9a0e9c4ab0942074c4fe81df06e62bd420e89d506360c5c53e8af10d56286c3e98527053229743dc8af90d9a1acc836452786e62bd40ef841d13aa0c6c53e8af10fa6074c04680931d5910760e984ab011a10743558ee6883b12ac3558af106e62bd41c181d30fa619ac3e887c514fa2b6c57c91dd211a100c3b191bf159626c43ca8595022621c455a437383a612ac0118011223a08f457886ab1cfa1c644598a7d072e275488d8fe70f9a2be43dc876307d21e5a0efc4ab0d5602340118011011e077c53e837315ea107411e82391a1e1d6c29580be883b077c53e89fd011a149c1f3841c8a5707f40fb8ebd15b510761b98af503be29f40e98011004228f420e8a1b110624340fe81f713aa2b6c4a181011302446c29d80e71e75107604689fd0a4e077c53e83e314ba0a648968981147a02440088093004207dc0f88943020226c4073816b1e3d) (ReplayFast.packedGroup 6 0x62c19780ee8237046c2884f1d865e0892464c5d109e2064c78e8187118e232441888ab245605ba6c8d05b08ea40e26c7c6f70c3d357e166907c9abb36446c7836e98ff31fc6ae866b1abd344622584a51a214916020920ca4873a9415980e48b4720c446385a29187133c3048454904b20944614e959d76061c74a52418ade15e42894ca78efe329a8a2c6f5228948fe4e28e2aa47b0e440b0523b89b2035c081523995ea35346a4865918f548de222810aa46b1a7487b82cb040e485c15552338c9247d2485c05912151dc63b88180a463135426451a98aee46a2917c27904e20dba5ffc2cb17fd48b61b4835702c148ae00390b880d3087c003806901dd48a618e922386ae488a913c0590912022c4288574a36746cc70e509583224252912ce5d0d1d488e1aa82f2a27f1e343bd913ea4433eb406b917a97eb080c5fa490d8aee243290fcea3137a101c90b521d83263bca90bd1310f26234a90ac605226145ee814917a912b123444a4cdb8c2a336a8f8d0290b0a20026a0c4d70e112f4e0cd91f08bf309ec020920d01262f4c103823517621ca430d86f708961bf42fc8e1d054e03541658d40a417100c36642d385a6482a8a1c3292285484639c87350d25483619183270469482e16b836ea413427435891f4a403036c384517784ea45da86ec9bd21ba3a8a890c323224147fe16789b6950f0b3c54351fd8fc644728fbc42f0639478e08b815ca3bb40ec23b8e56a3b30c9419382aca3af162425651d1995e330c3e48cc0a39b37a423b8d84865b0e0c19651cba06a11cc820482d905a0fa28e3c7292309471602c846c97a709ec5e945098b5a142423751c38a6a1d12497c04b125d470639b8332a32346447104841829a13744205031a38211fc23a9030a383410c2399036a2fb1cd439b87e88ea312c4319875123fe45f413a51b99c3e060a8d7c813115647ba8d4c4ff095e170a8c6d1750e421a5230bc6170e4a08da3a8c4b10c66253434991ff00c61d441b7917d85ae1ec419951758d2a1a4c2fb862092d3136c4b44f0580be11a2547c33f1e09267e156899f151d45ce28b917ca1d7132452340d381a643aa8b7c5e50ae945960a685e703fe29f408241438afa050a8b1c0d30a25457e0a684dd0205456e1338bbaa2af0cbc65251539b2e2ae28a6c44b041200b28a5c5d3083607a28a1c323020d056e6e68dcf02b544f61718e6aa2731c84310512d8e8e22dc3d246a78d4e0a9a890c38706dd4436905847f0906392a479c5df0aee23ca29fc53f015a3b3a883c6c30d1d3d060c48f40a04f1cec39b85c49f2f12cc8134a4b8e4a0d1a520c3ff0879230639a857290fb1cd42b748419d42041229fc87d1dfe3b3c29f90148fd7061c095832f148114fe29f8fbe8dd3105c7e1453fa21a394c3f5803520ae4114374903900be12cc29f8f02905f292c7cb453f806a41143749039026a1744267882f1f2621040728a1f184a3f847fe825f055e080c03a88051012216446090a90a7e41842779106908304d420a818b03d620fc4208077100e46a23f5ce53221a1faa88dd0a913ce40b23f5d057143e3f84781825f006a04ac03a904f100a200c03b8831108e21643ad8f930afa1fac7fe8c2501ca0ad4197818b043e002c07747eb806a0abc10190a9214a418482d8829207201348c687ea949f064c527875aa21f04d40958f58a21b394c7df910d143e413c8878f9303720652887c035208a04d47f0825f00ea201403b8f030dcf133c373510d9ca600d48278fbf0bb60bbc7b0812b143e3f8412f8075100a200c03b88a7221a3e4c0dc8e4509de13fc8f39038a21b3efc1778f610256061406780f1099645fa0f5c12d03d5437e20187be89af135c86f510788d211bc3198498a1eb18ec23750ed830e0e7c71e50eb81aa070a86fc0d7156943463a7868ea0ef41dc24c50ab8412180a84ac39f02e1345e15d8d16a12313ec7a8507789fe11ba836c63308dd40b615d82b10621409e243846a9f5712e439b873905c61a8c368414f829e3eaa804c041091a274a7f7c36506d20baa06cc0d900593f9e1578f009fa700fc0a080d302053f1e1b181c284e709fc139836e9f6312348884fab8676435a47fc20711fd0b7e01680d305bd3b9e0a080d3024d047608e8ee69f2f064c7cb4d178562345a5d8c04104fe2ec27cbc187148506f60de82e715713dde6c384771bd5069e25981a690fb381443e4f6d927e00b27b5cde908ea37ea43ece0110fa3bfc79d4f5395fa2be47234f4b85761ae279dd03908ee394a799c01b0142316a795c5e50eee1e0c4b490249e4f08146cb4f1f822e036462d4ebda12e1d6a47ec41b0ba6079a0f5c18b03d521f675e8eff1d9e23f443e4bb1867608d247ec05f234a2a0243ec4b308e2017c235863108d22ec4540850309fa3c7c47e8fe110fa3e4c72990571f7e00d4226882f1e0746c47b0482f82561d6c0c280cf105d21f602f8471096611a427e901508d618942238c2501ca0ad482790151f7e3094072841520ae41840478f030afa418c22084ad136a1e8c353887d233a34d278fce53006a418480a8ffd0576113c50f8fe104be080c15791b91e592c361588187073e47445868e3c9e3b064c2d0487d81520adc43e4f199caa12048234c258762480461280949a2f10541cf83111a2e219a781c57d1e053c1606a90d69de3))) (q (q (ReplayFast.packedGroup 6 0x199432c8d6c99031cf463f86591901322633586510cba32227d1c6091f45244e340813c91d71acc3d286dd11d6244a7cdd02b1f360e7c8025277849e17fc108527584363f7a939d0d9077a03542c38214a4e30d8c1aa828aa3470ae489482af234549be0cd8eb2a4db0e942ba526b8c6222428f7c47323dd0b9e1738e6a91d314dc0e788e90db90c5688e838d062949a633c8fb48cf719ec7da52678fb618b2932c3b9133d498e3e487cd1925495612f916584ce3f7a78ec0911e3903360e580cc91cb09c4472512b89ba459250ac091142932ae1578caa91e7184492a471781aa44aa19bc717066d18a62bc86288ceb161433a41b3836623ca773c0551dcd3e5e02f8f96863f045c18f4c998962326210ac091042901ce0188072a35b129c8d652618ed612b2341c47b0d05497e23c8cd4a4bb06444974b4783222d1a92dc12b248949662c1818d02f946168c2808aa4af00cc12f8070966b183459a5255841218e44485253a0e23dea928c0af0a7d1d46243875093cf1b544f34ec38d8e248455f4d578db23b0a69cc20723652b7e2418ade96ab34e45aa853d1aad493e17684050555493620582f098fb0d84383850c905b0fc463e442386aa108c202882c987730ec04d4b3f85722cfc8945245833224ba921c47b009a1a0c4528dc08d7b1af412985fca46313f42c452258a7e030a8dbc0b506a1424e4aa817c9127160c048844711253ebe84982a29ad706ac62d4d3d8afe160425384b50f5e1aac3638781236d34de0298d3c977f093c2ff864085bf023c10382de86ef063427785c50b323eba08cc08502310cde1bb80eb066d2eae38386f309c52e4e1b3835d1f592e465c88b93177e2eac1e48bac977f0f4c1e68bbe9a53489469b8d290f9a35aa69bc7cb0fae34da912c7d30fa21f146954f51808e0cfc11e48918d32180a2dec36906ae058a2d7c5771ea216f444843038606107a2d2c5af0b4a12b208fc4c5023e0372910c05f096611aa8ffc14d23d7137408251a3a1263cb28b7c6f30e0e0c8c19481010212053427150c1807e4302515c4b51455459e13e8615046d1b2602586c8a143121c31986929eeb0c9c191804504693db634b91bc9bb30c94194817a80d3002403449e7a1520aec187c9e7061d36de1938325214136c66db82bb057a36c24edc9db1cd52cfe59f830a9b6f36dc15c8dd89b27012c8944d5d86be0d741a983611aba0ac46c94f218506186a78ec325065205ec71280a1094625b26e9c2b5055e374a351c41512dd0a961af835d064e0c9415282ab0d460bc2736c08d1cd93c1610180371e3939b601e8ca89cbf0d4c1b083230652010c71781010172059271ec165020138ee193832523fd30761cf8c1c9b3b0c9c19291ea9b3309ec9224d5f922222ec27b4cdb85b212e434b86ca99530c9c19484471e4132862238327065200fc7904bcb8aca05925afc57d1c492d663c68fac966b184c8534b3386ae0d8c21f4b2b80be12cc223808f1e0a2f647b64a1788d628cc23748cb88263f52078d1a301e117f62fe863e915b1ca4384488b89ca2cca33ac4fd0c5119ce2438ec68b3f1e8c59a4351815e3a44066c0af01990a563098b5e819b03349264263852a2f342228238819b02bc06682631d9e3dd47524263815e098c1a88ec8857f09f466d4263815e3b2415f859f1b3e098a15fc0e5052e00d423b804d0b3e115c059808f1d9e0afc6cf8d9b1d0229c41cf86751d9612dc33984911d8e04d40378803114e397c58d8ecd0c4a09f430a86908ceb366c6cf8ecf08ee38f441988ab1cbe479c3418ecd09de3b1c13e86150c2e137491046738aee135c3c68a1684c7098c74e439d84060e722cfc0af01663a4470c8e6f0b3e4654766459f819a115c3568ec90b3e3b3a314c0db2461182e1c58a4a8c0f23c418e45a3837202a227dc49f0bb613ec8b3459f84fa18543c982370d561c9447883470d320c741c6922489a3036c55a40cd9d3a367c06644538326168c3ad43dd896e28021d0c4f10d061e8c45688cb0b3d033605780cc873b033c1cf87ef10b632821b8c2b317e9033676480cd249a098c1a8c7931d9d098e7678e9108ee00ec22b80b304c6124c76686090c4e099472f8bcb115e04a409a87f31d8e19cc33a84dd0da61cf48b78ed284c7039423b84570166098c7529243057e3a04538839f1942216c42e88ab106a479c0b88e3d09de06347658e45096e15dc2ed85cb092245b465442bf8afa39b2131c0e50d5a38ec6af91310056184c3c3877b16b23b4c47a8419096e02947658fcb137a1e8c74091c9032630ca066c0cd1d9108962c181b902f903369268ecf0f263a44072804d08ee00ec1ee8203056639bc6cc8d9d1b3604ac0c5832f17963b3400680cf1d0215f41318225108a212c86788a7104232847968b1b01f20e6c1ce83a1057e18a426880cc84c70cbc01d860b0c0e114c1318fed01f1098e19782b319423cb41cd839d07420afc066400d801a48aa066c0b3019603440668183118a06d40db835104ea0dc4131834302ba2caa1eec0e5009a11dc7378ea503160cbc71d839b0f0e407476988050832222c1ee524d81663862925c03304ca2eea924c00b05452f2e23e804d04ca2f2c7774269870609a27f5c72503b5238635b88df11c221644558feb0539491e1978cf291cf239c79649ff93d2086c4ff522b806e) (ReplayFast.packedGroup 6 0x1bde1c58a1f0ff514661c587fb143e0e2c3ab8b8507fe100c08e8347085210743fd81c5179641ac28c8ac31f3240bc1cf90028d4f0a647554519978a2f1c3e28bc8839f2f845c18ba117c62f9412187c5039d0d065f08bc117c62f943e28f9a859b0e2c3fd81c50646109c166827d1c2248ba166c1c5059a484470842cd884e1f0c1c5834701f603f43fd81c505ea04741918435040a0ea41a0851901660b4402e816511ca220c24d84a30ef2262c4b9896312b602a40c08ee303860b342f087ad131e25fc4c986b311d114661a0838b0ff60c8c21a8205084e0d1c07d811d01fe35243b886a702a201e418c8883158617244b9895f12d6258c4ab897712f60a6428c8fa71f02064477d41cf97c62f845c181cf10a609a2353c38b0d4e1fea1a0c38b0ff60c8c21a8205084e0d1c07d80fd023a08e41a080b301721bda1a0ca1f03a30304136805d0302128c92641c58c8e0714676838b0e3e0d1c0a8914114fa0e2c0e2871f068e03f439a83230c8e0e9421a8205084e48bc11c8ced087205440e885f7228a186a0e8c319245e1e7c87941c587160c6c0fb81c5068e0574394808523f107160e2831b14fa191c1a08923010a074424946f78ee209b20e8c1d103ee0c6c07f864714fa0c640e283411246305c60182f91912186c37b822d023a296c200841d16032c040724c1783ee0e2c0428165068203ec07e83230e7224ec11c8205177e11146b88c8a9247191c8fc893b15e9074653e8341038a0c6c323811d01fe0e2c75191b103a2248c49d91f892470c8c1c580ff023a29f418d81c506823a8c8d881d10e7202141bb85930952128c3b387a9086a1e5a0e8c1f715ea300c042837702ca154c2c987670aee1e5c21387df0386248c60b8c3f0caa31ac62a8c83183607446434c3f998234246218d6703a2358260bcc7f188232fc68381d11ac9248e491866b0cb232f461f8c811a0a07446b14923924619446298c85190231a40e88c189247319c60b816b1d15071618d8a7d0c8e0c8c47880fd01f602540e28ee915e9071653e831b11e203f44918c8f0c2204747518095068203ec18c81f70c8e03fc1918787170a0d8c0e282630c7d323e3238c8904723dec222492383ee0c6c53e832301fa03ec83f91f91246451457acc9324722bd432b866f191d248e17c8922a28b29f430880fd012a0d0407d83190c8e047407f8323228a2b3c0e287a9094606028a2c263075218fa491c98d12462562131c63b0d2e12c46b886cc838b1ce4308831903ee098c567869706c609545c28a2b038639ac0e290850236481c26487750e1141fe04a86471dd1300e83f8c03171219445c54c038cd6300a83fcb8d181219546024d4988023522774c085063207dc8a0849301820ea40d38ab91d2f10d42144d718e6e100c8904d6f81f6453444184470c81352e1ff873904a64482584cb0916163852649d23915ea35d432d8c929a931dc40df4bcb8802109420e826c86ef07ec5e541d183a20f441bb4c8b89621b34253909f148d238e4718ee91a9619746a446618c0a322c3304d6d9d16061c74b4d479afa164a6a2ce7103123a126a1c3470de20372329cd430ca635b43348d6e8ca7195c3298d709a87351c6a186511a893ba632f86631ae93746602864f17192f0e5e18bc70f8e2f223b8c77102f51ea612787a89917199432e89dc8cc32784585866115ed3226644907f1ae2322c6b74d4187162fee0fb843a94b70e2c19184470b5a220a3d4c2551105047608e8a7c8f3f0174353ca1f018104761fe811d11a50eee1c187a8859b10ec9178679021504761c583fd03ee10ec3cf811d228a0b24353411d87160ff40fb843b0f3e49f45fd83bb023a071c16690f701421294441411d87fa07dc5c2811d1dd20e2c3cf843b24fa0eec2f0816524e6129403c8882823b0e2c1fe81f708761e7c93e834117f60eec19191210ef20b2408e888321ee37443528d4114b53ba61fe81f7071610ec774831921f13ba607f83fd03ee0e2c21d8bfb02f247243cf8ee8a39338ac81089a321ee0b340e34ee9a4fa0d043ce4bfb9dd20e2c1fe879f077647241de90d90dda2fec1a351c99dd20e2c1fe81f708761e7c1dd82c924fa1a9c5fd91c89dd30e2c1fe81f7087644848a286eb23920ef41a38ee9094e49ce18c90f697f73ba424e84a3094e220c939825121ed2dbe5b7928317da16745fd52838b3616645f94b6f96e22dbc2cb8b78a503234c3b490f90f3949fe3b491c8a4fb0e2c1a3815d0e52245a08ec3fd0f3e07bc0e3811d08760174059802d008e05723cfc205040e1e7a926ce151a49220e07e888298630924051924c932b0e544ca8083186149ee01391b8a4f316d436351d789ba24328b2c921237d430e049869d14f2081c35586190c2246cc3b487790e121614256501b8e321d52802c57d012a255400a8ad323e53f4649b83329f930b3c50c4adb8ed22b6c3cb47278e4e187a45bc5f70c3d1ea635987c507f21d0445b87a89cb309241784e43811e12e48614e398f66102c2e342278d3a0aa2110c03300d90016113800504412fd63b98e1c906f20dc7e891651c7120de41b901b04be396241bc26104ca390a2fdd0ed106e217c5fa4495888e1252108c5fb04213e8e38186fd0b1132367d18fc88c0300ac10887030dfa18048eb4c8b8caa3232644cc89200a322c3258c8ea00b)) (q (ReplayFast.packedGroup 6 0x174200840316de1714765405d83a204741dd807f02a2053403c85530aca03ec17c80a1018201746b8912116de17146d3407f83be084c1dd80fb01fa074403c81c505ea03fc6878119045a08bc0b2802d00fe42120b2c95b12ee07343878d4b065a09144c341199a1e0eec07e82f900f207141c5832302ca0c841bb842502310c8613e808904521254441416580fe29d40b28425094107364b1895b039a25da0efc1df00f207dc19044a184fa383c917437786ee36848904321871602140b241df87760be40e88079038a047407f85650aa605342b48bf917e22fac5e384a11ae230342cb81df0dc21c4c600822f17362e341908b8522421f0c39c872f1812301448886af048a235c315432197f22fc46068597178e10041ff85c515862e9c14c8ea883bf074403c85690aca2fe42a98bf1094235c4606859701fe2fac06f81df080222e45bb41df83a2047403c8569178e12846b88c0d0ec215945fc855317e2165c19080ff17d612f4399898f131a053407d838b170a44843e187390e5e30144878911118a22ec2fa81df18022ddc92680a181423522250c1d1023a01e42b48bc7131e263407f8beb0aa62fc42b28bf9029a03ec1b18205170a220c3e1805d1a922ddc0ef8599117a245439787df18190eee1c583bb03ee05721f5c975131a25640e689608777021403c42f9943e309c07e809483df024403c811d07160c8c17c80fb083a3a8c0c0842903de10046a4849d0946129c2c185850b0e02cc51981650752124c1dd843504ea01743d4924d21a10eee37587fb1ee21e721d4c323034e017c1d4846e85f30e2c17c8079010a057217cc38b068e1ca43758c27023a0c8c21281ef05f107460e8860a85f348bc1dd41d189420fac0e882f900f204741c5832301f61074751818103de352424e84a30b0616146d280b31b2e28cc3d4805d095711bc24944a187d601e408e838b03ee0214057815d01f6352420e43eb80f20e2c1f581f7010a46c40ae43eb83a207140fb8852877710740bd8501184d0dde102823883a30e2c18d83771a4a1ca41a381d10c2a46c46d642858946164a0e8c32307160c6c1bb8d250c1e1ca40e88d7d00f203fc042828483a30e2c18d83770e520d1c6928233023a074404a8bca83a301e418d838b06ee34943948347010a07dc08e80fb04660be4890809503a10dde03c838b0646344c1bb868f0e3e33a42b4810b223a081421a43779a260be403c811d0716352c0fb808502ba03f41bb809501f60e2c191826d018210740c08d9709461ea21bbc1f7071601e4042815d06ee03fc1918e2b23621c9475080c1021629d41028e9701510ea63d4843485f30e2c07f8079095207dc04282f9050b0ddc2c94079838a047407f838b00f2023c01084a10032008c0468091095212ac0fb831b063235241d482f910a6164c90887251d420cd43f3810b0dee2e143cb836308061bfc3668a0915c211a42a782851a1e16541f585c90e1e14c45508a110776273a2e4ca57157627d43e283d120550fae00c809300422c245328a23140a0a6435983d11fe10ea60fb8079011a023c07f897112ea030447881511a1e39f4298898c859b38cc1cf8e3e839b090c13483830e1e0732123ce9906a23a3a0e7cd451d7101e63928078834709d434a407983ee0e2c3fd81cf04fa03fc166807902ca14543538347023a3a8c07d81c506460c648d880c1075238ac81085c9158e1d3c637824708522e143cb80a91c8a0d8c1f584030ebe29d436692690a322dbc5b68bdd03462f922e4c0ff24220e2c3fd83230d2a183c6a34247a04238ac561827d0a2a15ac637874f08522e143cb80a91c8a0d8c1f584030ebe29d43669269048e146653880e4848f025c17a8b6f048e17240d18b6516ea2dcc5b38b7104861ac428c45c997ce2e8c5f487cb11d5091e5ce8ba91792301c5f9829908b23fca0d1c09705ea091c08981a30e85091e5f78ba5048e2fb435985198f9643820d1c097117e22f441d891503461eac066903c875348442b3854f0bca1a543498c6f170a183c1b184030c8a35f425c90eb0d99073e166838b00f2059428a8347023a3a8c3fd8213038a0bd41d485670a9e17945c2840307fe0c6c8d888530182073c6378ee2875303fc166838b00f20d1c08e80fb01fa1fec0e28e2b20423dbc28c8ee3075235c4223831923621b340608bd900be220a28ccea3063246c4429851880f307141c58347023a0b3475187fb017203fc07d80b31a9201e442986a70bf209ec0a883230b92245c53a82051ae20c6428c90310f3e1cec21a87ad17b21b3435087968f5b38ac2d485ee8f3f471423484b1088917261c587fb068e054407d879e80f3054473e827b01f60c8c90886950c1e35f403c8e1509361de42e485930fce1d8c2e585ee8d4f0e2c1a3811d059a3a8c07d87fb038a03fc1918a1f0f5a05942aa86a710a73a5474447ad8f5a40a43c38593170a153c2648b928f5b18443c38b8506ce35f4837854f227d1a9e1c587fb068e03ec0a885550d4e1e7e03c879f1c291a9e50f8a79122e3e247bd8bd9063240c428ccbc117421a9c5ca42cd87160d1c3fd81c5059a0c6c28c8151017244743cd86f71d991e7e223903112e51bde30a86948a330b3418d838b0ff6146437b89ef0d291bde08e82cd170a0e2c1a384030dee2f2c0b28429158e159c5b785c51db5) (q (ReplayFast.packedGroup 6 0x1e1c3ef91b9130a073c57a8a04839b011c0208045002e004410981cd0f861e243c387b10fbe1f6c1d386c30d824a042568585039e2f8c5c88baf0452096a1d3c21315ea27d41d3858515a2073c502cbe31722096c5d749f5863a1b2c25c80c2839b1d8c0078987039a103c20682e713df0c7406149c5801e11c44e2862d13bf3b8c008800f096211a42619124938b11c41b187b70c7e3b8c282846c930f46fc00b80110e6e1eec08e91ba8ecf019c17a835306be367450f82931b52099c3b38d5d0f26368a3b3cc530db236bc3c38da28e271cec3b38712888b11147da823a930b0d8c3d8863e92fb060401382ac92f721dc67e497587fe0c643cec1f7141d03663b4879c80ab024402a80d892e70e1409d870f238525c683886aa92c31da456d89bd113125662d6846e92af05ac0d04947a2e202a2495c0ed01d224aa10dc95b12ce086c4c1493b83ee428a216c7110a76039c2168aca92671b1c12986cc92472efc320844b0059245e34b86c6922b105c158911a922300ec1d548c18e762302487c4890c722f3a47fceb509aa329a476c73b0e72119a474c35906aa071a473c3c512662e42472d143247641ea471c5790952127459a48e188ae189c5e68d7491af1dd43c08778918b1df43c7877885b7082c16d907c910f49c457448398d3a023425c82e320fa0aa400e802b015205e44a846e584be00cc18246e38eca2712362c36306aa0a4a1fad0f7062e23fa1d5c6091e0106861fa83ab034220e444345bf8ed22e5c3f490c30b0a036c362817d0b7e3f2a36fc6e511ee1cb436f86e31abe1e92372c87321fa1e9437284f6917f15648fe48bd882e0ad418848bba3ca469245cc0590916022a1bdc4c30b6a1622181c37b0605220e0cd8a1b242520ee6a892128f5b484c0cd80cf16091eae32d92028f530494773474390221cce41881708e5f39cc83e471389862e5a382c78d23011b86031863b08d51ac631382bb11cd1a9e15b907c8cdb0aec470465b901e026a187c30f19550c160259203101e42ca16fc04705bd04de29d80e7026e0c14476465387fa1f9c1f1843e8c5710343b191bf1c2e1e647b687968c1f0e4c3ab460b88062afa0bfc43f19fa0ff40bf45ff88163d3a2fcc38d0e3e042c67445f58e3a0e642b08758866f0cdc54989848b931c7c6784125824a2d6a2a9c71d0ab21d622a7c111097a03ac27b89470271128638e8c60874312fc59d42f38c8e1ab43e186d30f4618b46a78d770cae196c6bc885119290a462e783a08237366c2a98ddb0a9e38041488d9b1b660c8c8b38dcd0176372401a8df316be1e4c72f8dc501ca36f48c7811b0fd50a462a780351bb637ec2418d9b0aa636cc14880bb1eea372412c92031006426c8c78df316be3712148ce011bf6366c2a98d9d1baa153c21a87050de60d7c1ae8353064a373430f829104ca18247bd8c6509420bcc14c8c588aa702bc6ed454f886a3612298cdef08e637a221ac4351bb50e8623d83a088b70c94194858308b514b630280048943314c1af86ab189e1a5c2fe864918a112561578dd4836312dc2ef81b113bd10d605c8d9a8853287c6cd441d9bd239b46cd43eb86460ca486043bb857a30ea1d4cdb705490dde32b8af6865b31f42374327864e0c9415b89b71b660ae46ea42f9a13a105c6564263815e3b22122c5b5157d08a61148b8d17c619b4604422984522e0c3348b8a845319bc3358be0840b0ffc18c844283bf1ca431041d1815e3b041a88ede839b100c3de40bf812a02fa0e2ce851ce20614749411d8eda42f208dd09b103503f60648eff018903ee257849281bb12a4251802c81131a54845868c80f3047c06e84c10ad501761f3838b00ba01e41b18bfa80f3046c32380790fca0e9203fc97112e600b203ec07d1ba2300203ec07d170e192c5c4407d8cb219945fe407981fe07140e8811b0e4a0e2c75088f100ba077c102807901fa191c11490e900fa02240a881ef00fe35ba03cc0ff038a07341b381d1023a03ec08d872507163a84478820501fa191c6b883231806446403c824514ea4532122c63f1916190203cc1c503a2046c392838b1d42081403c91f8840b191c1178c03159e17dc31f82631275046e02e838b0e4a23c408d87e50489046e02e81df11e20be40e881cd08020d9c0e28d71064608144c4832d0192054408d8ab901890cb606480850106031469b89db15722b8482a43218c2a1a3a102c05d0409046e2ca811b16dd0916220814d0eb108b629f80c6840b07dc220411d823a0734200841d11e107be471865283bf07ec3f3844083a30734200805d023a07dc220860b083a0be413687871ada03920e6c05d1a81071602e838b07fe2fea0b2c5ff088a121c32241198802070a07dc38b01f6350a03fc98d00fe343a050c063096243d202ec05d14f901e6042908480bb01e4042805d0a2a421203fc9750a5a25f202ec2130776074403c81c505ea03fc0ef807f02a20174223816504fa124a02ec0a108520eec03f814d080207bc0e1811d01f6352425b8079011e01740a8855307160c8c1d48883249a08a410284351a26124a050c05d077601fc03c85530aca077c39e821305f207bc0e881c505ea047407f83230636059405080e506320fac44182051ae22dbc2e28e871d52369c1cf843517863b92050c093040e220a02ec07f00f2154c2b282f903a2) (ReplayFast.packedGroup 6 0x275e15a8c909227112c2238912938f111c2b280850921190622584470c8e19643208b02843b27fc4eb89c7043a270255acab515652b1e0cd8f7292ff07f44bf43e187fa0e1c1f0843c8a9f022c771445980d611642a74ac3952e2a442fac017089200a42fa4abb95562bec2288ac4956b114456e4a9395e6114455e492b925628d4073893894cb296c54687cb150922fe00b8029066a22fc08145b3894600a40c085b302f92606225898094b7296c3eb87cd15d524b6532892d15c529963eb87d51615296e58787cf15c51c76225861b0c421a1c6ad45f58ab217d488e871d020213a24dcc7c716150686571898b148a2c3c53189b912960f3c0b5810f0b3606823b3c02b002e1c843b349fb93f61f445034a5787ce4332521c4a50936288e1ff920a9437159c2f84337821e0cda2d9c5b3126d1aa600b80290202156c08446618cc21aa21a6c3ff05d509be5228a490f8a2932135c26f069a09aa4ffc9ff042e086451f4a11802e007c89744e38e46138a507c02b002e185411d45f98e6a00ac19188c519d2185441585f89413103c70b482b894a20aa502c2af1381280e2528cd090c70d5c43149f183fa110a333c6670cde2bda3d9c44b088e2bbc09e89d68cbb2c0c32e8aee8cb31ecc32c8b0a8c9b1cdc3b1877886ef19341bb8a9a8c9b19344f849f5888e021c24949f18c962a9a32cc65913b927be1a986f30ead277e553866b13a126164c28b0f16161f2454249c59416280c3e28a06930f129401582aa930b26143e687d31625261654687c5151124b63e98ae691cb0e3c10248d5926a14ec5534853802e007c8b447c1a136229c90447b38ca219544f047b1849619123b3c72504751cb62df8ed28e271cac0ed46c1a30629ca354caf313ae19ac57b460b8c1627c41e68a2c8c170f241e389e88b7f005c04a45bd8ef620022d8c02b002e23522c7c267060904ee08883850a5204ec396416386c20d4c0b1451f812215f489243b1876247a2288c421243502660288199013245845214465829a137447244218652036c5cb43a786ae0d1c57842f39d263ae40c58e7084631ce439a8af481f703ec0228ec884531f94307411d899e3d6a07dc0410c2a0bcc886811d01f608c411483a715ea1ce40228d9b20dd0bce08e80fb046208a41d38af50e7201146cd906f0462047411483a715ea1ce43088721008a18546cd8d7d00221aa400b84ad08421194118811d04520e9c57a873901f60bcc3bd8793008e010402280170022004c30886150d521c846cd8d7d095a108428884cd23c23ed487c836906c616f41de91f30a3e07247418ea71dae398c6158eb68a2319042de851f1d8d12ae4b48ab48467185476641cd839a08cc65d87c519710d0669481cc845303ec3c386150e6a26a480d835320dd03ee3bd8787002618542c6859101f61cd44d4901b0a9a0d4c2648b9681f7185430882310f0e047400b80110d5221ec07d83410b221634179877b0f2601140098af5045214442f384ab0a31144639c80450026184430a84650992366c5cb446588ca477c28843418bb6108473d8af481f7005c00886a910f604743c3879301f601040228015002618542c785db0b62177c73d910d18b60d022c7c2f3023a1e4c0208045002a1854354858f236643c406080e50bce44340f98e651dc23a246158eaa8b1f1634179801302fa07cc255c6a90f2616348f990f7030210140be85910956071c09184c8868346cc8788853068112ae2c6877b0f261aa45af91f3030205f45cb90f7080a0db40e342f38f0e18541798e7b023a08c4022858f097212cc5e684aa8b1f1e1c30a82f31cf604741188045002e004430886a90e4212b46cd8d7d0e7212aa179c11d008a005c00886a905e612b443d8d9b0b1e184439087131afa1cd42b544ab95ea3b32179c4b90c2a12cc5e6811d096e1e1c0228721074e3b4c76582f31da10e9e30a80451d9904760208045002e004430886150d521c8408e83a7027e12b46be81a709250e9e3908615008a010408e800f0c220e9c24e87131afa1ce425543a7874e1dec24c85931b3e25a21d3c92d093108ce3e587d1198907366608cc30f8e32da09fc4b3092504763c38793064a0d4c1ae8d9d16be046c17a87671aba10f46c18d8b1b0235fc20b813e81f7185407d8041008a046c3b38d7a81f707343b18737046601041188045002e004400786110c2a1aa43908b9701f6047412d8585074e2afc305840f081a0b9c118831d0082011406143a78f121e1c3ef8ad117223ae212dc4cd092504763b18737008e011400985bf0c5a46743e08fcb0f121e1c3ef91b9130a073c5c88c031d7503ee39b811d01f612b20e6c23304620114308861504b60e9c3c487dd0fbe1f6c0e68fd51f96261457a8b911d7507360228d9b04b61d8c39b8233008208c430886150d521c845cb89df03990e9e12d87630e6e08cc02082310c22185435487210f7a0d745cb89c50399096e3b180450c221aa4390825b0f6e1ebc6cd898684b71aa40208231008a003c30886150e420e9c2df8af504b6385c201840d153227ba2dfc7db13520d5470b43a78e6e005c00886fb08420474256425b8f661f6c3ef87870f121aa400b80110b4a1cdc30a8721205e096c1928ad111a616fc940425b84662e420e6c7630e6e011c022801304260734933862d233a1f047e587c30f12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa6404483250e6e1d8c32487210892111c5168a510e220de4089872d23321f7447c890114f628dc46885371bde076406c844909d61e2c4b783cf01c9076606f860b03b1044e14c835d0ec611243e1892d0f7a42342d58595134229dc29281130e8a21c447b890114e643f48828591175613e4275855b08ee037c09c8930858b022408d82f506ba0d4c3ef89f105f61cb2156c08902360bd41ae835316160b1439682ad151227c417dc11b064a01fc2238f6b1c0218544c389fb092a3732162cb0b0fbe2a24156c307140d0a6622584470c8e19bc32b866913ba04f457f424386ae0e2456541d788e640e209bc97708a2260a06cc56b120e16542eb40898e42193203fc07f14de2a8c31e8089152e01fc5378aa30fae1cb406c87e90e3245f4225844902361e143848769157a295206cc0d900fe29bc0448a9715461f5c39687db154e193439087250a762a6c518919911f228dc38a40d980fe29bc551863d023501fe0448a970056005c00f802903ae04dc20187df15460364192835314aa110c0f88dd91b8a26940b5807e826f2aac0eb8089152e00ac00b801f00522a8c3e5872d0fca2a9c1fd824306460d4c1ae8a310f3a10ec1bc8935039607c44d2807f021e04da121caab1546090c14c8a1305f627ca14cc1d701122a5c55187cb0e5a0fec3f28aa7058a0ab41c785f505310fee00b878908620fce04a80fc855b2a8c1628089152e1f2c39687e503ae112c00b8449003e0fca121caab01122a5c55187cb0e5a1f940eb844b002e112400f8243058a0ab41f9c9df1582235c3c2853f12ea0a640458437018d0b1622584470d5a1abc72e8a9e855b2a8c3e5872d0fca2a9c2fa838f094a112c224849b05321e149028de085330ffc5538975087624d446a81f1070a1d1c4d288f70b3621cc1fd424395562a8c24d81d7094a284c36686b3202d075e0448a97094a00ac17a83190636046c5518a1313a227cc1538243077a295414c83f301b22aac3e586b30ec2475443282c481b31f7c326872d0e321f445534089954603640eb8aa7055a2aac3e2872d01120dfc56a4089954e2a8c55587c50e5a2b545538aa315561f142fa84a5089611243a089030be619441e2865314aa0c943b48a9114621c941c48ea101121c2418b836721ee234a044caa3154e17d422584490e4a0e24750870913e608bc1b68367060e02246ef4653879227ca328c3f10f8a107c31ec30713e50ab655180d903ae2a9c3ee82ac8beb112c22386470ca204f454f42ad8e5a1f4c537831b03fa0e3c42740d981b22a9c0ebcaa30b9a12940158017093600a419a87e3126a1cb42fa8ac303ae2aac3e68a6f03fa0e4c3d882050ca628c408386cd14260ab452a80eb0d663d1c14c89f283af24d438c80170c9a0c8c8a18a3101d636f206cc9d1154600ac00b873d0cd6036434a8a9b03ae1cb43e987c514de2aac0fe840314ae28c411d927483af2a8c3e187dd03ae2aac31e88f70cba2a7a06cc0d915461cb43e987c514de2aac39081fd080619341a98ae782360bd422140d981b22b563f38a6e81b31f0c4e88383154619ac22584490612046c39087dd15560fc43a089030be6107c56088d70e121ddc1e2872101b227cc1e48a5495832a8c252849b0e7248149088e130d5e2a7a548c3d313e51d063a087470e1e14545358a90957b27cc1e480e48e2b1c544f946f3943e03f232ccac1154e114457b453b8c8e112c22386f30e4214ec32c4ab386461c943844aaf8e821d1c387851521c62af2535c59109c529961e989ec90fb1cec43e45178a2a2bbc2718516949329241e98a0693b329ac1e48a0a87db0fc41f68a6a925b24b453d8a890fa22a124dcca6514b629ea4a7c44b08921e144a78708876b1294225844909360c8c2e4864d0e120ed40e289929333005c01489770206073a271c44909c5253e25180290ed21ddc0c0826c928325043e587c515cd25064dc8ae292731c8c32648ad88ee393a3d8c8bf11e1196622584490cb2198439c863d0e4244d2325c7c50fa22baa31ec44b088e192c31e43bd8ed20ff41f183bc8e63404c8058627202d19766dc86af0e6107ee0fd90a28cb319644ec8aff0cd62c0a320c6410cb22762325c4a5002e009400f849b0052111c49989230d8d14ee09e853a83bf112c0ef46498896112419188ac8a7714ec57f864b15e514ee32e86490ca22bda297cf83202e3bf4808819b1332148629082bd05763be2290c5211df9148e22584470f6114861608fe88a2f148449e85171271148629085170a462aca290cac90a5e2aba28ec5210a3a2b2429d8ad48a4325044a7852112792bbe25184490936111c2858a950246171a28ec5290a462b9a28bc51d0a2e2502475c3770f662a7c3318b028d6b1ad48ea4249849249c417845998b322b62320c6410cb219ac57f43f987f223aa27dc57909f52ba6253916a8a130d842844a658b9a299238ec71b0e390ec634e83b087bf00d41ef4951811a25423cfc0590f3d2b6e1f28ada862b1cac18a46e7825a1b9a487c4b1121d0596127816495c3176c8d44a2f808628ba370c317186108a638c8228875312c437040e39c760ea2006c037001901a642480e280030004034439d85660e7227dc6ff09f514261ac850882b70a0c0ad4acba4222b822d7c5dd0b5d1fae01987ea8dcf00e43734a4f830a293a4ffcb5f1e55) (ReplayFast.packedGroup 6 0x111c14386cd04860d1c7d881fa850f14fc00f825305d20d541ff8347026e3ec42f5822c84d707740ef86932422017419c80bf01b21294251844b093600a4223918d04d2235c192835f0236367432286cd05d2028c0c18dcd01ca37546e28dd3073e27b2134c36706ba235a0efc0bf01be112c0ef87210c421e1c6f982319bee235a0efc1dd00ba037c30a828303f5077605f80df00fe112c22387210c3607747b588d683bb112c06f87210c3e186c19c807f0056005c00f844706b6077c11890d503ba37b488884731c1d077e1b5835b0e76112c06f87210c3e017419c80bf00fe111c11782930106077c3f385732061077e6fe844708ea0a646f18a491511017605f80df00fe112c17a811b00ba235c39081df04d2187c13d837884d302fc17a811b00ba235c0ef807f088e0a1c7bb41df846248446fe405d85ea046c05f87c301be036403f844b0892111c1e3837f071e1ca44c081df0c8e484434982130e121d7c02e831d0eee1da472e86ad070a0e0c1ea85f310aa09a4135834f151a282c4ec830287ab240c47786dd155d09ae1c1826904d60d3c240912c870b2c4c5448a0714ce0fb41e487a510ea0c0a02ec0df06fe0e3c39482f50236112c22480d9017e0f1c4c092110e121d7c0ef82130d26191c3e1807f094a007c24d8029088e0c64366864506d2090402e838516122c4c1fc8a24870b1124223838304d2215448187470a2a14f42928a9512790dfe06c80df017e0f1c17a811b00fe112c224838513c22794394898124221a4c384875f0532277417a87c30ed227241bf831907f2270a1bfc3f713820bd42258447063a273472e837f07921ab468d841e878f112c390862104fa186a1c2c02b002e0e121c7c0df0056005c12c8385846a46340b34379888e3b8a19cc0bf01be112c0158017088e1c843c486210c360e3c1bc82f504fa47dc08d869324220ce41698e5c86f3036405f8379026e037c390844b0f12186c1c28620871f112c224836106da1e121c2c78900fe005c00f84470de617ac0fc89d31ea50de621783fa817f037c06c844b002e007c24d872d0e42261409e81fd06ee0de418d88e5071e27c422083670802231405480bf1e4218821bcc0d90e5a261409e81fd06ee037c390807f0896005c00f844706f2187c6ad8a5706ca01742a743798e5a04f44c281fd094a126c223921106f2110418c86cd16662b2a1bcc721089600ac00b83e7118a3d5a1bbc35306ba2b9a183ca1f1d910bee50f8ece83bb37b423b8d8883af08747ef40df80fe113c06f413d92822c4c3258b0e826f24b41c240df83ae1c8c22480df09d6164456e80d915ee0c1c2748515130601fc09e813714fe0dfc0ee87470a72240209bc0d903ae0bec57b83070e5a1c8c22480df09d61e1c3bb84e9094a112c24d86950d1a04dc18d87390d9a14fc4b482a50ff1037e06c81d705f62bdc183872d00fe005c22383771ea6137406f86950d1a04dc18d838f0e72290c1fd843b22de235c09cc0952449037e223807f06ee3d4c28a80df01b2075c17d8af7060e1cb457d813d14fe0fc41bf8747120244141bc8945070a150c09b8acd0d5a044436f847702710e163f4872c86f3111c7a9855b0fd10dde06f80d903ae0bec57b830700fe0ddc57b8a7f06fe019c396813d0d2a1fa40418591128a138c29e85430e8e2b344808111220a04e21bbc2fb002e00a434a8083050629f4080430786ee2bea17dc1d70e4601fc09e80d90896112400f844720623b8c7b5851500ce37f4384875f0ed20bec52f8afb15ee0fdc18384eb01be44440a88259128a1ecc1bb83850e8e23dc4808873220a1e9435a81390d5a287408786e113650dde3e28af2860f16443bb8add0f8e1cb217dc44f00fd04f622584470c8e199c1bb88eb0f6604f433189e0858b0b145758599137d0b1616289af0b2e26aa162c59b0b3a2b220fdc5bf244907662238ed900fd075e03f844f00fe113455b41378d2a148c3464113888e075c82240d981b212943b181370fba044c3558794822704dc3ee872d0226036403f8a930fa6196209bc1130826036439b807f08961124496872d03b207ec49c878501ca0f5409b41fb81b201fc2258449088e0d841af8f6b0d2a1a3432287af0a2601fc2238de908e611dc6f78d85010615ca0ecc1130e6e1d8c12e80d900fe112c2238a3f148a114451a893902363dac180868d21062832089c7370ec6097406c807f0226076451f8a2d08a228d416287df03f61cb2162c72312721cdc3b1825d0892164427586a9175509762258449156507ee52287d11475044e06c84a50cb2044c49c41d98ec6036403f829903b224e454986c108061f7c39687d1156a1f840fd825c855b071409b425d83fa1f7c06c873700fe112c22484470be240c47a98ca70d2a0a1c22041fb83fa0cac28a8571170a07ec1e2831b043a09720ecc0d9094a044e3558e0081b31cdc03f8763011219241a9835d02360bd4156829901b229141bc8113150a1f7c21e893b13e20f144a5898b085a2b8a089c089064a036453187370ec61924522807f055a0f1c20982990112046c1ae8763088e37a42398def02261cb43de892d0836178c6e440d980fe0ab414c808902361cdc3b1864901b21f4c183872d13d201fc2238de908e60c9408983c713d9044e390844b04ba039410987890c410366162807f055a)) (q (ReplayFast.packedGroup 6 0xddc035805d0112007c46287931b49007e0fe87e703be005c04a872d094a128c2258025003e126c220831b063209bc4e28d5b1a2202fc05480c1091a17c42f789a715ad02fe93f84a5002e02542258025093633f41ad80e515ae2aa41e6896a811307f400b809501fa0c6c6ad80df01b101ae01580170e6e1d8c12e80bf01d61f7403581fd06ee025404480fd047a0c6c06cc21d1d3901ae075908d0fba02fc39b876304ba00a403583c502261e6c62d8ad080d7017407581070fba1cb405f87630f2a01ac39b825d094a00ac00b8029088e039409c87210f22025406c85b307d2042420489370ede07141e185e3054e1244043910682731cdc3b1825d089611244ae41078e32158c326835319b103ae08380170e6e1d8c12e805d01d6021c05f8139094a00ac18d8317054e45b407281138c1629445328a28820f017403580eb0d16021c05f8737089611240fd82f50636046c49687850e5903ae39b876304ba02fc6ad80df043a3f8206fc44b227102fe25280bf05ea046c04486aa817f01ac02e84a5017e1a2435540d99316263c3e9896e817f01ac02e8447017e24e41b083530a1e021406c848d1bde33645d585910a39036649c806b0e6e1d8c12e8a0f01b23732042c447010a157c24840bf80d61cdc3b1825d141e017422380bf010a12442b4856501d6373446b80de81d702fc02e80850e6e1d8c12e80d981b2087206fc72d125a100c49d40d980d61294225802b0892184c04490fb02363614155825f140a375205fc06b0e6e1d8c12e84a5089600ac00b84490052041c05f80d90c26022487d811b1b7a0aac6ea82af13ee27a4075892481b302fc39b876304ba087205fc7370ec609740358a0f094a112c012849b1b9a2b5c7ed406b8e6e1d8c12e805d13ea01ac03f87790ece022433081d680ff005c012801f0052111c1af89230c8237ea035c7190fb627bc326405d888e01fc02e871900d619340ee8f6a80d7017438c8735040a1de43b480bf028a0cd4014844700fe3b8c00b805d02263d4c3a98553020603642f180df03fa07cc2f384a303024774252849b0532085c33c86870d8e05ac587894b13ba1e8c035416b888e3b8c34386791ea615343a9855323ba14540b583490c2a3cea035c06b1cb505ae495816b12a6279456c8a8d160e2b14526837d08b105ae3d187cd1e5226840b58a50828b00a402e844700fe02fc08991dd1ea6036400b814501be26e452d81f703e20b142a38285020623c40d0892b1eb50686513897f0b36264a0a2c4a30936171c0f889b8817f036402e84a3002e007c24d80b7017e022c1cb814503b21a1c3a7872d03da26e40d081f10b8d07b6396805d0aa607f414c41a1828a017400b801f017e022c252849b12261b1c06c80bd01621c6439a82050ef21da43af81cb094600ac22480290d0e0a0c13b874f03021cb44dc81f114fa27540d0899f0d5626d4297414580ba005c00f80bf01160e5c06c80b70e321cd410287790eb21f8c3bb85171da902fe06c805d00fe128c224849b088e0cd40f68157028a02fa102c0d900ba01fc25184490936111c1b0811b239a02c41f58205066a07b40ab80bf8b8e2a5405f420585ea0d7c1ae8323094a005c00f849b0116244c36382f123b236c44938963141a039c6de41dd80ba1c6406c807f094a126c22387db0c9a0d4c1ae835f023647343ac8e1705ea02c450889130d960a94174411380ba01fc2238ee30e9e3d4a06fc8ad2069036602e873500fe128c22584490052111c38c80d90fb61f8c0ee870911ae1da40c081130946126c2238f5315de3bfc06f41dd9ed61d3c29840d9850e3804143805d0e32036439a84a30896112401487090ed20604102877f0e3a0fa402e871900fe005c0148e7d012a077408482ac840b017438c864d050e0364252844b0936111c149839304521104102831b087e1b3438e8363112d0a6603f86c115261f3455d4293850e017438c80d911ce0392143c05d0e32036439a844b089209ac38488c503be1da4136cb9101c909ae00b80951b35085e4c5896f0f9a264a0efc02909461cd438c844b08921c243b48181004a129424d8ad7118a0e4c1148441040a16fc18d8f71130e09b44af896712b6258c4b58217079a13b20eec017089200a42b082f681bf17048e581c10589036602e844700fe03647a98ee30e9e0c8c39a844b002e112401485f901be077465385c9062a040a0eec7350646112c224871f0e121d8c3a7872d0f360f9c0ee88bf1371077600b80950052128c39a83230896112438f87090ed2060439683b5038a25bc3e6898a81bf017425185610ace164c02e87350646112c224871f0e121d8c396879b07ce26e206cc05d0e6a0c8c22584490e3e1c241c685bf01b23bfc06f876307ce1e144d4877f0e5a214c50d89b882271d3c6c840df8b7e01742e4801f01b23bfc38f838d0ff645740a8811300fd036602e87350646112c224871f0e120e3406c87fb0b92037c41587750749037e00b801f011644442d8861c81b3017439a8323118902fe16291ca80bb077c0ee805d0672037c03f8017003e111c390826b0dee356c05f8f5301b24612121c95b12de0c244c540d980fe005c00f84471ea6022c0a583f2817f00ac25281dd03be484406f87210896112400b826b241a1c243b482ab1ab61bdc349805d067202fc06c801f0936) (ReplayFast.packedGroup 6 0x3da206c7d519b90fce17a811b0f26179c2be902520e2135426d913107e510267b491b2880f032c62d43fb8242071a1fcd1510f2602c41ee43f18b0e0fc21fbc095002a2b4a1f9c77b23e61c24013830e87e30ee40c143ed8d3e23fa118c62704610fae3c981ce87ab01341ea43e9806e3d321f3c207039d0f8e91d916287bb475c895891f10810f56018839c878f081c04690f703ba029c12143c3856a03921dac62321590eb625a83ac8767160412143b1896e168a1c2c4b707090eb62c086a104850e5e1b68367037e269a10bc4b90d2e481410b438fa2620a54123438d8afa0ec21c2c5db0aee268c12183498f1a1e1c1a44383831623f21bfc697027212e4902437580ce025c063430986120dd480c437d811a0de62bb8377896e090a1a7c03707390d2627d9102867325548f94183a19242740c682b70306009c4db4335870e0d0a192c05123450c6e25d8242860312d412e8300862b1f04401430f8c5e2242184c415230d0c0e17182a6860312d490290bd048501560c48f72802f005c02a42ff802e41e217ec0170dc50bde00b887a8243005c0904125802e0492179c0170c550b8600b895085bf005c72142dd802e451a162c01707b90afe00b85a4855b005c7b642a5802e2cd214dc0171c290a6600b8e7e8527005c61b4287802e429a142c017140109de00b8b5684df005c494426b802e1aea134c01712d9097600b876484ab005c8de4215802e0852129c017215d093e00b8f248497005c5d94247802e23d2115c0170455090e00b84ac805b005c016423d802e1e2404986970972390c17183ad143241f41d9820f177e1c24368857f005505e600b869700a612e472182e3227a05e44db8bbf0d9508c6158866c843b005c029820721f22ec416f421b85663c2210bc0171c86238c8144205814a26f20efc2b902eb0e7c0cd9113102220c442c81df02e907ee2bf880083db005c87c820717620b7417085ff0f51077e005829a83bb2fd415541d98ee60f020ebc81f0005074e88f816c839f1a748d94139802e1a5c25c808d1eda04e4317878722ca245a0e2c7392381068634b84b919b64814317813882d70acc8cd416585663c1209bd16704fa04dc16c8606828b15dc80f413d882e0c4a09dc2390dee059434741398d2e12e40478ad6826f12e434b916705b209f4366831d0ec60afc3ef889882270aec12f82af061d042620b8d2a820f10343618e1681f3092c33e8ace81e703cc60a8c2105fe30ba079c0f318220c0460c40f385fa0c24611400381f2000c07940fd8f264372075c0170ede3db449b40df871208bc69240d990c62752042c68110a101fe00b824f04aa00b203ec25324d101ae18d888680bb2bd473991f88057005c55f92610f79009615390f721b5007e1ac8a60802f005c2df8ece802f005c00f806b094a009439a802b0e5a09ac4dc81df118a08a47b88ce880571cd400b84a30f0e1e243f288d7023638946e48b010d460392012c017003e01ac09b813d0e5a1e1c3c4826904620d4c08d82f50875005e00b8095004900a63678ff8804b007c02e8017089200a476482850e46021401287350aba13a4080825d0eee4472012cec9003e0a14012805d010a1c8c035807f027a1cb43c5802b0eee2bbc3bc851d1b4100ae02e806b003e04f43968087050a1c8c01580170052453c24680d906b601f4525823b043a363206cc7790eee036203fc08708920fac03f848d09d102261ad83670879009600f806b00ba111c248855d004a022406cc13d0e5902263c384392449009600f806b026d007e02e801f0112009205fc2471da2033475f40898e4a158c3f19116804b0174035801f004a00a44e380170112040c47880950e4a128c4c2872d017e0d1c1ad838904ba1da43bb81811332073c4c9891d12be090c4c7896b079220b205fc01f005201744e380170112040c478806b130a1cb404a8323089611243c58da50f09009600f802900ba271c00b8089020623c404a872500d6009439689850ac6445a012c029138e005c044810311e21c94191844b0892111c3f18a89004a29dc39d854b152a1e141ac83468113155c5354025926214a4088896f0f86129400b849b0052040c539870f01d2074c25e8b51027623dc0e5806721fa253c06480c109ee48141a88dc2803f00943b4801e804b009400fc01f02260fa4072407d8e42112c01580170c36187c3c490d4804b01f4252802b01121cb405f8025054e0c94252844b0892126c2028a9d0f121e1429f836b240a0bc2012c07d01121cb405f8325004a01ac252844b0056005c224849b088e02545438a03062e0b2472e8e1d1ab619043c4878501be344c6d540bf864a112c22483c307820d9c3c24089864a009400f806b130901f62518e25005206043b4802502fa07cc252844b0056005c2248447012a02fc04480d90ef21e1439187210f0647cc084823d054e2b4c17983171cba01f410d868f1fbd0366251802902fa07cc05f8017012a0604203836d01b2071c2ee8da481b302fc251802902fa07cc0448017012a017422380b3092217946d24089802e0254251802902fa129401580c501fa028c3c48088817f128c712802903021da4012801f00d626143964089854e47ca012c7350e321de200fc4a5094600ac01481fd0fce007c0c083bd07c60a9c18c8440803f005c0fe87e7012a))) (q (q (ReplayFast.packedGroup 6 0x433c435875b1e5a355c73782b71da600fc06940998f2605e2014c4570d2e025c0148eaf011a09548088183233e39040ef900d248602620efcddd1bb6065606385e724a6096a0c1c0290d2e3abc046825520223f3c02880971f0641a44088813106222ac0c18e4100661a0c806879301ca150c7f490ed073a3ea41ee8f48830702dc7d480e18eb602668d88f48805300a404c82dd01c2060c7278fdd20823b2c019825f08f63acc0c681948307060c04a8955005e316c0c690c9102622ac192868303be3f62192d1ef1c95077e12f84771d65060e74e8e191d8e00cc12f847b0d06229490140e185ba14f4070919f01d73b1c74884731639038605b8e9d1d8e038405b87871da601441c680e5056a03ac766847904c204f485c88a710cd03ae05b8d9f0afa1e1c5af809123de22c440c90c9213a0fc40c1818d056e03ac62d833301b618bc85d40998d2e00a41928341011a095404c8e4f1fba4104019825f08f6480c367880308623fe204cc029064a0db429c81df08b202620efc051076a41a440988ab08ea0abc0ef44759fea1a0c71f436d8d2e00a4192854306833a7470c8ec71d0211ec27d86cf1d96147475243258052467c74e8ec71d0211cc27d8ecb096a0a14070c3251d4900a604b845700520b740708341018e096e225828f0afa024434b85e706da164c3c984db04b63b8c07281db18ba2e0c1ec85248683467c8a880511d3a3b2c7668e6f08ea18241a08e9122aa204442389d70a731e4c07243418c1200ec2f390250f26132c0728455217e275a070c029012e038429c80c70afa1e4c19c85e70f2603943c38b5f226225548388c5b0e6a1cdc6e78e0d03e20ad41a0453981c21a5c6cf8e9d1c32366c29d90ad08ee3a44271880281c300a416e853d00524544028919f1b3e3a746cd8e6f0f0e3b4c29d8e91033245544088815108614e48a5818b01c203941f4838d1d4914ee2f392528a4b3b8c2498c4c8133153c7bc402980521e4c07282b508b2150c74e40298a4a026429d8e4f1fba3b2c23b8543005114ee3c9853b01ca150c02883b520d2204c40385470a9f077c7e64547a15a0c9471f43b580a238cc7bc83b51efd150e04a801507d514ee74e8e191d0200cc12f847724dd149634b8255011a1e1c0868ed28133149429d87870f26039415a8f9f1fba3de47f281870ba6026229dc53b0a7b467c765453b812e149429787930f0e070411e8441183d14e674885378f0e14c647e8ed28a5f06645634525816e0fe47658e811cde110e3c9819b019e110c072415b8afa084c46e8a3d02b61e4c3c6877b240247ca1f1c47909f50cee8af83e3067513ee02884fa8a472cdc552451d8126095228bc47b08fa410a1b6c4930643179c8ff814d09ba1e1c93641c78c2a071c0138f5082b71ce41b683670e6a373c0ad83208a1f035488044f9889a038a034c25f2252188c034881281c7038c8078f5b1d92009459c8fdb233e393401b80510d2e42b423b88051006188c3fe909b114e2c847fb86ab213a19fc8fa849d0c0a183430982b709de189422a907d14320ccc2658027099243ea034c06900d91176844907c81c7009434b900f1eb63b247868b3909723f6c01b80ab1c9a013423b90ad04be20144018847114e1aac302845d0c4a1b2c1718fe71fed0096012844d1eb5009627c8e4d0062413423e8025201e1a5c0718ec90a1e3f6c1328bd510062c8425a904b170202ec7dc450f9ef61c8404680311be61a5c05d86111f720c040959245209513ee8d7906889f3009480780b91d9113de8098bd51c8113b6740819b1d9513ae028915521963e3a271c05121362c848aa84b51d95129641a881521950096764904d143e038c34b8fdb0076182427180e5056a12947fb91310e42009415b909d236220447ad884713ad138e23a8fdb04c20bd422b878920a61b648cf8493051e31ea218d09b012a427400a86a681a7241425c808f0d9628ac05480d308610c461588310898f162430084c700590afe7d185890de2187a06bc0d701aa1622015c2bf005512f604880d5005912b630489d6894b0984028912905722044409884711563c0461d865f24650c46028912905722cfc40b881310de22ac188865523e9128e365892105d1038e0718f0c827b1b6409e44959c323b347528e9d04ca2f544028847122108f611e80e48897112c2518e50847b0c243748fa881c708f407184951d91128e2258e4104c238da24dcfdf202639447fd8f5f1f7a3e4412f8037009a080c09580cf1a02088224ac4570156124c7718a1f051e20dc626445985620ad47e6444da3623b22225d255202609947e743039fee0ac480740e381c608f61318f0c81c70c1c78684571d92403c11e80e324a108f67ed82af1fed038e16f869709720b8c07188391f560c0c11e8a39003a2efc37886ed0b1244f42db86d088930d8c5678920867f3c3472680ab1d91093e25d8246838f0cfc86b407f80fe191208bc697049e045a090c3491ee1045e02380910afa26f406a82df0e2e071c08b8121151e081c8f944478aee0b7c062444383123d1219dc5e723fe13743c3878d06761d5c2b7443b900e2a2a0f6c041012607b221cc01324310ece34d83b2886f1a64855443180fe248a217c697059e44c483e87870e422efc107841e885b137481283dc883f024c1678fc906023f4207bc0cf0312) (ReplayFast.packedGroup 6 0x4da08bc02901c6367c1a582f50236115c34b81831d8e11cc08b80251d9a123c3c987871ef63b4c30886190ef61cfc6be852304aa04f42888e80830700a40718d9f06960bd408d84570d2e045c0128ed90f261e1c7bd80e51da6184430c877b021a35f412a8ecb03063a4420c84e30332174c41e81e70a2214620c1cf7b05ea046c2f3906e822f2ce4071c0e301f31e4c76440eba19214bc2758fba81c73b24071809101ca00a417a811b08ae1a5c2be825505be3a747658e6100a203e42178ecd1d4a0acc08b8e9122aa20444098847100e2f5470c80eb22a239bc3048f04822f3b2c74e8ea504063b34028857d08ae00ec76c8609022e3b1c2f39025099647cc22a80cb0fe903e6071857d05be39840288697012209547658e9d01ca03e474891550332204c40a88ab10861e1c76985d3083205c40f4818b025239bc90f89bd11d247bc69291eb1d8d05c62e98e9e81f315f416f8e610d2e024412a8ecb1b3e00a417a811b08ae0fcc07c8ec71d4a080c08bc051007647bc45488b10fda206406590d3219103e62be8787034a1a5c167913120fa25f4309860d04160edc20f873901f20dbc219831c81c73a0476480e30d2e045c12a808f0aee12d4123802901ca3a94730839f02e229c474881910e86432a0b8c457017a475c0d9849115f2436452940e38d2e045c12a808f0aee12d412380e2822f039401482f50236115c08b8171085e3a747658ea51d2243b41598835092a205405990cb1cc105c6072811700520bd408d845702b606847658e611d4a3a4425290ec82b71a5c8988e3b02b5045e01482f508ae046c08b842f016a3a0407183dd1cc23b2c76683e31d8d045e01482f50236068408b83dd1cc204f4740415b8f0e184c3068100827b3b2c763847309f5045e740802905ea046c0d084570d2e3dec3c386130c1a0404071ce6101ca014407141019f92107c167927f01f20c72071ce9d1cde0d3c75240298052287c07182dd0201038e0718101088e13e2071c02902023a0407184f91d0212d46cd8d9f08ae1a5c8eb8255121a0a140d987931d8e138426c90d901ca11cc3bd813d14a61c2451e848e81c7040425a8eaf00521a5c0718255050a023c7528e611f420ae440888590a7204f4158829e820313e43c98ecb0306040401481171d023a440c98eaf01ca146409e815b02e1061e3c38ed2830704047488ecb1d5e038c73781831d0215f416f8e6100a245540cc881510861e1c3c98ed3070603920c1ce6f01c604047488ecb1d5e064c3ad818502b7425c41e85368203040427c413d87360e7c53c8ea48203040470c8035027a030a080cecb0202366c7578d9f005207b40a580b11d4a39847d082b9102622ac0ad8e81030600940e380e5056205d20c1c0b11cc2052c0238ecb08ae47bc7638b390675056e0148d9b1b3e02c47308eaf020207b47528fa1102622ac0a5804701aa250c0a7815b004a0a0c8f78ec7091a1bdc8fd85590351056e8a891ef1d8d04066cd8d9f0052038c737815b1c32490c0808ec6827b366c7578029042e41d43c38ecd1d4a3b4c1338a8b10161e4c43780e5056204f20adc0e31cde366c01480b11cc2110c740878702b63b4c29c8ecd005202c473080511d5e105c0c18ec708f20c4485c8ea5116243e440c9022830700a46cd8d9f0203179c8378f7a805300a427c4065829a0354287810106b20d5c3a9838900ca12f410892770d1d05e623988c880e70eb44008f7a8053115c01480730afa0b7416f8efd1b6a36cc77b8179032a0b8a0bcc57d05be03868cf8e6081331e340ed407380521a5c0398ddb1d5e3f3c77e8f8306fe0df405580ad09ee40447d4880510620382039c0290d2e02640bc808d04aa01cc71b8dcd1dee3f747bc837f1fbe02b401a8f9f15162014418875b23623ce2039c1830d2e00a404c8179011a095422b825b05c60b7c2bd879301ca0d041e0825f00e641046fc8f8f1ff211ec1bf839f051e125c631407388ae0264014817903061a5c046825504b60b8c05687930682097c16f857b078203942bc850b00e6010c1b6837f051e125c28b818718ea13c47c5436d86520c8c1b083531c790b8e7118f0f1e160134341847b1162203492b425b83061a5c014809902f2023412a845704b6031c16f857b0f2603941e0834105c6097c6fc8f8f1ff20dfc192c39f051e0c92171c029013205e40c1825b018e0b7c2bd845701ca0f0415a83410066097c03980431c5e0dfc14781871efe3e445458805108e0eaa0c3c37f08ae0db41cf8b7f030e3ef423e82e286db0dfc22b8fa51ff6061c23e8493170501ce22b8099005205e40c180c70682097c07282b500e6371c6e28139051e1492039c457013200a40bc8183018e03941a0804d04be01cc019839d1e5e36f46df90ed027220cc21d849a80e73dfc6ea8dd71e863e9409c80cf03120cbc0958ee300e50d0616f857b078203946c38d851c6638fc09c839f051e112c192cee305c7124c631425b830600a404c8179015a388c77c804d00661e4c77980e507ba0e7477641df8d2e0b8c8934183805202642a181799cc23a7470c8d9b0066085c766847d1516200c4538b1b0c4a034c75282af0929034e25c869705c61b2a04cc029233e115c34b8e611d3a366c740808f042e095476580991d4a0abc766826100a61a5c01d80b11d220eac4228849212e)) (q (ReplayFast.packedGroup 6 0x403c78686cf1fed054e02d80d30092309406ed1b1015a3fdc80782af02a5016e02d8fda81af0acc7f4405b81a6035c04691250d2e0a340e3804900b6039408b844b053d016e02f811701ba06cc02d8471037b236c88640dd81a602b406980491072096c072405b81a601246f981a7022e112c147808d224a12c405681b3075a06f406e857f038608f4220863b0c7231b4384805b093106ce0698df3107206ca06bcdf301ae034c0469125009203942c28587022e112c25881c7053e0254007801520fa0adc167847111da11ac31c87090e4244c2167c033057f3c34150c04b0f550a7e14f817b8066120c7888ffb202605ec7af429f80663c349018805108e41347fb83031221035e069808d224a039408b8049107202b412d80431e3a035a12dcff70566403c0a9c203209a42944268fb91eb6202c0958ade80933f6c06982f5023602bc7bd8721011a449425886970246054c12d83011e1a012431c86cb0d8e0adc2da846708e2413432d90c48247034c17a811b02450a3684481dc84ef0e7c6244217811a449425882ad0d2e48143c38ad70c723b0a09ec217027a083210bc08d224a017c10b81a88367017c069808d224a12c408b804301ae09740d9425b8d2e023425a82430f1e0c0431c927915d9094625886970c663b0a0a9c08d224a12c43c486971ef63b0c3c786330c72187a02dc4df00b60dbc19e815302090836046912509621a5c1068edc827b023489285850b0e12c434b8633240a3b0c40091310f0204f470f4217811a44942c28587034e2004814420d8c6606a4128801d039e128a0e3d1b101a506ce25881b28387017c83b9220835312c4319891708de1db41bd40dd81a6023425886970f5e245c31c87810601035e0d3805f0b0a160c25880d71c3e2dac57684991466151451740d78b0a161c2c180d7008636ec06e9277142d05ee0258068827b12c431c8603041a128a091c08d09621a5c902912504ba1aac3908799027a02bc05d809507ee255400781230b120afc261906c82471c8425892051c3e17dc576892111a61dc4091817a81a7034c74e416f881e46fa069c0251d7e045c34b84b101a618cc48b89211b3638640b78e611d92147c12d8e810126006401187b91d4a253423784710aa21b3c757879303860394765839f04ed05be0698ec90c6612c4047805f042e20a4156832c82a30bd408d816e81a7045c76484b11c323b3428f8e8103523abc0e384b11c32147c74081a9018612c470c851f1d02367c6cd8697011e0a34752815101a50a36132828d0a7106a6132879301ca06a475282b3051906a614281a8851b00ec10183ab073e0a8213bc19b1339096e3c3827683d31c242558505093238b20e1c4b10d2e481476e863305ae245c284846f0f6a09d4169850510021a3c187874a82df12c434b9205011e336c0a8c63915ad05268d580610b5a09d43a990a0822f045c0558ec90342045c04782ad01d6070c0e591cf01663a747578e81029239bc0a8816f0f2614620b7cecb1d8e3b340b781c7856a14e20a8d1cf0912242c0a883a9051a0e248f5416f8326182401d847f0ba207a40b7800b214a2114425884d0fe2210c45181c683d3174441990971062227c41e88c7038f071c22a414981d63a0404782ad1d96064c89280b31d5e366c2bc81cb034e014c25c8185185a20cc84b881f107a1b9c7638489121e38b41d482870a06052429841c39d2202c408b414989b61a5c48285e50386014c05989db05ce0b940a4874d0ae9045e8cf8116835f3b34763873f1da5045e0f481ed0a3e473c2588117050a3a741568ecd1d023a9430481af1a461e4c15680e507820e7c15989ea822f3a740f68793022e03140f481ed04b6147c25881a901ca3a047658ea5056617ea0d4c7870351096e8cf81171d2108468d88f5a83db467c76441e9a33e06820f3c8e919f901ce0468697096a4814121857f00e5071e8b985a0822f02dc08b41b3898e162426180a0822f06848e781b3234e3b2428f83f9017a1e4c07281171d5d06ce764879303423b248e780e5017a1e1c74e8ecd1d5e3b1c769803b0c1211fc15a82610e7e1b6433b88d9108e1ff44eb800508aa39bc19584cb029604120d4cfc9126e2a1a0d0c0251d7d060e2108028827b1a5c25a8d3d048504de3758d8e822f398474e8e811d9a3b2c73786090312033c4eb8d3b104d04063e48c0a81d715f416f40e38b0e47c2014c57d1e7d00960718a1f0052038c17a811b015e02e404684570d2e0404012842f01761e4c8d88255200a03940758ef71c463be477683d51de503ae22b805101d6045c40888131062201c73481371dc64072080c0e3005202bc0808ef7027a1e4c786413d8052038c0578f0d01ca00a407180b9015e388c026803b08ae46c48028eed02b63bcc1ce8ef88203038c01481010f2646c405d81828203040409e80e32362060e0718029011a3dec39082f502361a5c3068301030611dc01a8fb92096496c7ad41838052038c05c8e4c827b038c05d80288203039402880e3005202347bd872105ea046c34b860d060202e422b80bb23621e1c802810101d620444098831100e045c734813708ee407209bcf5d1e4643b47a141179ee638d47d28fbb1e5e0e7c067888281c700a417a811b08ae1a5c07181171cc2023c16c84b902d204dc012878704ee11247bd41378342) (q (ReplayFast.packedGroup 6 0x8da024c5e702ae25a42ba402b926e10141994025808229d488540118056287c00881a08033131400c4023829a471a00cc1250a2500460158b39004a004420e817b00320ab400891a700561e1c59b879309620a1428f90f10ef61e34010808f0aee016408b88f30e1214148bc859109b2170c011887712f6292c1d18b912055008e34b84b10032004402c811702f61dec3c6802b11e61c242828577055a00848bc859101a6170c26c80a1234e1e1c59b8793011a147c0aa81f101ca0e8c68780d71d1a062473c401980560044020817b0a3e0064011832906c20d741af8435053232a46fc8dc51b660c9c48481c905d2265a011c0190962004402c8117005605ec479869700921e343c3877b0f262b5c6be87090882008c02c804103ee07f42c9923b097e23c40b4846880b713b4730404980320124047808d018a12c40088059022e05ec3c6802b11e61dec384820d00921e1c00c80410d2e049c355817b0056004402080190f0e2cdc07280930a3e43c43c684a90042023c02c84b10d2e016c2c881f91722040c264822f074e022c23184a280b7023404983a32032048c02d41278bce44244b4922680b70234049808f1d5a399c7468ee502ea0234049808f1d5a0ae473340498962004402c8117005605ec479869715ad010e2e79010803312c40088059022e00ac020817b0a3e23cc34b80b90f2602cc13d8d99017a3dec021805b042e1e1c18e81c10c321dec56b91bf0bde406c384802100460cc400c82d321aa050409340198082008c11a838b03aa3a6a008c17b00220ab4047808d018612c40bd8011055a006408b8021005623cc17a8f7b023618643bd81e8808712c434b87931ef6481451187870c3210fc13c81528023010c008802b143e0322021c01102f601240a880c080233dec128817b0f0e0044106802b0c3223cc021887f02a610f4520835d08022ae46be90ff2249054e4798353070e35f4713912480870044015817b09621a5c17a84250866085c08d85ad0ef646fc24c8b97126638b4283836e80230834015861902f6147c47984b102a60d941b3835d1afa449412382df0032023400884991c5a143437f83c1018600ac021822f04d900460bd8367005623cc30c835d1afa4494011801106aa085c23286c521a9054e015861902f623cc1288153037a10a46be4153805605ec28f820d04a2091424c87871cf623cc258869705ea0d2c08d81530ef62b5c8df8b97003238b4283922f221a2a845298aa514da273c44e866b1f350946258869724090916015817b0852179c837802a842f00ac30c88f309621a5c17a811b0ef62b5c6be8b9712d2008484f420d8f2605ea0fac3a521ca08da0efc0b71d91076602c84891e6d071e297921d1de9034e06987b70b9506f634b84cd05be43fa0d9c3a510a208da0d4d05f0906395a0cac5ad236a0dba0bdc307005505a60438234824f141c0934163803e48f20adc11f0059054e8b68d2121b104f667b840d19dd048e80c8123205504e60db82e682470ac475641178e7639d2075c3cd19fd03761e983c919a5035e48d898d0a5225e2069c40f08161b32034c5570931019669490ef1ace1f24693405b8056010c13d80c080870b5c0b48403063900ae02d879300b600940158deb1bd23f5c08b8e4701a603940328139008644c48d886131eaa076c19780692016150c0ca82b515fa124464e4069a00a056a021c025005637ac6f480d300b6019409c8f0701ca023415690351fae3fcc034807320160ae402181751f0d019607280250056034c046805b055a40d408b8e471fae00cc81b826500ca3c1c2418b811f6602ec805828f056a1492034c0e5004a00ac7eb8ff305663c1c069808d00b60ab481a80bb200a14bc8788f8703823072032c02500563f5c08b8e47206e0994072805b01a603ac16f81df015e3e1c0ec83251fe5010e015802501a63fcc08b8e471e0e3f5c3678afd04be0394159804b00662cfc03484151eaa3ecc021806480b70094819802b81a60234892802b055a016c3c3825080b700ac3c9811701a600ac024844b051e1a5c50a808d055a4494072805b1c66393c72080d71c460a340cd8e3f03b20b3460982b918ae07d420583730141016e08b80d30056012434b8a15011a0ab489280d7051a076402d844b1fbe3f3c77b8fcd006a120c364405b81ca048c8d8805b01ba06242418f5e81bb120c7c8405b80b603740c48eed0d9e3d0a091c0e508960a3c8d88b7f02463e4424180dc82470e7c77c8f430f5a3fe206ecf831efe1b3c77940d781ca045c069802b0092112c1478697142a023489281df03b2035c7e78fcd1ef2116413b40d781a602348928697005628540ef81d901ca045c024844b051e01cc6248b7b07960f3c6258a7d188d01ce22c80d680b73d240c48f8280930bd408d82168057034c04691250962045c34b80490c66245c490805b23621e247bd8251048a00ac309887900e615fc5cc84e702c637bc34287a680b7034c0248123011a449402d81a900be083202dc4b10d2e18cc490808d224a160c2c2813d06c20d7c6ce8c988093045c7268fdb01a6045c024844b01ba025400a805b006606cc83e82b7057d016e0698117012a003c02d808d224a12c42388e2d098606f412e858881bb03740ef80d281bb034c02480dc80b7034c02d91b1009230940a9817b0367) (ReplayFast.packedGroup 6 0x3ffc34e91b1012a3d8c00a832f226e026462340dd8022414203dce6101a6037476480df0dae1e8c3e182bd0f26039420b82b5199e03941098011031a066c74089bd1de20264737876f00f501e603c8caa81bf1f0c74e8d9b004503760148eae81a70044768408984be317a042c1f318b500a605d80bd0051016e0728e9d1cde0cbc76580111da21e8c3e18ecd0c5a18243698d7321ce33e2014cecb00223b443d18d9f1cc21f0c17a811b00463a74764879301ca386402580890052021476385cf0902016c7529131071e1834309829509761dec38484d9210e117c3168be519660f5c1ec8d1914fa338a02dc20305820acc79e805b031a02864de8e8080531f0c17a811b00463b2400887930112398470c804b1d963b443d18d9f1d3a0394737832f014200a4898862d071e184c25d81db19c619cc2e784cf19e6164467540299cde00ec0088ed101ca3a9410182b3069e3c24740885b0052032c3f740a180221e4c0728e9d1cde0cbc7658ed10f461f0c238848108ee3b1c75f80d3014233e40ed8ce9176a184c34a40d3802218b2050c5e708e2039474e8e6f065e004476887a31b3e0bd408d809319e61f443eb8cfb19c21dec3a984250b5a02842278cf4814319e440084fd08d9024e1a18ce9070e34a2044ce191d96004476887a31d3a03943e18ecd0c5a18243698265090635cc64a8d4f01be342c8ff8cf9010f0cbc73740858bce10b2041c099177901ee1978cf880f3218435c405b83362f4c467809e80af0f6467c4049919e2f4a021cc7124c63252012c1bd0142404a011ca1f0022008c07d8041004a024c53c90f9080a396417889f913220d5c02b872907ca0a6c0a980d5068d009676980fb0082008c764877b0f261e34021814b2476016c764879301f6010c0a5804900f6092c8788283010e0c840088023021a09fc012804105da18b403280dd027a16440f9822f02063f4c2088f89127e422c233903080933b2402180fb0082052c91d878d0f261dec011804900b702245cb8fac80933b24021802501f601040a5923b0f1a1e4c3bd8023002218b403285910b1a07cc081810501a6008402486151a2622e4881831a80930044316810d020241cc5cb8d9502764742012c0fb0082052c91d878d0ef61cd48818b970e1242ac0428025074a225488e40439d921e343c9877b01f6008c008862d0396042c02d828304fe021c041807b1496043406e83bd03fa07c4044818f1de20fbc1b2810f00921aac0e68fad204212fc02140498082012403c914c821f004431683ef1de21e4c837822b039a047c02140dd802204343c982130396019409e85e70b2207cc0728b2501ba3ac420b8c2f19ba0cdc68f40dd8a662d5202dcec902161e343c980fb0022016c30a86f70d1e122c1d386ab0d32191202dcec902161e343c9877b01f6010401180110c5a072c02d83bd03fa07c40fb8863011223c422281511afa1c242c98969097e04340e6804381ba039402180f385623a92021c0431d6103766ac8c391ad22d745fb8d030b3a04443b083d112ad016e764810b002218b403281f9002218b4764810b00ca008c2c8810d020207cc3c982ed01f6019c02d80e501ba03cc20b8d3318e22d0c6968d1f0cca043c074816881bb008c75740659a52019406e87d50f9e35e206ec0651a5234d43e38d3280b73b240118011042e03740f98ef105da3abc02d80f282770f5c1e88cfe821b06f476640dd9d92085c08587930ef600443168d29039a039406e8a4b06b6060c48f81fe82171e4c07d85c9004a0a0c12b402581f6008c08586150049042e39a878d008200444d4875506ae04340ec8445097605446be82ff0365028636b905c804b0a0c050848d004903ee01180c281d7185409d405d890e045c0ca40238022008c30a827d22ce344c7648b5900ba23c402381f72475017630a91310f2609f430b902922ce0c74911810b1496005491d84d919c9008e7698ec90f26004407580930d3a43e48d09131048603ec25d81c906320f9c8d0869d0126090c89890f914f2004405e831713f2008c02e8ecc8047126423085e700460a6c0bb81fe8393095c1d289f881d73b243c9801101d610940e4818f045210cc1068ecc839303ac1148ec9002218b405e81c91d9a077424c85e71b3e41ba0eec01103ba1b4c76841c988e207f40fb81c9221907766a68d4f03fa1f1c69f41c9918241ba075cec90f1a1e4c3bd8011017a07a40758f890d561a640e4827104f2392476681ef0932124c0ee801b001e474c8af8a4a839307d476640eb817a1e4c07d8611042e0394075831d01be2e42075c01103d218b4911821d01d6072210ecd290bce072624c81c91d99085e3c9877b21e2234c2be83670a2104f668a8d4d0f92353a075c78d0f26004431685e7039a039406e80231496137443e846481bb04f406e80ea841b08dc6448725246d07d618e91e1191107a612b92291351077631f81d5822e37942374101981204045eb41c9862e01720dec6d30db2405a0d0c5e1212105ee0d3915280e7084c039405d8c8e01720bac299043905a629a8972824f1c1c0934125855e0492091c6ff02450066009801882af39ec0fa4155894e0772069c3e501a5054e3928ada82a3184421b41418d5a2382093c6f90955049636a86b082471bd493240d78dae2452069c72512c1028688e88b30502))))) (q (q (q (ReplayFast.packedGroup 6 0x2f640ad41439da604ec767413d895e0a1209dc7871d9104be0cd8e8082533bf40cd8f82823f03d480a4115806a1d72086c10d137903d607a822d0223467c76740f5a0ae14fc7899063209e3b3c05b8e5301ea3e4c0cd92131022204c4188807143e3e4c7898e5300963f8492b8a810f160f740728f411ec103d629f904f20ae3b3c78980f5021f287c7f040f5a0c61e2c07285e9204a132c05b8e53006a381412f83c301ea3b14759881108e23cec5408483108e13744ff905b1ec218c43a7832f0a5a1a3207ac25f0afa0694025803520c617a47018dff1c0a38040c6819f033a26f462d8ef11ec2032c1cd832f01ea04a409781ff082626241ed82411112223444788812136201c43688ef1e36495c18984830db503d6110881d01e904362be8091008e1c5c1fd410b896241b2082c04b04be0f0c1dd410380b2130425f879f005903ee0958a4e81cf3f6c1978f5a81bf1af423740dd901e3702052c18b047d0226096910f1c950066013801880b71ce439a868c80af1f0c008802900ae016c04190591f76404436b841b20961e4c220809301ca004482c808907ce32bc15a8fdc81133e3c0728ff905760e7c67f8cdf1991016e02b80290f86016c04191b11f763d743c980e50832062c044857d143e255462d80991fba02bc474832f02fe2eb2044cfbb01ca062c05c8e4f02563e3c05281e11f76064404440a5907a426c8c78089815e3c3a041c0571d9501ee2de913080b7412c02bc0290f86015c03d805b01061e4c2208089012715f48cf8955018e316c0db80a505c20852044c7c3061203942e987c3002218b48d880890f4634d436b8f8308a63d22044c5d3202e3e547b1882f0eb5020e014805700f6016c06987a30f860044316879308820c2469a86d71d5d016e03d805700521f0c008879301ca106402d80b901061e8c05780110c5a46c40728089143e255404c8c5b11d233f45ed8cb107b23382044c0e5002229a406f4083a36239547b1818b01ba02bc78a405b80f600a402b8083011215f4059808f00221e4c0728ed10f46106417a811b0ba61f0c3168d9f017e3864259824704860a4c34d8e6f0256024c2f7867516b22e5c152805a812734ac1c08b6081131e4c28c801101ca3b443d184190f8618b47408193012604545ed40838022015c03d80290f26039476887a308321f0c04486d3002218b404181991cc1022604480e70f8617bc008879301ca3b443d184191cc23b340cc80c1002218b4072855522a23a74737832f01f623a47508cfd19c103ee61983351851039e00887931da21e8c3e1851901bf071c0e080938c5a2de2044c0110f26039476887a30832174c3e1862d1a56037c730407b80ae174c01487c3002217b404480e700f6024c82840e780ae0224072841900521f0c2f685d300223b2431690510f4634ac0578f0d01bf06640f38c3c81bb06643ff916102e1022601487c30bda015c2e98011011203743d1862d1ad2024e36b900e811300a43e1805700223b2405c91b10c5a037405787a30f8617b42e98089012630f40e08c251fed024e0cc81c7184a3be2044c7c30bda174c3d18f0d1c9a3d6c0cc82c1025630f4665831f16c1015e01487c300223f043d18fb900ae3ea436b8793088208f43168d3480af00a47dc80111f821e8c3e180930f260394748862d011246c450f8c0b0132015a049cfb900223f043d187c30da63ef43c980e51d2246c43168f2f01be17342e787d70fa23edc0738f9f01260cbc6528ce119f60acc1c98fa5087e1a741ff83fd0551039e022827d22ce172407540df8f8600447e080af0c5a1b4c7de87a301ce1f0c2f780110c5a372c6e480fb1f4a44c406f860d0c2612ec3bd87090cea150a07dd1b11e5e03940088fc10f46287c7cf80990566455a073d1b100223f043698fbd01ce02bc30a923501f5039e79780e501ce3e7a07dcef5197603940088fc11f4a0b041598ccb1f3e488c13e91670c2e0d1a073c093248d037e046869d05ed03668cf80c6810731140f38d3480f711041848d26805300a403d80ad1d9501ee3e180110c5a01ec041879301bd020e03d808301b21b5c17a87a300521f0c00880ad1376050c3b78c0b0f26039420b8d3507c20ff421e8cf907222d8c0738e6e81bf01ec3e1802901061e8c06c86d701ca105c00880df01f60f9c69a854318163a040c48e6f03fa07c46b4912b0b9e3b1a07dc0ad1d49037e17a82bb01f634bc69a886305ea0a5c15d834d1999036601480b5015a3aba044c62d1985020e0088029015a3b4203dc02900e702b476440298f86004401480731bf24164787901100461b5c7ee807b01ca0ad476580b70112393a03dc0730f26412a039c0290f86004403d80df0f4601cc36b80830f26039420b810301b203ea081c2ed1a5e150c69a895503e2316a041c6d70f46020c080c2b701b3117429040838f86004404180e5082e03ec69780d91a6903ee66690df1991020e3e18011143e46c405b862d199a39347ed842304be396464a407381be1e8c03d80290f86004408d8efd00463f3c01d900f016e1e4c72080e5009601cc8d885430c5a25547a48c5b065e02640f88083194a0f5c67040739dfa14847f480730406086c79e885b031a066c3f784071f05037e03d80290f86004470390171e2a008c7f180dd016e1e4c72a80e50096097c20b82b5167e) (ReplayFast.packedGroup 6 0x10640cc87a30fb2266c48c40499d9a2f7c45787f30f0e3b4c0d786d30ce100a65ef84f32315007600e8029207e3c347dc80bb201e0164726821109020372014cec9003b01c400e8e910052036477a8fb7017238d424080b91c6a3edc0428fbb00f200d40988049125e12740c690930a5d0216257804900f346c479740498096372c17a811b1b82200c84d8fbf01360e3c1608fa480533a4477a8fb3005203640288fb7017238d423d91b11e5e057c0988b4d062a3702014c2c701b10076038802902ce02dc0e6816b016e11c47a98a1f0176007402482bd1e36205c43784811fb21e1c82486d702510126240900c803b287c05d80b70d5a392c6c28e411c6e1e1c0cf82bd1cae393c36b85cf0f4601e471f80950d3a00744aa801520fa0aac02484051c660bc466b857d034a02141d088b4839b02dc540416b9c461204785416780523b1c0ef84811c31055e0b58ea4821342c410d402983be00a48d881088287080c06b8e56821304247118f0b1dda04c405d8efd1e26287c3c38ef71e2e097c36b80750226202c77c886f012a005483e82b702531e4c45e80e48213042402581430176287c094900d1e923704401909b0202026a0a1c1090176405450f81298dca3ce406e8fd882131ab472581431c9e394c05d8a1f0f0e390471b8e57057a1b5c3d185cf00f238fc04a869d12aa005483e82ab025234bc2028e3305e21e4c62d886301ca07cc08441439b0a1ab472980bb033e287c3c987871c82391c71b80e51cae0af436b82b505f100c636b8e20805301c4018814300523b3a0a1c5df0aee366c6cf8ecf0b261e3426c877b10023eb2014c787005100c673081df1c32012c7638e6f026200c403788032136026c1608ea5026200c403788050ffa133c22a92151d9d00a60148ed2825f208c410885f1142086c22a92151d49037602580dd1e3504a62e7804880e301c481f8ec9209a3c347dc81291c9a121405d8143201d04a603881df1f7101c60948e9123623ef47db8ef51e5e01c47d4919f039a38d2038cf2f0172057c50f8fb71f7a02e471a8131090a012c7cf803704ca01c4401909b01360adc1608fa5012a005483e849902ce32345a54129825246c47308ec71d9a04bc75780591c3212140a1c267006a0c12097cecd1d8e04bc05e8e19090a126476787871da606bc0ab86d31a9904be7308ecd1d8e3a7405e8e1900961214019924b04ca431475f812f1d6504a60f880b7017604a48098f5f1e22410c7288f1b0096204c403910d1b8104a650f80bb016e112c0948e231e163bb477b84850062327c40287fd118504a605b910d016e02ec22581f703ea07e409483050dca00c479c41298d5a046c7a4900d033e04c40189011125e0a840c68129056e050c29041f9816e112c1478e410daa126463d41f5816e112c147849903e907de6aa8a1f03ee388c7838f1124963bda0fbc44b03ee404c72886e51fbd07de0fb8095005e2eec182900a83ef390466a8e4683eb31ec36a901483e339bc7308ec71d9a07c40fa80bd1c32012c242813100623704497812f9006426c04d82b705823a94767818d20fa04f40138ecb18b604ba0faceaf00b238640e6c267090a07320f8cecd1d8e39847378ebf24be014423c8eaf1dde22c44068dc1017a38620f7c4af0aee090a0f4d137188d043634e820707ea04f408681ce83cf109c165831c83bf02f402c41658c120592077c1e111f603ba0eec733107d076e2be8d6b049d059610d888502c907661308203055e279a0ebc1d7026a04c479a41d79ece04ac7e241cd80620c12085c01b127e38b4085849880c70b048a482031f5d007634e801d00c60aac899907c833f0234257857704861a641d985df0f0e2ba44d1819e839329e487c8247080a42020e3c57d067107063a788ca837f20444188859249205b2011c7870045051e0a983b71ad6036c01385df0356409c2bb81a5077e409483e8723059213a40a3836f086634320d0c77b08110216042902482d305a457087871411037e25b805f09fe1fdc06f8ab8828b243439185df0aee023425a825513460bf45238145034216ba0dec4af011a0ecc89881fb05c106ce27f85ca828b023412a869f096224342ef91ad05fa14140a2419f8a0a46b20c1c08d095e46220bfc18302fd06761598b9e832b023412a83ad0bb61a7c4b49024831f1fac7f68370830715f433a84af09fe176c44991e51346379c8d6417f811a12bc27f8577072e2b840b488bb048621dc2078959037e0da42fe4177865e2cba0b8c7a102d3176c269415b86d23f1a0a9c1ab1de105262be91f2828741f40138c5a823f075c42d402b90f212c4015848711d900ae31984b1235605243a8801b05ae00ac4908333094e146a075c74f01d5045e3e1811e802f081c53c80410772005c210827313210016228800480930124889405982d2056c02c89ad028600a42578117016200443e181530dae077c3c985df0aee0a14176852114420ecc121869915d214140b880411952094a0b8c0e508b2325a0a9c1531359056e0ad8169816e3aba0adc0b7016239840a189ad03be1e4c0728417016e056c06986d71d7e014485a8817102621bc455902d1d4a44c44fe823282b7050c4d681df0f26039405b81530dae0af40ad8867213642d475f415b917a3a720a9c0b701a5047608e903e828702dc0a1414b88d2)) (q (ReplayFast.packedGroup 6 0x392a0a2c1130dae1e1c82440a39d8e40fc7ec80ad1f6e4034055869d058a46c48208f5902be02240a282b501ca30948938f8b014606140c98b14828b3f648068e4b04be41048238b2924e21e1c3df859f209104c60af8089023a222a094c205035d045e71f918f1efd043e0858f5a821b00448224055a0963e344418e4c80570044086801100aa3d84015811720b63b3c2418017021e411208bcf611d9e005c822887900ce3cec087ce011c0a043c00b90451c0a456482781771f25043e7df8129209d00ae7b0805520ae00ac087905b1d9e120c01a80bb202a099c90182a11d66201415b82b90336211c7fe8f93184a272c07284ad1fc1043e7678017208a043c81c91e52355043e827805508ee3d8482b802b0176405401a81171f26066c759825f021d045e02a8f610056005c82285e708ee02ec08b90151c02381409881ab1006426c7628d93031a3ff46518144835701547b0802b017640540259257021d00ae82b8017208a380401a80671f7e1ffc92d88111e76120c418905b0eb63e4c0d5802b202906ae17a8374828b0fc491f413180f24094350869f12d104a62f1814507da06fa088c3ed00f1042e825875b1f1901560888e528077062c02a40178216005c01d8f6323623b4201dc0170216073472a8ed10a2a3c64098804b035600ec05d9017143e3f8c6e0812910063ffc84d869d012a026c00a8eea839b042c00b803b00b202e476841ab8356042e008904f1d9e00ec05b8e530a2a2a0405d9015021612d42bb8a1f04de0732085cecf02163c0a0e6c1cd1fc1042e82b8ecf007602dc72980350a2a2a040989243125e40e40c6819b0216316c7c941cd8d9e3ff20dfc08d04a9069602c8e408077005c01d8fc1007600447df4079812215f4121403b834a46c401d8079002e3d8c5a38f94822b1c8445b4079834a46c400b803b037e01e40d280170a2a395408a8f19006a0254497801324b106fe8cf81a5807606920d7c57d048e03f20d2c0171da100ee008801700764182094c04b04be188c110403b807604368d88ece8077044401d81a51ca60434135804b0252188c7fe403b807640520d5c01720c1045600b8e55022a416201dd04f1d9e46c401d408181021e5a01dc10d0a2a02e40448a1f1fc200ec7298a81012a004c869892e834b394c08a90568253012c55640798a2a075c0968e30802f04a403c8017033f467c7264017812e14540d5801682c30d540b0407980ce01e404b819f018d03762ea905280f304a450f81af025206940df813500ce067c04b851501ba3f6c0198481022a01e4497904b058206447fb8f8d0d3a46c4449815f09ca04742488b44837f025c28a801c835f04a404b8515209e06ae50f80dc834b04a450f812901720692094c0970251069604b851501ba39320cfc0970a2a072c00e40f5936a03d20cac1ab0b06424a08bc011022d05de5af819481eb0bd407a416b8b2a015a093c6ff024d048e380812282cf082c88a41658c1a49aa010c5851505006601080188253145400b411f9f9e3c6c71b4063803a005c06e919f023e3e2c8d88fd90396057c0448f59014a025461280131fea018c62d40a581ca3fac052411f9c9606448c78811236220c46168f5880c7063403140dd803a005c8cf80dc80c7018c1cd809500260562077c0330096097c84740dd81ba46c404480ef012a3094009802f18b605640c6839b0252018c08f8e3e8253047c71b40ef8112072c0af80ef01ca0254009802f18b60634094816503162ed48738b19162e086459141299c52047e240892e81df039404481cb02be38dc7f08f39022a12040e3818b1fba2c7c09e849081bb46c408f816701ca04a407782b31c7e120406e41678f260432094c543021903be072811f1fd603ba044d10f011238a2077ca690396057c04280ef090204a208fce371ef2047c79c4165825a0292097c0350906163a094ce291e46443c01a925c81df38cc7148191025a00dc19780cf010a03bc91583c903a5047e2409158821b3d845a38f9281bb38fc7bf813500664972042c12d02ed01e6025865b1559005e00b8ec880e30acc2954017803a005c1a240498996115200bc01d0396030400e8049002e15547674049803a005c7638e611d3a0124767807900e203747528085173d03763c3813d0143015c76940719cc201e475f805108e601c47528203232e0216159853880f306340c880a080e33afc6cd8e611b3e1ab41c787872262127425d8ed30ef6175440084d9210e13bc2dc85a90b7647b481288b11d0220640c89067187a1acc61c40499d3a3b1c737812d1d9e133c0248ea50a72062c197811f043501262678037025a1e1c3c98ed301ca020c0c5832f027a000c75f8473025d005e0e59123018a012473081cb00e23b3c00b8e6f021a3a9416087931d4a437407281cb1d0214640c8839f037e027200bc27b1d8e366c6cf8b471d02005c75282c10a7200e476384cf025a3b3423f818b001611543028787046e3b4c0d7832b0baa000c4128540802f24241038bff002d002e0c584cf1146228442f88211692000c005829d079a0a8a038cecd1d8e11fc7308ebf17be014445888191d9e00a404d89b11d4901267678e9d1cc214e476681cb00923a940b2821b1cde217441a80fd1d0229c484a40499d9a3b1c23f860900923afc3c3813d1da606bc76586d30baa) (ReplayFast.packedGroup 6 0x3e0158023001e00a48288df31bee00547dc80550172393402580331022204c4188859100e00bc819804923623d6c095822104ca41340278ff704060b041f482a30196033c1cd8f8d01c60602027d1b11bee37cc61281bd021d0126014802f206600cc40a88431026201c408885900ee00547dc805501723934025802b20a2005c81f80e504363fdc34e91b11eb604ac3f5818b04423e3412c82651126413482580570332149c82981e10b9a079c0e0402f8066204c4038029002a3ee402a80b91c9a00bc1ef4033805200547dc805501723934019804b005641446fb8df11bea37cc00b903f231e3b1485b87ff1f1a063415b82c1209646c42c18ff71eb60b84612812320fa04ac25780e5040240cc8ca800d209a03447c486051002013c23b84d10ffa012202ac029201e067c015802920a200547dc80ef005f04ac1084015805600a482880151fee02ec8078059195607e4726401581761a74014805923623d6c0178f8d019e00ac828900f1c9a1b942388017207e025c04a8015054e0aac0978477249e0e6c826903305e2015427f88b4805f00a480780591c9a097c04b91b10d3a00ac1098c25012a03947f5801501ce0ad40f440298056084c00b8097005201bc34e8d9d012a25548cf8015018e0a9c15b924f05e20dac0179047202e06fc2f385430096097c1c69099204a076c3c380e512d2419415a8165004a30ea017c69d012a005415380970056493c178836b056e467c063802f12aa367403185e70a8642648128c5b032a076c3c38969031a059404e844b1026015c4038e570352480a037c53900de00a4015807d202e06fc7ff91b1056a012c019825f04063d8c197821f0bb2211203ec06f0052025c080807d034a3fa4025810880fb01bc05b82b50f0e01f412f8f1b18be204436b88591956400203ec1431c7d01be01480d8807b11045d64029805202ec17a811b002e3edc3c38fc31b9602e471a802b1f82023410980570bb6060c8c481cd20e23e22014d1b1017602e401487870f2600ac7b18e550256419410980e5065e062c20c8feb014a0e045d64029805200f440888590f26025400a91b105ea046c04b821300c61e1c7b28dbf017238a4072821b1e861a740cb82ab17fe485c02b85db030641c47aa924b1ebd00a6014803d812a255400a803d20fa0adc04e90d307d500f604b821300c602e43c980e5038e045c160819d231642dc59e8191026500a6408885900ee025c109806300561e4c072821b01ca062c19782f502361e1c8d880b9042602544aa80150052071c7f58bff21321a7483e816722621eec18b831917721c845de8bad0d5e10645db8e0d022a01f433d85f70e1219d4565402981ca065c71f87eb1efd003e0158023209e418401e8ffd04060b048cf806f1022216465582a3202a0e6c05d91b1012a3efc7b08013001e05640148f9280df467c729802b20c200f47ce8ffc807b413c8d88f610056005c8228e010046084c04b806f1f2602546128013007a056462d8e53076e06340258ec51026201c04d8fbf0256029480e89e302fe3cea04dc02b20c2008c05d8f85202a03d4082406fa09e46c47b08017208a380401590611c0a008c0678095001e005401e8e5300523efc2f380bb202a1b942388f3b11b6415c07a8883020a0e6c47f86a5055500a672980cf002e41140c29159107611c479d88db20ad008e08f82fb143e3b246cf8d9b00461c0c3088b588047287c764802b002e3b1c01187931b3e366c04b81c90d3a1e343bd8d390e1225a433a84d10975008e50f8ea50056287c76882c1002e3b1c764809701861e1c76980231d2203042aa8ecd0da601bc75f91a703e63b2a011ca1f1b363b2404b80171d8e030c3c38ed300563b441608d9f017a3864025809b102e23340118ecd090600a43698ebf1c421ae40b88eca8047048401140c3818a016406141f3a3222cf208fc1ff002e00ac74e8fe31b9a3f847ec8dcf1fb60bbc2ed81831fae047c7cf8205017238dc0f98fdf069225c2102c11f1d3a036604b80d8823f37346e7802b1d3a005c7ec80971fb6060c7eb85db0f2603943c68fe3017602dc4868fcf02021e1c71b811f09aa04bc3bd8fe5102611dc7ef87090dae105c4558b1b20e2354c3128a5d08b107fe7f08fdb0f0e015c7f241fd95d21704030c5810ed6090a02ec35906ca018402e406f8c4e01ba0fdc2b70582089c75241f990be205c78d41f7943e3fac38541f594b22d3c38441f3a32a492c79c41cd9f3e3ecc9258fbc832f025400a81ce826707347c3406f8582464c8c5404f88ee00d40258017100a2044454806f009e42740cb867f02660b0c27a41f19c32469c75f41b3895e06ca0d1cd1d0ea6068a0ebc6990bfa3924916808a83a7135426841cd9c66469c7c741238dda1bf41dc927b0dda048a0dfc0591ca906be78680dd84c603720d5d06106a240e2098cfbb20b2033481a411d85663a7206ec19b00e63b24055853f089a3b240af8fb91c9a04d4272811d090204c43c480dd0be22d4a098d00f1f723934072841500ea0c0c09840758d3a287c7ed82b504be01d4402880b108e21bc0d5830b04021a9a092cf631e723d547af81251e8505568448154835700cc12f8f7d044503c603b885901e1066e7858177828a02bc76341458a7e028e7638a1f207e3b1c80690471fb2028c7fa81450156))) (q (q (ReplayFast.packedGroup 6 0x2ec8d88008802f026c041804b0122026406586ad00f6287c04f825f006e072c00e85e72362030401e8793204a03943c384d509b61dec15a832f00fa1b5c08980c303ea092400b403d810646c40628793018201ec50f809f01ca062403740378096031a004c009017100c61598ce6805f00440068371031e21746de8835070a43b47ae402d81ca00347ad8f8d1fee287c0c78fda801b003400580e5009e00ba006c06d012214fc7268539001700340058e37143e3862005c00d009600bc77f803d233e0104025829900ee023c02983c503960044038800b08e200b430a8283011603fc11d843904121bdc34884a118de01fa016cd9f08e20044025808f00a601dc76c84b30206052c9108079200e075a005c00b233e012c05983c500c600da005c04b078a018c038919f00ee132c7378039031600447688d9f00c21054025829900a602cc1e28ea5057600b424f84a70d321a6c4b480a3025a03c4005883f10d2237c22a80311d9a07ac57281e10b9a1744769818d1d9634dc4a48e3905d612fc126808480631b5435b864f061900b6038919f00ee004476880610082012c0478053078a025c7658b0d1d0201e42598ebf006242a4100802d0982021476686d5046102160208615050608ec07f872b201213a2018c0111da20aec42c88df0f0e00c47694071a33e367c03b801100c2467c020804b0532014c3828175012e3a947688ecb161a3a0425e80d5137a053c7934055834e37aa01ed19f1d3900de0798eae801b003401b8e4d01a201c40254037801a00f402580ab0096023c02980b300ee072c01b8085007e138426c82691dfe00440518055082a367c88180971d96174404e8a7100f226f425982891d7e13c465a87870bdd027602581cb00ee3bfc00880b3014613642708053011e00fc1348d9f2206025c76585d1078a0274259824300f2162c7408bd10326007c08c8b70813b012c03b8eff09b21384029808f007e09a46cf9103012e3b2c00880b301463afc0bc81291d01025e0478378810f014c04782690966069c5e781ef050e18c45954085878a084c03b8713009602cc01b83c5039639bc7578ec7065e021420a8163193501b604880af1c310036017800d09ba01dc01ece192362003610983c51fd600f40368e29065e062c048802f078a072c006853e80db01b401e80af012101b670c803d809602ac01e818b1cdd00f602580b3006e0f1410980770e26021c5c74037856a3aba006c787047a00f2004c09b018200240c5806c8013026c004821300960244060812b001a00dc07280a51fd60cbc0af8f1f02ba0e441cc8395175a2df420c826500fa029c2f287870f0640942af9174801b026c004804b012203040958039018a00344199097103e20f438686e70fd6132c04e80e522fe02dc0c981e30f16174c03e400d81820024006806d81ca00de3c98082801b1d6c05b817301060e7c061839b019e012c048812b0d3a04f404b82ab009a08040064009813e287c0244003865e062c01b82b504be04ac0038003043e2084004880900d9001e095884b109a2084405922b000e0882007c00f0335036600780dc81a3003c0d740cb801e36d2062c00f1de5030e0078ef88183003c77640bd801e3c5205cc00f1de902de0078f0e814f003c788409f801e3bda04ec00f1e15026e0078f0c8133003c6d94097801e3c1a048c00f1c45020e0078f1280fb003c78b407b801e3bf203bc04b002a01c60088efe80b3012c05980591d21013e02587931dfd0056033802f0096467c77f804f1d4a0b1400a406f842602643854063a1f2029c0e44061a33e015602580b31d5d013e8cf804b01663abc0f6804b1dfe1e1c027919f03da012c77f8ed322fe015a027c04b1dfe07b43c3804b016605148cf8ed105763bfc02c8e9103da0a5c027805501fa1e4c7378441025a133c5a08cc7245a3fbc0b082ea80ab467c7408ed30dae012c05980591d223bfc3c98d1701c90096012801120b61b6480a4051896e023c2bb82431c8a172c2ee86bf00c21eea027ceaf08363b4a019c00f0065012e00780e08093003c730403380223c4a017c00f067d00ae0fe8242804f0e2c89d4023865e326a00bcfeb188d003e011800f1d9e005c04b80c2802f04ec76980830092063409d8ec9002e3b1c0178e910bce366c0158027204a054c0a3876f077a17142a48d0c804f005c7638049031a3b240178e91042644ac737879301ca00cc3c68d9f1b363a041a78ea5039e009c107812720f5012609d8ec9002e3b1c0178e9100563b446cd80a10f26475c0728e6f006e00cc0388ea5028e3a04024820107d501260158ed1019e06243f788131066027c0b6839b03f500ce00b8ec7009601440f8402f82763b4c02b802f1d4a1a7409d8ed300663a040c881cb1d92005c7638d9f1b361e3407c80e50832012426b81a0809314640728ec90426025c7378099065e2eb44bd8b68805f00cc7408191005e3afc028802b1da23b24109820305823cf408e853880673b243c9802f1d7e01440158ed101ca055c0728ec90afa00bc75f80171d8e367c0158ed11b36025c34e8787048e059c76984bb08321e340e9807b0c8600cc52e907a8067366c6cf81d300f63b342ed878d0f0e3b4c04886270da61dec0fa8d311ac60bcc3078d770f8e0502017c0171d8e00ac764802982d23b2400ac057030d) (ReplayFast.packedGroup 6 0x3b3a00ac0570012005c01b80b3002a160c00d401f817e002200dc009096e070c0d981071571005e00480b50012005c00d801f00420054098802502d63b3a010c0170036007c01682f50236008c0098009070a015a00fc009006e00ec832401b80260024057801b05ea046c7cb8637096600e400b805d090e00b433a8027003e0a94767400b8026002a00dc037002a00940508ece802f002401682d9038a00dc2be801700860ccc25c86cd0d420bd408d801b007a18d46cb8011004210ac040402180120b640e282f5023612e4017802d0afa006c01e81b704ea0c7200dc00900620b6425c8037005a15f400b80430d9a1a84199862f0c6a226c0e280af05ea046c1de804512d2010402480210f22234c0a4801b0271008600486a105ea046c16c81c5097200bc0088037148e1e5c06d8021075e316c2a581a2809319f418e4041801200dc01680af002e15f416c80430062019402040458bde0194769403180120b6425c8037005a15f400b80430d9a1a8419981c500220bd408d87190d0200c43cb81111cee0c72021c93702de00f2018c00905b20714016803705ea046c2f7854d0e9218a4018403d8376002200bc017001100b6004803d0372160c01682d91cd6006c0be4041806e3b4a016c009007a00543fb802c807b00dc01280a1209d009e013800880770d4481d403980120bd408d835505aa05ea01bc037004a3b2201bc0090f0e02bc7674033816a0022018c0090e12291c3178e1a805f00241ac8365036a251a016c1d10011009e02a83511c1100960578008804706ac004401f80b645da007c10d001d0056004801501b2005e05782dd1d9d005600480af0372005c55c8014802f0024168801705b202cc04b85fd015e12dc0e18014802f00242c181b9002e0ec416a80af02fa476c06d8ecf0012004c25b85830372269c22d83b31002485a00bcf33001100560048ebf236e034c7674013811e002601980bd00120122003c0071c31002e12e90c6800f000c7294005800a0124002803101050016039800b0f42001c00280b1015a25947688e191da613bc0098ebf016a11dc757853f23ce1b5c16288af1d4a23347a540138016001c002808f00be02d454c853f004a1eea005c1b100e5001e05680b5027614fa002c073016a023c156853e800746c4000ca1f000a000c0088013000e005c0058f731f3e3e9401d803906e20cbc159834f10b6207c42480f70002132c00a8e34802f001c797800b815a00c2003c01300060014003803d00163f3c7f48f83031e3d22003c013000600140e583c5005a0bd400387870881001e009800508b2002c20a808d0062000c0e583c5005a001c033802705ea019c0e580111662057c4ca8c4b04be0e1401140078016019c044812b1e863c8c0178f38800b000c00983c5006202ac05782db000e3fac0028017003e1a7400983c50062023425b81550485007e20a800b003e008e79c8f7901f63f7200fc4150016072c1e2825f056a008c7918f5d0326007c6258c1f24e22ac4145401f80d6007c08c8c0e8047072c1e2832f004601ac623401780163f3c7c1900f1e920b143f590111d7a206a003c69d00260f141e38030800b00c40568013078a00c405780031f523dcc7978f9f031207da001c031015a00dc7dc91b10026002c01e8037201e10547ad812b002e00dc7ad8013001600f48078415143e01340208fdb01ce001c00182b50009005e01e8037201e00448288031015a00d40098ff70606005c15d80450086012a026c03d006e00c405680131f723d6c807812b00e9012e185886910d621644038b110539010e12c801120a203448078ff704ce413430a80eb0472414c10080d6802f005c020cfdb04be403a00bc0351f723d6c7ed8ff701ce005a01ec0af006100de01880af00260f1401880ad0125009e6e28dcd1b7a36146e4818f1ba9004e009877d01c9009625b83b2802714e400980e5004a1a5c34e80310156393405691b120a2287c7dc8f5b20663fdc7ed80cd009a11dc807901d10ae32aa012c69700624144068869d004a02bc0188df3034e00dc63784fd1002009a01bc487004d009601881a700be02ac34b80d10d32129c24f808d008246940e184ff186a2c9c06f86fb1c920d5c1b180af0f12414c015920f13e20094034856300861e3c8bd85010895009e7fb900f209a076450f8fda802700c400880d101ca009c00981a70fee121c63784fd0d56200402b87891c15004e0138031015639348d880ad011a004c35580371f723d6c819810b025620cc40383de806f0ddc2bf8df31bee2002009c031012a004c1128040804f00c40558e4d015a46c4008808d006e012c50f80af0d5604dc01e8ee3179a009a01ec4b3244200f4121404b80220344018808d009612cc6378c352462090a025c01120a200d401880af00963d6c82691952065012e7de8fa922b63eca013cc25143e112c1478b8318f21cc4092802718e61bbc393402781da03a462e8027165900de01880ab011a04fc12180370b0601063c4805720a500f62fb86fb0f1e387a01bc0310156124c0d3805f011a04fc12191b1015a004406880370afe070c27f86fb0d563cc47398fb50bee02a41ab87090b4e478c38d856e806f017c2c48fa30de21c1c0ea91e10c7e056c05440318012004405e401d97b211ac3978c76802f001c0184009802e)) (q (ReplayFast.packedGroup 4 0x4401380050062011c74e40239f7a3f7c002802d008e0044018401984260064012910d0932313200cd1b100b1000e0018ec88017002c01b800d00ce003e8d88026801700e401687870076008c02381df000e001422b802d006a002c00784dd0bce05348af8e2f204238ac43e8013003215b40a8400b8022077c003800500ae002c832915b20bd00ee01687870075008e22b8039005a008c3c3800f0077005c016801103be001c0028ecb1da20a447694023800a13742f3814d23fe44ac3c98593004633a49204039802e3b2201bd1b11d21002602a80088067021c004403196560022009c01315ad002e0059018805f004c650402d8012002c29f402b9f2e0022013c00b01910096005828e804706b4004402180163aba00fc4b30011006e02f800880170024057800a802f02b4004400b9d9e002405a80031d92000c0058186802b3b4c008878701a1002e02b800900261f0c0088003003e12cc00584ff1d9215dc2ed802a80170024005818d0022000c74880151d0202cc00380d102ee0b1409a85d51d4a1e4c28c80e5073e10640ee81e48017002400882f50006007c2598d9f02362ae416a8057002e034404b80510d3214140058b58802f2b847644015806e00947698033002e004400f80150012009400b80371da606e402b4017804a) (q (ReplayFast.packedGroup 3 0x1400c4009801a3a42003c00b000e46c475f4007a362001c0138009005a00bc0084009800e000c26e8077001d000e001802c800f00e400b8ecf003e001c0058009002a00ac2f391ff09ba18c481083230025005600280570029004600880d1000e002c0048077007e122c27084d90e0a00ca00ac0170029001e226800723620082003d1b1000e072c006801980ce009a003c01d003646c402c801d0032001c133825f0932008a00ed1b100163afa00cc019003746c40168011005100668d880191d22077c00d801f221a1264766802d002200c410982af0c12009400e8ea4803300648d88059236212647678031a362) (ReplayFast.packedGroup 0 0x600b43c38005000e0004769400580ae001c00080050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33066 : (runProg 6 (evenMask 217) (s33066,get4 s33066 0) p33066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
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
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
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
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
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
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h78 h86 h98 h104 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u40 := (R u38 (R u37 (R u34 Z1906 34) 37) 38)
  have u46 := (R u38 (R u37 (R u34 Z1910 34) 37) 38)
  have u54 := (R u38 (R u37 (R u34 Z1911 34) 37) 38)
  have u6 := (R u38 (R u37 (R u34 Z1912 34) 37) 38)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s33066 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3341,(R (R Z7611 u40 40) u104 104),(R u1 Z3 1)⟩,⟨Z830,(R (R Z4354 u86 86) u120 120),Z830,Z830⟩,⟨(R u91 Z1585 91),(R Z5180 u78 78),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2532 121),(R (R (R Z6618 u40 40) u54 54) u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u72 Z178 72),Z3579,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1030,Z4534,Z1030,Z1030⟩,⟨(R u34 Z1833 34),(R Z5393 u120 120),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2682,(R (R (R Z6924 u6 6) u40 40) u104 104),Z2682,Z2682⟩⟩,⟨⟨(R Z506 u78 78),Z3863,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1210,Z4698,Z1210,Z1210⟩,⟨Z2203,Z5660,Z2203,Z2203⟩,⟨(R u121 Z2941 121),(R (R Z7120 u40 40) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4166 u78 78),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u27 Z1402 27),(R Z5077 u78 78),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2316 101),Z5978,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u126 Z3195 126),Z7325,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3417,(R (R (R Z7706 u40 40) u46 46) u104 104),(R u65 Z28 65)⟩,⟨Z905,(R Z4406 u120 120),Z905,Z905⟩,⟨Z1630,Z5224,Z1630,Z1630⟩,⟨(R Z2592 u98 98),Z6731,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u72 Z331 72),Z3637,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R Z1067 u5 5) u53 53),(R Z4574 u120 120),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u101 Z1897 101),(R Z5436 u86 86),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2740 101),(R (R Z6956 u6 6) u54 54),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z555 91),Z4058,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4912 u78 78),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2229,Z5722,Z2229,Z2229⟩,⟨(R u126 (R u121 Z2977 121) 126),Z7177,(R u126 (R u121 Z2977 121) 126),(R u126 (R u121 Z2977 121) 126)⟩⟩,⟨⟨Z747,Z4212,Z747,Z747⟩,⟨Z1456,(R Z5105 u78 78),Z1456,Z1456⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z6076 u6 6),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3211,Z7406,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3471,(R (R Z7798 u40 40) u104 104),(R u65 Z64 65)⟩,⟨Z936,Z4450,Z936,Z936⟩,⟨Z1656,Z5304,Z1656,Z1656⟩,⟨Z2644,(R (R Z6821 u40 40) u104 104),Z2644,Z2644⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3729,(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨Z1164,Z4612,Z1164,Z1164⟩,⟨(R u121 Z2100 121),(R (R Z5503 u86 86) u120 120),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2849,(R (R Z7003 u6 6) u46 46),Z2849,Z2849⟩⟩,⟨⟨Z593,Z4096,Z593,Z593⟩,⟨Z1353,Z5003,Z1353,Z1353⟩,⟨Z2249,Z5771,Z2249,Z2249⟩,⟨Z3074,Z7216,Z3074,Z3074⟩⟩,⟨⟨Z772,(R Z4256 u86 86),Z772,Z772⟩,⟨Z1498,(R Z5128 u78 78),Z1498,Z1498⟩,⟨Z2429,Z6219,Z2429,Z2429⟩,⟨Z3263,(R (R Z7466 u40 40) u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3525,(R (R (R Z7815 u40 40) u54 54) u104 104),(R u65 Z129 65)⟩,⟨Z1002,(R Z4498 u120 120),Z1002,Z1002⟩,⟨Z1798,Z5352,Z1798,Z1798⟩,⟨Z2660,(R (R (R Z6893 u6 6) u40 40) u104 104),Z2660,Z2660⟩⟩,⟨⟨Z460,Z3821,Z460,Z460⟩,⟨Z1189,(R Z4658 u120 120),Z1189,Z1189⟩,⟨Z2162,Z5607,Z2162,Z2162⟩,⟨(R u57 Z2916 57),(R Z7027 u6 6),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z614,(R Z4134 u78 78),Z614,Z614⟩,⟨(R u91 Z1385 91),Z5041,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2265,(R Z5832 u120 120),Z2265,Z2265⟩,⟨(R u57 Z3118 57),(R (R (R Z7269 u40 40) u54 54) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4304,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1527,(R (R Z5153 u78 78) u120 120),Z1527,Z1527⟩,⟨Z2467,Z6488,Z2467,Z2467⟩,⟨Z3300,(R (R (R Z7543 u40 40) u54 54) u104 104),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3355,(R Z7640 u54 54),(R u1 Z10 1)⟩,⟨(R u65 Z866 65),(R Z4366 u86 86),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1592 91),(R (R Z5187 u78 78) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u34 Z2557 34),(R (R Z6624 u40 40) u104 104),(R u34 Z2557 34),(R u34 Z2557 34)⟩⟩,⟨⟨Z187,Z3598,Z187,Z187⟩,⟨Z1035,Z4544,Z1035,Z1035⟩,⟨Z1853,Z5403,Z1853,Z1853⟩,⟨Z2689,(R Z6928 u6 6),Z2689,Z2689⟩⟩,⟨⟨(R Z510 u78 78),Z3875,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1219,(R Z4710 u120 120),Z1219,Z1219⟩,⟨Z2214,(R Z5702 u120 120),Z2214,Z2214⟩,⟨(R u121 Z2945 121),Z7141,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z677,(R (R Z4174 u78 78) u120 120),Z677,Z677⟩,⟨(R u91 Z1422 91),(R Z5083 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2325,Z6016,Z2325,Z2325⟩,⟨(R u126 Z3199 126),Z7366,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3433,(R (R Z7710 u40 40) u104 104),(R u65 Z32 65)⟩,⟨Z911,Z4424,Z911,Z911⟩,⟨Z1642,Z5246,Z1642,Z1642⟩,⟨Z2606,(R (R Z6756 u40 40) u104 104),Z2606,Z2606⟩⟩,⟨⟨Z352,Z3644,Z352,Z352⟩,⟨(R Z1092 u86 86),Z4586,(R Z1092 u86 86),(R Z1092 u86 86)⟩,⟨(R u101 Z1902 101),(R Z5444 u86 86),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u126 Z2784 126),(R Z6966 u6 6),(R u126 Z2784 126),(R u126 Z2784 126)⟩⟩,⟨⟨Z565,Z4070,Z565,Z565⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4937 u86 86),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2233,Z5735,Z2233,Z2233⟩,⟨(R u121 Z2981 121),Z7186,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z753,Z4222,Z753,Z753⟩,⟨Z1469,(R Z5114 u78 78),Z1469,Z1469⟩,⟨Z2413,(R Z6086 u6 6),Z2413,Z2413⟩,⟨Z3236,(R (R Z7426 u40 40) u104 104),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z88,Z3491,(R (R Z7802 u40 40) u104 104),Z88⟩,⟨(R u91 Z967 91),Z4460,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5315 u86 86),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2648,Z6852,Z2648,Z2648⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),Z3753,(R (R u72 Z405 72) u104 104),(R (R u72 Z405 72) u104 104)⟩,⟨Z1175,Z4624,Z1175,Z1175⟩,⟨Z2112,(R Z5538 u120 120),Z2112,Z2112⟩,⟨(R Z2854 u120 120),(R (R (R (R Z7010 u6 6) u40 40) u46 46) u104 104),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z600,(R Z4106 u120 120),Z600,Z600⟩,⟨Z1357,Z5014,Z1357,Z1357⟩,⟨Z2253,(R Z5779 u120 120),Z2253,Z2253⟩,⟨Z3092,(R (R Z7230 u40 40) u104 104),Z3092,Z3092⟩⟩,⟨⟨Z776,Z4268,Z776,Z776⟩,⟨Z1502,(R Z5137 u78 78),Z1502,Z1502⟩,⟨Z2433,(R (R Z6318 u40 40) u104 104),Z2433,Z2433⟩,⟨Z3271,(R Z7483 u54 54),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z149,Z3546,(R Z7835 u46 46),Z149⟩,⟨Z1011,Z4510,Z1011,Z1011⟩,⟨Z1813,(R Z5359 u120 120),Z1813,Z1813⟩,⟨Z2664,(R Z6901 u6 6),Z2664,Z2664⟩⟩,⟨⟨Z472,Z3828,Z472,Z472⟩,⟨Z1195,Z4670,Z1195,Z1195⟩,⟨(R Z2167 u98 98),Z5622,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u57 Z2929 57),Z7037,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z618,(R Z4142 u78 78),Z618,Z618⟩,⟨(R u91 Z1390 91),(R Z5060 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2269,(R Z5849 u120 120),Z2269,Z2269⟩,⟨(R u126 (R u121 Z3138 121) 126),Z7283,(R u126 (R u121 Z3138 121) 126),(R u126 (R u121 Z3138 121) 126)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4320 u86 86),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R Z1547 u78 78) u86 86),(R (R Z5161 u78 78) u120 120),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨Z2477,(R (R Z6570 u40 40) u104 104),Z2477,Z2477⟩,⟨(R Z3315 u120 120),(R (R Z7570 u40 40) u104 104),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,(R (R Z7662 u40 40) u104 104),(R u65 Z20 65)⟩,⟨Z878,Z4382,Z878,Z878⟩,⟨Z1603,Z5194,Z1603,Z1603⟩,⟨Z2574,(R Z6660 u46 46),Z2574,Z2574⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3613,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1039,Z4556,Z1039,Z1039⟩,⟨(R (R Z1866 u98 98) u104 104),Z5409,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R Z2696 u120 120),(R (R (R Z6938 u6 6) u40 40) u104 104),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3883,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1225 u8 8),Z4726,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2221,Z5710,Z2221,Z2221⟩,⟨(R u57 Z2950 57),(R (R Z7148 u40 40) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z726,(R Z4186 u78 78),Z726,Z726⟩,⟨(R u91 Z1426 91),(R (R Z5090 u78 78) u86 86),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u126 Z2367 126),(R Z6052 u6 6),(R u126 Z2367 126),(R u126 Z2367 126)⟩,⟨(R u126 Z3203 126),(R (R Z7373 u40 40) u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3443,(R (R Z7769 u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z925,Z4432,Z925,Z925⟩,⟨Z1648,Z5265,Z1648,Z1648⟩,⟨Z2623,Z6762,Z2623,Z2623⟩⟩,⟨⟨(R u72 Z384 72),Z3651,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1097,Z4594,Z1097,Z1097⟩,⟨(R u101 Z1996 101),(R Z5463 u86 86),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2813,(R Z6975 u6 6),Z2813,Z2813⟩⟩,⟨⟨Z580,Z4080,Z580,Z580⟩,⟨Z1328,(R Z4955 u86 86),Z1328,Z1328⟩,⟨Z2237,(R Z5743 u120 120),Z2237,Z2237⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7197,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z759,Z4230,Z759,Z759⟩,⟨Z1481,(R Z5118 u78 78),Z1481,Z1481⟩,⟨Z2417,Z6118,Z2417,Z2417⟩,⟨Z3246,(R Z7441 u54 54),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3510,(R (R (R Z7806 u40 40) u46 46) u104 104),(R u1 Z101 1)⟩,⟨(R u91 Z979 91),Z4472,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u34 Z1726 34),(R Z5322 u86 86),(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2652,(R (R Z6859 u40 40) u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z415 1),Z3762,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1180,(R Z4634 u120 120),Z1180,Z1180⟩,⟨(R u34 Z2137 34),Z5591,(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨Z2858,(R (R (R Z7014 u6 6) u40 40) u104 104),Z2858,Z2858⟩⟩,⟨⟨Z606,Z4118,Z606,Z606⟩,⟨(R u27 Z1377 27),Z5021,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2257,Z5789,Z2257,Z2257⟩,⟨Z3096,Z7244,Z3096,Z3096⟩⟩,⟨⟨Z781,Z4276,Z781,Z781⟩,⟨Z1508,(R Z5141 u78 78),Z1508,Z1508⟩,⟨Z2442,(R Z6390 u54 54),Z2442,Z2442⟩,⟨Z3281,(R Z7506 u46 46),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3563,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1016,Z4518,Z1016,Z1016⟩,⟨Z1818,(R Z5369 u120 120),Z1818,Z1818⟩,⟨Z2668,(R (R Z6911 u6 6) u46 46),Z2668,Z2668⟩⟩,⟨⟨Z481,Z3833,Z481,Z481⟩,⟨Z1199,(R Z4678 u120 120),Z1199,Z1199⟩,⟨Z2175,Z5635,Z2175,Z2175⟩,⟨(R u121 Z2933 121),Z7051,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R Z4150 u78 78),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1394,(R Z5066 u78 78),Z1394,Z1394⟩,⟨Z2273,(R Z5857 u120 120),Z2273,Z2273⟩,⟨(R u121 Z3149 121),Z7298,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u72 Z811 72),(R Z4328 u86 86),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u27 Z1560 27),(R Z5169 u78 78),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2487 u104 104),(R (R (R Z6605 u40 40) u46 46) u104 104),(R Z2487 u104 104),(R Z2487 u104 104)⟩,⟨Z3323,Z7586,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3390,(R (R Z7666 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z896,Z4394,Z896,Z896⟩,⟨Z1622,(R Z5204 u120 120),Z1622,Z1622⟩,⟨Z2585,(R (R (R Z6723 u6 6) u40 40) u104 104),Z2585,Z2585⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3619,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1044,Z4566,Z1044,Z1044⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z5431 u86 86),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u101 Z2732 101),(R Z6944 u6 6),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3887,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u72 Z1235 72),(R (R Z4906 u78 78) u86 86),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2225,Z5716,Z2225,Z2225⟩,⟨(R u126 (R u121 Z2973 121) 126),(R Z7155 u54 54),(R u126 (R u121 Z2973 121) 126),(R u126 (R u121 Z2973 121) 126)⟩⟩,⟨⟨Z733,Z4200,Z733,Z733⟩,⟨(R u91 Z1430 91),(R (R Z5096 u78 78) u86 86),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2389,(R (R (R Z6069 u6 6) u40 40) u104 104),Z2389,Z2389⟩,⟨(R u126 Z3207 126),(R Z7384 u46 46),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3465,(R (R (R Z7773 u40 40) u54 54) u104 104),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z932 u86 86),Z4442,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1652,(R Z5294 u120 120),Z1652,Z1652⟩,⟨Z2632,(R Z6800 u46 46),Z2632,Z2632⟩⟩,⟨⟨(R u72 Z391 72),Z3718,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1151,Z4602,Z1151,Z1151⟩,⟨(R u101 Z2000 101),(R Z5491 u86 86),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R Z6986 u6 6) u46 46),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z589,Z4088,Z589,Z589⟩,⟨Z1344,Z4980,Z1344,Z1344⟩,⟨Z2241,(R Z5757 u120 120),Z2241,Z2241⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7207 u40 40) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z765,(R Z4240 u120 120),Z765,Z765⟩,⟨Z1493,(R (R Z5123 u78 78) u120 120),Z1493,Z1493⟩,⟨Z2425,Z6179,Z2425,Z2425⟩,⟨Z3258,(R (R (R Z7462 u40 40) u46 46) u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3519,(R (R Z7810 u40 40) u104 104),(R u65 Z118 65)⟩,⟨Z989,Z4482,Z989,Z989⟩,⟨Z1773,Z5334,Z1773,Z1773⟩,⟨Z2656,(R Z6870 u46 46),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z443 65),Z3794,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1184,Z4648,Z1184,Z1184⟩,⟨Z2150,Z5599,Z2150,Z2150⟩,⟨Z2877,(R (R Z7019 u6 6) u54 54),Z2877,Z2877⟩⟩,⟨⟨Z610,(R Z4126 u78 78),Z610,Z610⟩,⟨(R u91 Z1381 91),Z5029,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2261,(R Z5819 u120 120),Z2261,Z2261⟩,⟨Z3101,(R (R Z7265 u40 40) u104 104),Z3101,Z3101⟩⟩,⟨⟨Z789,Z4296,Z789,Z789⟩,⟨Z1517,(R Z5145 u78 78),Z1517,Z1517⟩,⟨(R (R Z2461 u40 40) u46 46),Z6442,(R (R Z2461 u40 40) u46 46),(R (R Z2461 u40 40) u46 46)⟩,⟨Z3289,(R (R Z7539 u40 40) u104 104),Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3570,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1026,Z4526,Z1026,Z1026⟩,⟨Z1826,Z5377,Z1826,Z1826⟩,⟨Z2675,(R Z6916 u6 6),Z2675,Z2675⟩⟩,⟨⟨Z485,Z3859,Z485,Z485⟩,⟨Z1203,Z4690,Z1203,Z1203⟩,⟨Z2195,(R Z5649 u120 120),Z2195,Z2195⟩,⟨(R u121 Z2937 121),(R (R Z7099 u40 40) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z660,(R Z4158 u78 78),Z660,Z660⟩,⟨(R u27 Z1398 27),(R Z5072 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2307 101),(R Z5870 u120 120),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u126 Z3188 126),(R (R Z7312 u40 40) u104 104),(R u126 Z3188 126),(R u126 Z3188 126)⟩⟩,⟨⟨(R u72 Z821 72),(R Z4342 u86 86),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u27 Z1571 27),(R Z5175 u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2519 121),(R (R Z6610 u40 40) u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3333,(R (R Z7607 u40 40) u104 104),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,(R Z7619 u46 46),(R u1 Z5 1)⟩,⟨(R u1 Z836 1),(R (R Z4356 u86 86) u120 120),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1586 91),(R (R Z5183 u78 78) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2537,(R (R (R Z6619 u40 40) u54 54) u104 104),Z2537,Z2537⟩⟩,⟨⟨(R u72 Z184 72),Z3589,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1031,(R Z4538 u120 120),Z1031,Z1031⟩,⟨(R u34 Z1834 34),Z5394,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2683,(R Z6925 u6 6),Z2683,Z2683⟩⟩,⟨⟨(R Z507 u78 78),Z3864,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1212,Z4700,Z1212,Z1212⟩,⟨Z2205,(R Z5689 u120 120),Z2205,Z2205⟩,⟨(R u121 Z2942 121),Z7123,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z670,(R Z4168 u78 78),Z670,Z670⟩,⟨(R u27 Z1403 27),(R Z5078 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2317 101),Z5986,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u126 Z3196 126),(R (R Z7335 u40 40) u104 104),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3418,(R (R Z7707 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z906,Z4410,Z906,Z906⟩,⟨Z1635,(R Z5231 u120 120),Z1635,Z1635⟩,⟨(R Z2593 u98 98),(R (R Z6740 u40 40) u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u72 Z334 72),Z3639,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1068 u5 5) u53 53),(R Z4576 u120 120),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R u101 Z1898 101),(R Z5440 u86 86),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2742 101),(R Z6960 u6 6),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4062 u86 86),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4915 u78 78),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2230,Z5725,Z2230,Z2230⟩,⟨(R u126 (R u121 Z2978 121) 126),(R (R Z7180 u40 40) u104 104),(R u126 (R u121 Z2978 121) 126),(R u126 (R u121 Z2978 121) 126)⟩⟩,⟨⟨Z749,Z4214,Z749,Z749⟩,⟨Z1461,(R Z5106 u78 78),Z1461,Z1461⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z6078 u6 6) u46 46),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3219,(R Z7408 u54 54),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3472,(R (R Z7799 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R u27 Z941 27),(R Z4454 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1657,(R Z5307 u120 120),Z1657,Z1657⟩,⟨Z2645,(R Z6823 u46 46),Z2645,Z2645⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3732,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨Z1167,Z4618,Z1167,Z1167⟩,⟨(R u121 Z2102 121),(R (R Z5505 u86 86) u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2850,(R (R Z7006 u6 6) u54 54),Z2850,Z2850⟩⟩,⟨⟨Z595,Z4098,Z595,Z595⟩,⟨Z1354,(R Z5008 u120 120),Z1354,Z1354⟩,⟨Z2250,Z5774,Z2250,Z2250⟩,⟨Z3075,(R (R Z7219 u40 40) u104 104),Z3075,Z3075⟩⟩,⟨⟨Z773,Z4260,Z773,Z773⟩,⟨Z1499,(R Z5131 u78 78),Z1499,Z1499⟩,⟨Z2430,Z6228,Z2430,Z2430⟩,⟨Z3264,(R (R Z7467 u40 40) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3539,(R (R (R Z7816 u40 40) u54 54) u104 104),(R u65 Z130 65)⟩,⟨Z1003,(R Z4500 u120 120),Z1003,Z1003⟩,⟨Z1799,Z5353,Z1799,Z1799⟩,⟨Z2661,(R Z6894 u6 6),Z2661,Z2661⟩⟩,⟨⟨Z462,Z3823,Z462,Z462⟩,⟨Z1190,(R Z4660 u120 120),Z1190,Z1190⟩,⟨(R Z2164 u98 98),Z5616,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u57 Z2917 57),(R (R Z7028 u6 6) u54 54),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z615,(R Z4136 u78 78),Z615,Z615⟩,⟨(R u91 Z1387 91),(R Z5053 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2266,(R Z5843 u120 120),Z2266,Z2266⟩,⟨(R u126 (R u121 Z3132 121) 126),(R (R Z7270 u40 40) u104 104),(R u126 (R u121 Z3132 121) 126),(R u126 (R u121 Z3132 121) 126)⟩⟩,⟨⟨(R Z799 u8 8),Z4310,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u126 Z1530 126),(R Z5154 u78 78),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2468,Z6500,Z2468,Z2468⟩,⟨(R u126 Z3302 126),(R (R Z7544 u40 40) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3357,(R (R Z7652 u40 40) u104 104),(R u1 Z15 1)⟩,⟨(R u65 Z868 65),(R Z4368 u86 86),(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u91 Z1596 91),(R (R Z5189 u78 78) u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u34 Z2561 34),(R (R Z6626 u40 40) u104 104),(R u34 Z2561 34),(R u34 Z2561 34)⟩⟩,⟨⟨Z191,Z3599,Z191,Z191⟩,⟨Z1036,Z4550,Z1036,Z1036⟩,⟨Z1854,(R Z5404 u120 120),Z1854,Z1854⟩,⟨Z2693,(R (R Z6929 u6 6) u54 54),Z2693,Z2693⟩⟩,⟨⟨(R Z511 u78 78),Z3880,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1222 u8 8),(R Z4712 u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2217,(R Z5704 u120 120),Z2217,Z2217⟩,⟨Z2946,(R (R Z7145 u40 40) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z683,(R (R Z4176 u78 78) u120 120),Z683,Z683⟩,⟨(R u91 Z1423 91),(R (R Z5084 u78 78) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2356,Z6026,Z2356,Z2356⟩,⟨(R u126 Z3200 126),(R (R Z7370 u40 40) u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3436,(R (R Z7711 u40 40) u104 104),(R u65 Z33 65)⟩,⟨Z913,Z4426,Z913,Z913⟩,⟨Z1643,Z5248,Z1643,Z1643⟩,⟨Z2616,(R Z6758 u46 46),Z2616,Z2616⟩⟩,⟨⟨(R u72 Z380 72),Z3645,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1093 u86 86),Z4588,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u101 Z1903 101),(R Z5447 u86 86),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z6967 u6 6),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z576,Z4072,Z576,Z576⟩,⟨Z1307,Z4939,Z1307,Z1307⟩,⟨Z2234,Z5737,Z2234,Z2234⟩,⟨(R u121 Z2982 121),Z7188,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z754,Z4224,Z754,Z754⟩,⟨Z1470,(R Z5115 u78 78),Z1470,Z1470⟩,⟨Z2414,(R Z6088 u6 6),Z2414,Z2414⟩,⟨Z3237,(R Z7431 u54 54),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,(R (R (R Z7803 u40 40) u46 46) u104 104),(R u1 Z89 1)⟩,⟨(R u91 Z971 91),Z4466,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5316 u86 86),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2649,(R (R Z6856 u40 40) u104 104),Z2649,Z2649⟩⟩,⟨⟨Z406,Z3754,Z406,Z406⟩,⟨Z1176,Z4626,Z1176,Z1176⟩,⟨Z2117,Z5571,Z2117,Z2117⟩,⟨(R Z2855 u120 120),(R (R (R Z7011 u6 6) u40 40) u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z602,(R Z4108 u120 120),Z602,Z602⟩,⟨Z1358,Z5015,Z1358,Z1358⟩,⟨Z2254,Z5780,Z2254,Z2254⟩,⟨Z3093,Z7239,Z3093,Z3093⟩⟩,⟨⟨Z777,Z4270,Z777,Z777⟩,⟨Z1503,(R Z5138 u78 78),Z1503,Z1503⟩,⟨Z2434,(R (R Z6320 u40 40) u104 104),Z2434,Z2434⟩,⟨Z3272,Z7490,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z161,Z3547,(R Z7839 u46 46),Z161⟩,⟨Z1012,Z4512,Z1012,Z1012⟩,⟨Z1814,Z5360,Z1814,Z1814⟩,⟨Z2665,(R Z6902 u6 6),Z2665,Z2665⟩⟩,⟨⟨Z475,Z3829,Z475,Z475⟩,⟨Z1196,Z4672,Z1196,Z1196⟩,⟨(R Z2168 u98 98),Z5624,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2930 121),Z7038,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z621,(R Z4144 u78 78),Z621,Z621⟩,⟨(R u91 Z1391 91),(R Z5062 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2270,Z5851,Z2270,Z2270⟩,⟨(R u121 Z3142 121),(R Z7284 u54 54),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4322 u86 86),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1553,(R Z5162 u78 78),Z1553,Z1553⟩,⟨Z2480,(R (R Z6572 u40 40) u104 104),Z2480,Z2480⟩,⟨Z3317,(R Z7572 u46 46),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R (R Z7663 u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z883,Z4384,Z883,Z883⟩,⟨Z1606,Z5196,Z1606,Z1606⟩,⟨Z2578,Z6696,Z2578,Z2578⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3614,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1040,Z4558,Z1040,Z1040⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5412 u120 120),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R Z2698 u120 120),(R (R Z6940 u6 6) u46 46),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3884,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1227 u8 8),Z4728,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2222,Z5711,Z2222,Z2222⟩,⟨(R u57 Z2954 57),(R (R (R Z7149 u40 40) u54 54) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z728,(R Z4188 u78 78),Z728,Z728⟩,⟨(R u91 Z1427 91),(R (R Z5091 u78 78) u86 86),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2377 u78 78) u102 102),(R Z6058 u6 6),(R (R Z2377 u78 78) u102 102),(R (R Z2377 u78 78) u102 102)⟩,⟨(R u126 Z3204 126),(R (R (R Z7374 u40 40) u54 54) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3445,(R (R (R Z7770 u40 40) u46 46) u104 104),(R u1 Z38 1)⟩,⟨Z929,Z4434,Z929,Z929⟩,⟨Z1649,Z5267,Z1649,Z1649⟩,⟨Z2626,(R (R Z6771 u40 40) u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u72 Z385 72),Z3708,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1100,Z4596,Z1100,Z1100⟩,⟨(R u101 Z1997 101),(R Z5472 u86 86),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2815,(R (R Z6979 u6 6) u54 54),Z2815,Z2815⟩⟩,⟨⟨Z582,Z4082,Z582,Z582⟩,⟨Z1329,(R Z4957 u86 86),Z1329,Z1329⟩,⟨Z2238,(R Z5747 u120 120),Z2238,Z2238⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7199 u54 54),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z760,Z4232,Z760,Z760⟩,⟨Z1482,(R Z5120 u78 78),Z1482,Z1482⟩,⟨Z2418,(R (R Z6138 u40 40) u104 104),Z2418,Z2418⟩,⟨Z3247,(R (R Z7453 u40 40) u104 104),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3512,(R (R (R Z7807 u40 40) u46 46) u104 104),(R u65 Z115 65)⟩,⟨(R u91 Z980 91),Z4474,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u38 (R u34 Z1729 34) 38),(R (R Z5323 u86 86) u120 120),(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨Z2653,(R (R (R Z6860 u40 40) u54 54) u104 104),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z434 65),Z3763,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1181,Z4638,Z1181,Z1181⟩,⟨(R Z2140 u46 46),(R Z5594 u120 120),(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨Z2864,(R (R (R Z7015 u6 6) u40 40) u104 104),Z2864,Z2864⟩⟩,⟨⟨Z607,Z4120,Z607,Z607⟩,⟨(R u91 Z1378 91),Z5022,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2258,Z5793,Z2258,Z2258⟩,⟨Z3098,(R Z7245 u54 54),Z3098,Z3098⟩⟩,⟨⟨Z783,Z4286,Z783,Z783⟩,⟨Z1511,(R Z5142 u78 78),Z1511,Z1511⟩,⟨Z2445,Z6406,Z2445,Z2445⟩,⟨Z3282,(R (R Z7514 u40 40) u104 104),Z3282,Z3282⟩⟩⟩,⟨⟨⟨Z165,Z3564,Z165,Z165⟩,⟨Z1018,Z4520,Z1018,Z1018⟩,⟨(R u34 Z1820 34),Z5373,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2670,(R Z6912 u6 6),Z2670,Z2670⟩⟩,⟨⟨Z482,Z3835,Z482,Z482⟩,⟨Z1200,(R Z4680 u120 120),Z1200,Z1200⟩,⟨Z2191,Z5637,Z2191,Z2191⟩,⟨(R u121 Z2934 121),(R (R Z7060 u40 40) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R Z4152 u78 78),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u27 Z1395 27),(R Z5068 u78 78),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2274,(R Z5859 u120 120),Z2274,Z2274⟩,⟨(R u121 Z3150 121),(R (R Z7299 u40 40) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u72 Z812 72),(R Z4332 u86 86),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u27 Z1564 27),(R Z5171 u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2488,(R (R (R Z6606 u40 40) u46 46) u104 104),Z2488,Z2488⟩,⟨Z3326,(R (R Z7597 u40 40) u104 104),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R Z7674 u46 46),(R u65 Z25 65)⟩,⟨Z898,Z4398,Z898,Z898⟩,⟨Z1626,Z5205,Z1626,Z1626⟩,⟨(R Z2588 u98 98),(R (R Z6725 u6 6) u46 46),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3620,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R Z1063 u5 5),Z4568,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u101 Z1894 101),(R Z5432 u86 86),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2734 101),(R Z6945 u6 6),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4050 u78 78),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u72 Z1244 72),(R Z4908 u78 78),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2226,Z5718,Z2226,Z2226⟩,⟨(R u121 Z2974 121),Z7173,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z739,Z4202,Z739,Z739⟩,⟨Z1447,(R (R Z5099 u78 78) u86 86),Z1447,Z1447⟩,⟨Z2392,(R (R (R Z6070 u6 6) u40 40) u104 104),Z2392,Z2392⟩,⟨(R u126 Z3208 126),Z7394,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3467,(R (R Z7775 u40 40) u104 104),(R u34 (R u1 Z45 1) 34)⟩,⟨Z933,Z4444,Z933,Z933⟩,⟨Z1653,Z5295,Z1653,Z1653⟩,⟨Z2639,Z6802,Z2639,Z2639⟩⟩,⟨⟨(R u72 Z393 72),Z3719,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1152,(R Z4606 u120 120),Z1152,Z1152⟩,⟨(R Z2009 u104 104),(R Z5493 u86 86),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2843,(R Z6988 u6 6),Z2843,Z2843⟩⟩,⟨⟨Z590,Z4090,Z590,Z590⟩,⟨Z1347,Z4985,Z1347,Z1347⟩,⟨Z2242,Z5761,Z2242,Z2242⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7208,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z768,Z4242,Z768,Z768⟩,⟨Z1494,(R Z5124 u78 78),Z1494,Z1494⟩,⟨Z2426,Z6191,Z2426,Z2426⟩,⟨Z3259,(R (R Z7463 u40 40) u104 104),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3521,(R (R (R Z7812 u40 40) u54 54) u104 104),(R u65 Z125 65)⟩,⟨Z993,Z4486,Z993,Z993⟩,⟨(R (R Z1787 u33 33) u39 39),Z5341,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2657,(R Z6872 u46 46),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z450 65),Z3799,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1186,Z4650,Z1186,Z1186⟩,⟨Z2155,Z5601,Z2155,Z2155⟩,⟨(R (R Z2880 u40 40) u54 54),(R (R Z7022 u6 6) u46 46),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨Z611,(R Z4128 u78 78),Z611,Z611⟩,⟨(R u91 Z1382 91),Z5033,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2262,Z5820,Z2262,Z2262⟩,⟨Z3102,(R (R (R Z7266 u40 40) u46 46) u104 104),Z3102,Z3102⟩⟩,⟨⟨Z790,(R Z4298 u120 120),Z790,Z790⟩,⟨(R Z1522 u62 62),(R Z5147 u78 78),(R Z1522 u62 62),(R Z1522 u62 62)⟩,⟨Z2462,(R (R Z6462 u40 40) u104 104),Z2462,Z2462⟩,⟨(R u126 Z3291 126),(R (R (R Z7540 u40 40) u46 46) u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3572,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1027,Z4528,Z1027,Z1027⟩,⟨Z1827,(R Z5378 u120 120),Z1827,Z1827⟩,⟨Z2676,(R Z6917 u6 6),Z2676,Z2676⟩⟩,⟨⟨Z488,Z3860,Z488,Z488⟩,⟨Z1205,Z4692,Z1205,Z1205⟩,⟨Z2197,Z5651,Z2197,Z2197⟩,⟨(R u121 Z2938 121),Z7100,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4160 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u27 Z1399 27),(R (R Z5073 u78 78) u86 86),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2310 101),(R Z5954 u6 6),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u126 Z3192 126),Z7320,(R u126 Z3192 126),(R u126 Z3192 126)⟩⟩,⟨⟨Z822,(R Z4344 u86 86),Z822,Z822⟩,⟨(R u27 Z1572 27),(R Z5177 u78 78),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2523 121),(R (R Z6614 u40 40) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3335,(R (R Z7608 u40 40) u104 104),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3352,Z7629,(R u1 Z6 1)⟩,⟨(R u65 Z859 65),(R Z4358 u86 86),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1590 91),(R Z5184 u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2541,(R (R (R Z6620 u40 40) u54 54) u104 104),Z2541,Z2541⟩⟩,⟨⟨(R u72 Z185 72),Z3591,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1033,(R Z4540 u120 120),Z1033,Z1033⟩,⟨Z1838,(R Z5399 u120 120),Z1838,Z1838⟩,⟨Z2687,(R (R Z6926 u6 6) u46 46),Z2687,Z2687⟩⟩,⟨⟨(R Z508 u78 78),Z3866,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1214,Z4706,Z1214,Z1214⟩,⟨Z2207,(R Z5698 u120 120),Z2207,Z2207⟩,⟨(R u121 Z2943 121),(R Z7125 u54 54),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z672,(R Z4170 u78 78),Z672,Z672⟩,⟨(R u27 Z1404 27),(R Z5079 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2320 101),(R (R Z5998 u40 40) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u126 Z3197 126),(R (R Z7345 u40 40) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3420,(R (R Z7708 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z908,Z4412,Z908,Z908⟩,⟨Z1640,Z5236,Z1640,Z1640⟩,⟨Z2594,Z6748,Z2594,Z2594⟩⟩,⟨⟨(R u72 Z335 72),Z3641,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1089 u86 86),Z4578,(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨(R u101 Z1899 101),(R Z5442 u86 86),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2745 101),(R (R (R Z6963 u6 6) u40 40) u104 104),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4064 u86 86),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4917 u78 78) u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2231,Z5732,Z2231,Z2231⟩,⟨(R u126 (R u121 Z2979 121) 126),Z7184,(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩⟩,⟨⟨Z751,Z4216,Z751,Z751⟩,⟨Z1467,(R Z5107 u78 78),Z1467,Z1467⟩,⟨Z2411,(R (R Z6080 u6 6) u46 46),Z2411,Z2411⟩,⟨Z3233,(R (R Z7415 u40 40) u104 104),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,(R (R (R Z7800 u40 40) u54 54) u104 104),(R u65 Z67 65)⟩,⟨(R u27 Z945 27),(R Z4456 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1658,(R Z5309 u120 120),Z1658,Z1658⟩,⟨Z2646,(R (R Z6831 u40 40) u104 104),Z2646,Z2646⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z3750,(R (R u72 Z403 72) u104 104),(R (R u72 Z403 72) u104 104)⟩,⟨Z1170,Z4620,Z1170,Z1170⟩,⟨(R u121 Z2106 121),(R Z5507 u86 86),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2852,(R Z7007 u6 6),Z2852,Z2852⟩⟩,⟨⟨Z596,Z4100,Z596,Z596⟩,⟨Z1355,Z5012,Z1355,Z1355⟩,⟨Z2251,(R Z5775 u120 120),Z2251,Z2251⟩,⟨Z3076,Z7223,Z3076,Z3076⟩⟩,⟨⟨Z774,Z4262,Z774,Z774⟩,⟨Z1500,(R (R Z5134 u78 78) u120 120),Z1500,Z1500⟩,⟨Z2431,(R (R Z6262 u40 40) u104 104),Z2431,Z2431⟩,⟨Z3269,Z7472,Z3269,Z3269⟩⟩⟩,⟨⟨⟨Z139,Z3540,(R (R Z7817 u40 40) u104 104),Z139⟩,⟨Z1005,Z4502,Z1005,Z1005⟩,⟨Z1808,Z5357,Z1808,Z1808⟩,⟨Z2662,(R Z6897 u6 6),Z2662,Z2662⟩⟩,⟨⟨Z465,Z3824,Z465,Z465⟩,⟨Z1193,Z4662,Z1193,Z1193⟩,⟨(R Z2165 u98 98),Z5618,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R u57 Z2924 57),(R Z7030 u6 6),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z616,(R Z4138 u78 78),Z616,Z616⟩,⟨(R u91 Z1388 91),(R Z5057 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2267,Z5844,Z2267,Z2267⟩,⟨(R u126 (R u121 Z3136 121) 126),(R (R Z7271 u40 40) u104 104),(R u126 (R u121 Z3136 121) 126),(R u126 (R u121 Z3136 121) 126)⟩⟩,⟨⟨Z800,Z4312,Z800,Z800⟩,⟨(R u126 Z1533 126),(R Z5156 u78 78),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2473,(R (R Z6502 u40 40) u104 104),Z2473,Z2473⟩,⟨(R u126 Z3303 126),(R (R Z7545 u40 40) u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3359,(R (R Z7660 u40 40) u104 104),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u65 Z872 65),Z4372,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1597 91),(R Z5191 u78 78),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2568,(R (R Z6628 u40 40) u104 104),Z2568,Z2568⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3601,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1037,Z4552,Z1037,Z1037⟩,⟨Z1864,Z5405,Z1864,Z1864⟩,⟨(R Z2694 u120 120),(R Z6931 u6 6),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,⟨Z1223,(R Z4718 u120 120),Z1223,Z1223⟩,⟨Z2219,Z5708,Z2219,Z2219⟩,⟨(R u57 Z2948 57),(R (R (R Z7146 u40 40) u46 46) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z724,(R Z4178 u78 78),Z724,Z724⟩,⟨(R u91 Z1424 91),(R Z5085 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u126 Z2358 126),(R Z6048 u6 6),(R u126 Z2358 126),(R u126 Z2358 126)⟩,⟨(R u126 Z3201 126),(R (R (R Z7371 u40 40) u46 46) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3437,(R Z7715 u54 54),(R u65 Z34 65)⟩,⟨Z918,Z4428,Z918,Z918⟩,⟨Z1646,Z5261,Z1646,Z1646⟩,⟨Z2619,Z6759,Z2619,Z2619⟩⟩,⟨⟨(R u72 Z381 72),Z3647,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1094,Z4590,Z1094,Z1094⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5451 u86 86),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2806,(R Z6970 u6 6),Z2806,Z2806⟩⟩,⟨⟨Z578,Z4074,Z578,Z578⟩,⟨Z1318,Z4942,Z1318,Z1318⟩,⟨Z2235,(R Z5739 u120 120),Z2235,Z2235⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7191,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z755,Z4226,Z755,Z755⟩,⟨Z1475,(R Z5116 u78 78),Z1475,Z1475⟩,⟨Z2415,(R (R Z6092 u6 6) u54 54),Z2415,Z2415⟩,⟨Z3240,(R (R Z7436 u40 40) u104 104),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,(R (R (R Z7804 u40 40) u46 46) u104 104),(R u1 Z92 1)⟩,⟨(R u91 Z973 91),Z4468,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z5317 u86 86),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨Z2650,(R (R (R Z6857 u40 40) u46 46) u104 104),Z2650,Z2650⟩⟩,⟨⟨(R u1 Z408 1),Z3756,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1177,Z4628,Z1177,Z1177⟩,⟨(R u34 Z2119 34),(R Z5583 u120 120),(R u34 Z2119 34),(R u34 Z2119 34)⟩,⟨(R Z2856 u120 120),(R (R (R Z7012 u6 6) u40 40) u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z604,Z4110,Z604,Z604⟩,⟨(R u27 Z1364 27),(R Z5017 u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2255,(R Z5783 u120 120),Z2255,Z2255⟩,⟨Z3094,(R (R Z7240 u40 40) u104 104),Z3094,Z3094⟩⟩,⟨⟨Z778,Z4272,Z778,Z778⟩,⟨Z1505,(R Z5139 u78 78),Z1505,Z1505⟩,⟨Z2435,(R (R Z6370 u40 40) u104 104),Z2435,Z2435⟩,⟨Z3273,(R (R Z7493 u40 40) u104 104),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3548,(R Z7852 u54 54),(R Z162 u8 8)⟩,⟨Z1014,Z4514,Z1014,Z1014⟩,⟨Z1815,Z5363,Z1815,Z1815⟩,⟨Z2666,(R Z6906 u6 6),Z2666,Z2666⟩⟩,⟨⟨Z478,Z3830,Z478,Z478⟩,⟨Z1197,Z4674,Z1197,Z1197⟩,⟨(R Z2169 u98 98),Z5625,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u121 Z2931 121),(R (R Z7045 u40 40) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4146 u78 78),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1392 91),(R Z5063 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2271,(R Z5853 u120 120),Z2271,Z2271⟩,⟨(R u121 Z3143 121),Z7285,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u72 Z808 72),(R Z4324 u86 86),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u27 Z1554 27),(R Z5165 u78 78),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2485 u104 104),Z6588,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3319,Z7573,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3386,(R (R (R Z7664 u40 40) u54 54) u104 104),(R u65 Z22 65)⟩,⟨Z885,Z4386,Z885,Z885⟩,⟨Z1620,Z5197,Z1620,Z1620⟩,⟨Z2580,(R Z6714 u6 6),Z2580,Z2580⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z3615,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1041,Z4562,Z1041,Z1041⟩,⟨(R Z1868 u98 98),(R Z5414 u120 120),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R Z2699 u120 120),(R Z6942 u6 6),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3885,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1232,(R Z4904 u78 78),Z1232,Z1232⟩,⟨Z2223,(R Z5713 u120 120),Z2223,Z2223⟩,⟨(R u57 Z2955 57),(R (R Z7150 u40 40) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z729,Z4190,Z729,Z729⟩,⟨(R u91 Z1428 91),(R (R Z5092 u78 78) u86 86),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2382,(R Z6060 u6 6),Z2382,Z2382⟩,⟨(R u126 Z3205 126),(R (R Z7375 u40 40) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3446,(R (R Z7771 u40 40) u104 104),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z930 u86 86),Z4436,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1650,Z5278,Z1650,Z1650⟩,⟨Z2627,(R (R Z6785 u40 40) u104 104),Z2627,Z2627⟩⟩,⟨⟨(R u72 Z387 72),Z3715,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1106,Z4598,Z1106,Z1106⟩,⟨(R u101 Z1998 101),(R Z5481 u86 86),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2824,(R (R (R Z6984 u6 6) u40 40) u104 104),Z2824,Z2824⟩⟩,⟨⟨Z583,Z4084,Z583,Z583⟩,⟨Z1330,(R Z4965 u86 86),Z1330,Z1330⟩,⟨Z2239,(R Z5749 u120 120),Z2239,Z2239⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7200,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z761,Z4234,Z761,Z761⟩,⟨Z1483,(R Z5121 u78 78),Z1483,Z1483⟩,⟨Z2420,(R (R Z6140 u40 40) u104 104),Z2420,Z2420⟩,⟨Z3251,Z7457,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3515,(R (R Z7808 u40 40) u104 104),(R u65 Z116 65)⟩,⟨(R u91 Z982 91),Z4476,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5324 u86 86),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2654,(R (R Z6861 u40 40) u104 104),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z437 65),Z3784,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1182,Z4640,Z1182,Z1182⟩,⟨Z2144,Z5595,Z2144,Z2144⟩,⟨Z2866,(R (R Z7016 u6 6) u46 46),Z2866,Z2866⟩⟩,⟨⟨Z608,(R Z4122 u78 78),Z608,Z608⟩,⟨(R u91 Z1379 91),(R Z5025 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2259,Z5799,Z2259,Z2259⟩,⟨Z3099,(R (R Z7257 u40 40) u104 104),Z3099,Z3099⟩⟩,⟨⟨Z784,Z4290,Z784,Z784⟩,⟨Z1512,(R Z5143 u78 78),Z1512,Z1512⟩,⟨Z2454,(R (R Z6418 u40 40) u104 104),Z2454,Z2454⟩,⟨Z3283,(R Z7519 u54 54),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3566,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1022,Z4522,Z1022,Z1022⟩,⟨(R u34 Z1821 34),Z5374,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2671,(R (R Z6914 u6 6) u54 54),Z2671,Z2671⟩⟩,⟨⟨Z483,Z3854,Z483,Z483⟩,⟨Z1201,Z4682,Z1201,Z1201⟩,⟨Z2193,Z5642,Z2193,Z2193⟩,⟨(R u121 Z2935 121),(R (R Z7074 u40 40) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R Z4154 u78 78),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u27 Z1396 27),(R (R Z5069 u78 78) u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2275,(R Z5863 u120 120),Z2275,Z2275⟩,⟨(R u126 Z3186 126),Z7303,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z813,(R Z4334 u86 86),Z813,Z813⟩,⟨(R u27 Z1565 27),(R Z5172 u78 78),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2490 57),(R (R (R Z6607 u40 40) u46 46) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3327,(R (R Z7605 u40 40) u104 104),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,(R (R Z7697 u40 40) u104 104),(R u65 Z26 65)⟩,⟨Z901,Z4400,Z901,Z901⟩,⟨Z1627,(R Z5210 u86 86),Z1627,Z1627⟩,⟨(R Z2590 u98 98),(R Z6727 u6 6),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3633,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4570,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u101 Z1895 101),(R Z5433 u86 86),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2736 101),(R (R (R Z6951 u6 6) u40 40) u104 104),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4052 u78 78),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1249 u86 86) u120 120),(R Z4910 u78 78),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2227,Z5719,Z2227,Z2227⟩,⟨(R u121 Z2975 121),Z7174,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z742,Z4206,Z742,Z742⟩,⟨Z1449,(R (R Z5101 u78 78) u86 86),Z1449,Z1449⟩,⟨Z2401,(R (R (R Z6071 u6 6) u40 40) u104 104),Z2401,Z2401⟩,⟨(R u126 Z3209 126),Z7398,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3469,(R Z7788 u54 54),(R u65 Z62 65)⟩,⟨(R Z934 u86 86),Z4446,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1654,Z5297,Z1654,Z1654⟩,⟨Z2641,Z6806,Z2641,Z2641⟩⟩,⟨⟨(R u72 Z396 72),Z3722,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1158,(R Z4608 u120 120),Z1158,Z1158⟩,⟨(R u57 Z2067 57),(R (R Z5499 u86 86) u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2845,(R (R Z6989 u6 6) u54 54),Z2845,Z2845⟩⟩,⟨⟨Z591,Z4092,Z591,Z591⟩,⟨Z1349,(R Z4987 u120 120),Z1349,Z1349⟩,⟨Z2243,Z5765,Z2243,Z2243⟩,⟨Z3052,(R Z7209 u46 46),Z3052,Z3052⟩⟩,⟨⟨Z770,Z4250,Z770,Z770⟩,⟨Z1495,(R Z5126 u78 78),Z1495,Z1495⟩,⟨Z2427,(R (R Z6202 u40 40) u104 104),Z2427,Z2427⟩,⟨Z3260,(R (R Z7464 u40 40) u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3522,(R (R Z7813 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z999,Z4490,Z999,Z999⟩,⟨(R (R Z1788 u33 33) u39 39),Z5342,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2658,(R Z6884 u6 6),Z2658,Z2658⟩⟩,⟨⟨Z455,Z3818,Z455,Z455⟩,⟨Z1187,Z4652,Z1187,Z1187⟩,⟨Z2156,(R Z5604 u120 120),Z2156,Z2156⟩,⟨(R Z2884 u40 40),(R (R Z7023 u6 6) u46 46),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z612,(R (R Z4130 u78 78) u86 86),Z612,Z612⟩,⟨(R u91 Z1383 91),(R Z5038 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2263,(R Z5828 u120 120),Z2263,Z2263⟩,⟨Z3103,(R (R Z7267 u40 40) u104 104),Z3103,Z3103⟩⟩,⟨⟨Z793,(R Z4300 u120 120),Z793,Z793⟩,⟨(R Z1523 u62 62),(R Z5148 u78 78),(R Z1523 u62 62),(R Z1523 u62 62)⟩,⟨Z2464,(R (R Z6464 u40 40) u104 104),Z2464,Z2464⟩,⟨(R u126 Z3293 126),(R (R Z7541 u40 40) u104 104),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨Z175,Z3574,Z175,Z175⟩,⟨Z1028,Z4530,Z1028,Z1028⟩,⟨Z1828,Z5379,Z1828,Z1828⟩,⟨Z2677,(R Z6918 u6 6),Z2677,Z2677⟩⟩,⟨⟨Z499,Z3861,Z499,Z499⟩,⟨Z1206,(R Z4694 u120 120),Z1206,Z1206⟩,⟨Z2198,Z5656,Z2198,Z2198⟩,⟨(R u121 Z2939 121),(R (R Z7110 u40 40) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z666 u78 78),(R Z4162 u78 78),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u27 Z1400 27),(R Z5075 u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2311 101),Z5963,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u126 Z3193 126),Z7321,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R u72 Z823 72),(R Z4346 u86 86),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u91 Z1580 91),(R Z5178 u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2525 121),(R (R Z6616 u40 40) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3337,(R (R (R Z7609 u40 40) u54 54) u104 104),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3353,(R (R Z7635 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u65 Z862 65),(R Z4360 u86 86),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u91 Z1591 91),(R Z5186 u78 78),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u34 Z2551 34),(R (R Z6622 u40 40) u104 104),(R u34 Z2551 34),(R u34 Z2551 34)⟩⟩,⟨⟨(R u72 Z186 72),Z3595,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1034,Z4542,Z1034,Z1034⟩,⟨Z1852,Z5400,Z1852,Z1852⟩,⟨Z2688,(R Z6927 u6 6),Z2688,Z2688⟩⟩,⟨⟨Z509,Z3868,Z509,Z509⟩,⟨Z1216,Z4708,Z1216,Z1216⟩,⟨Z2211,Z5699,Z2211,Z2211⟩,⟨(R u121 Z2944 121),(R (R Z7137 u40 40) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z674,(R Z4172 u78 78),Z674,Z674⟩,⟨(R u91 Z1421 91),(R Z5082 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2322 101),(R (R Z6000 u40 40) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u126 Z3198 126),(R (R Z7362 u40 40) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3432,(R (R (R Z7709 u40 40) u54 54) u104 104),(R u65 Z31 65)⟩,⟨Z909,Z4418,Z909,Z909⟩,⟨Z1641,Z5240,Z1641,Z1641⟩,⟨Z2600,Z6755,Z2600,Z2600⟩⟩,⟨⟨(R u72 Z336 72),Z3642,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R Z1091 u86 86),Z4580,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u101 Z1901 101),(R Z5443 u86 86),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2746 101),(R Z6964 u6 6),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z560,Z4068,Z560,Z560⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4920 u78 78),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2232,(R Z5734 u120 120),Z2232,Z2232⟩,⟨(R u121 Z2980 121),(R Z7185 u54 54),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z752,Z4218,Z752,Z752⟩,⟨Z1468,(R Z5112 u78 78),Z1468,Z1468⟩,⟨Z2412,(R Z6084 u6 6),Z2412,Z2412⟩,⟨Z3234,Z7416,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,(R (R Z7801 u40 40) u104 104),(R u65 Z69 65)⟩,⟨(R u27 Z954 27),Z4458,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5314 u86 86),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2647,(R (R Z6848 u40 40) u104 104),Z2647,Z2647⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z3752,(R (R u72 Z404 72) u104 104),(R (R u72 Z404 72) u104 104)⟩,⟨Z1173,Z4622,Z1173,Z1173⟩,⟨(R u121 Z2109 121),Z5533,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2853 u120 120),(R (R (R Z7009 u6 6) u40 40) u104 104),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z598,Z4102,Z598,Z598⟩,⟨Z1356,Z5013,Z1356,Z1356⟩,⟨Z2252,Z5776,Z2252,Z2252⟩,⟨Z3077,Z7225,Z3077,Z3077⟩⟩,⟨⟨Z775,Z4264,Z775,Z775⟩,⟨Z1501,(R Z5135 u78 78),Z1501,Z1501⟩,⟨Z2432,(R (R Z6264 u40 40) u104 104),Z2432,Z2432⟩,⟨Z3270,(R Z7480 u54 54),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z141,Z3545,(R Z7824 u54 54),Z141⟩,⟨Z1008,Z4504,Z1008,Z1008⟩,⟨Z1812,Z5358,Z1812,Z1812⟩,⟨Z2663,(R Z6900 u6 6),Z2663,Z2663⟩⟩,⟨⟨Z471,Z3825,Z471,Z471⟩,⟨Z1194,Z4664,Z1194,Z1194⟩,⟨Z2166,Z5619,Z2166,Z2166⟩,⟨(R u57 Z2926 57),(R (R Z7035 u6 6) u54 54),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z617,(R Z4140 u78 78),Z617,Z617⟩,⟨(R u91 Z1389 91),(R Z5059 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2268,(R Z5847 u120 120),Z2268,Z2268⟩,⟨(R u126 (R u121 Z3137 121) 126),Z7276,(R u126 (R u121 Z3137 121) 126),(R u126 (R u121 Z3137 121) 126)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4318 u86 86),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u126 Z1539 126),(R Z5158 u78 78),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2474,(R (R Z6504 u40 40) u104 104),Z2474,Z2474⟩,⟨(R u126 Z3306 126),(R Z7565 u54 54),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3382,(R (R (R Z7661 u40 40) u46 46) u104 104),(R u65 Z19 65)⟩,⟨(R u65 Z875 65),Z4378,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u91 Z1598 91),(R Z5193 u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2571,Z6640,Z2571,Z2571⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3602,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1038,Z4554,Z1038,Z1038⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z5408 u120 120),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R Z2695 u120 120),(R Z6937 u6 6),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3882,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1224 u8 8),(R Z4720 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2220,Z5709,Z2220,Z2220⟩,⟨(R u57 Z2949 57),(R (R Z7147 u40 40) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z725,(R Z4180 u78 78),Z725,Z725⟩,⟨(R u91 Z1425 91),(R (R Z5089 u78 78) u86 86),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u126 Z2361 126),(R Z6050 u6 6),(R u126 Z2361 126),(R u126 Z2361 126)⟩,⟨(R u126 Z3202 126),(R (R Z7372 u40 40) u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨Z35,Z3441,(R Z7719 u46 46),Z35⟩,⟨Z924,Z4430,Z924,Z924⟩,⟨Z1647,(R Z5264 u120 120),Z1647,Z1647⟩,⟨Z2621,Z6760,Z2621,Z2621⟩⟩,⟨⟨(R u72 Z382 72),Z3649,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1096,Z4592,Z1096,Z1096⟩,⟨(R u101 Z1995 101),(R (R Z5460 u86 86) u120 120),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2811,(R (R (R Z6974 u6 6) u40 40) u104 104),Z2811,Z2811⟩⟩,⟨⟨Z579,Z4078,Z579,Z579⟩,⟨Z1324,(R Z4953 u86 86),Z1324,Z1324⟩,⟨Z2236,Z5740,Z2236,Z2236⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7194 u40 40) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z757,Z4228,Z757,Z757⟩,⟨Z1476,(R Z5117 u78 78),Z1476,Z1476⟩,⟨Z2416,(R Z6098 u6 6),Z2416,Z2416⟩,⟨Z3245,Z7439,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3508,(R (R (R (R Z7805 u40 40) u46 46) u54 54) u104 104),(R u1 Z99 1)⟩,⟨(R u91 Z977 91),Z4470,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u38 (R u34 Z1724 34) 38),(R Z5321 u86 86),(R u38 (R u34 Z1724 34) 38),(R u38 (R u34 Z1724 34) 38)⟩,⟨Z2651,(R (R Z6858 u40 40) u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z411 1),Z3757,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1178,Z4630,Z1178,Z1178⟩,⟨(R u34 Z2132 34),Z5587,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R Z2857 u120 120),(R (R (R (R Z7013 u6 6) u40 40) u54 54) u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z605,Z4112,Z605,Z605⟩,⟨(R u27 Z1371 27),Z5018,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2256,(R Z5785 u120 120),Z2256,Z2256⟩,⟨Z3095,Z7243,Z3095,Z3095⟩⟩,⟨⟨Z780,Z4274,Z780,Z780⟩,⟨Z1506,(R Z5140 u78 78),Z1506,Z1506⟩,⟨Z2441,(R (R Z6372 u40 40) u104 104),Z2441,Z2441⟩,⟨Z3274,(R (R Z7504 u40 40) u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3550,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1015,Z4516,Z1015,Z1015⟩,⟨Z1817,Z5364,Z1817,Z1817⟩,⟨Z2667,(R (R (R Z6909 u6 6) u40 40) u104 104),Z2667,Z2667⟩⟩,⟨⟨Z480,Z3832,Z480,Z480⟩,⟨Z1198,Z4676,Z1198,Z1198⟩,⟨Z2170,(R Z5634 u120 120),Z2170,Z2170⟩,⟨(R u121 Z2932 121),Z7049,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R Z4148 u78 78),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1393 91),(R Z5065 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2272,Z5854,Z2272,Z2272⟩,⟨(R u121 Z3144 121),Z7296,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z809,(R Z4326 u86 86),Z809,Z809⟩,⟨(R u27 Z1559 27),(R (R Z5168 u78 78) u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2486 u104 104),(R (R Z6602 u40 40) u104 104),(R Z2486 u104 104),(R Z2486 u104 104)⟩,⟨Z3321,(R (R Z7580 u40 40) u104 104),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3388,(R (R Z7665 u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z894,Z4390,Z894,Z894⟩,⟨Z1621,Z5203,Z1621,Z1621⟩,⟨Z2582,(R Z6717 u6 6),Z2582,Z2582⟩⟩,⟨⟨Z300,Z3616,Z300,Z300⟩,⟨Z1042,Z4564,Z1042,Z1042⟩,⟨(R Z1869 u104 104),(R (R Z5427 u86 86) u120 120),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u101 Z2729 101),(R (R Z6943 u6 6) u54 54),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3886,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u72 Z1233 72),(R Z4905 u78 78),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2224,Z5714,Z2224,Z2224⟩,⟨(R u57 Z2956 57),(R (R Z7151 u40 40) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z732,Z4198,Z732,Z732⟩,⟨(R u91 Z1429 91),(R (R Z5093 u78 78) u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2388,(R Z6066 u6 6),Z2388,Z2388⟩,⟨(R u126 Z3206 126),(R Z7380 u54 54),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3447,(R (R Z7772 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R Z931 u86 86),Z4438,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1651,Z5285,Z1651,Z1651⟩,⟨Z2630,(R (R Z6798 u40 40) u104 104),Z2630,Z2630⟩⟩,⟨⟨(R u72 Z390 72),Z3716,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1148,Z4600,Z1148,Z1148⟩,⟨(R u101 Z1999 101),(R (R Z5490 u86 86) u120 120),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z6985 u6 6),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z588,Z4086,Z588,Z588⟩,⟨Z1331,Z4966,Z1331,Z1331⟩,⟨Z2240,Z5751,Z2240,Z2240⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7204,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z764,(R Z4238 u120 120),Z764,Z764⟩,⟨Z1487,(R Z5122 u78 78),Z1487,Z1487⟩,⟨Z2424,Z6162,Z2424,Z2424⟩,⟨Z3257,(R (R Z7461 u40 40) u104 104),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,(R (R (R Z7809 u40 40) u54 54) u104 104),(R u65 Z117 65)⟩,⟨Z985,Z4478,Z985,Z985⟩,⟨Z1765,Z5328,Z1765,Z1765⟩,⟨Z2655,(R (R Z6862 u40 40) u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z441 65),Z3787,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1183,Z4646,Z1183,Z1183⟩,⟨Z2147,Z5598,Z2147,Z2147⟩,⟨Z2868,(R Z7017 u6 6),Z2868,Z2868⟩⟩,⟨⟨Z609,(R Z4124 u78 78),Z609,Z609⟩,⟨(R u91 Z1380 91),Z5026,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2260,(R Z5811 u120 120),Z2260,Z2260⟩,⟨Z3100,Z7263,Z3100,Z3100⟩⟩,⟨⟨Z787,Z4292,Z787,Z787⟩,⟨Z1514,(R (R Z5144 u78 78) u120 120),Z1514,Z1514⟩,⟨(R (R Z2456 u40 40) u46 46),(R (R Z6420 u40 40) u104 104),(R (R Z2456 u40 40) u46 46),(R (R Z2456 u40 40) u46 46)⟩,⟨Z3284,(R (R Z7531 u40 40) u104 104),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3569,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1025,Z4524,Z1025,Z1025⟩,⟨(R u34 Z1822 34),Z5376,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2673,(R Z6915 u6 6),Z2673,Z2673⟩⟩,⟨⟨Z484,Z3858,Z484,Z484⟩,⟨Z1202,Z4684,Z1202,Z1202⟩,⟨Z2194,(R Z5647 u120 120),Z2194,Z2194⟩,⟨(R u121 Z2936 121),(R (R Z7087 u40 40) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z656,(R Z4156 u78 78),Z656,Z656⟩,⟨(R u27 Z1397 27),(R Z5070 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2304 101),(R Z5865 u120 120),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u126 Z3187 126),(R Z7304 u54 54),(R u126 Z3187 126),(R u126 Z3187 126)⟩⟩,⟨⟨(R u72 Z820 72),(R Z4336 u86 86),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u27 Z1566 27),(R (R Z5174 u78 78) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2516 121),(R (R (R Z6608 u40 40) u46 46) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3331,(R (R (R Z7606 u40 40) u46 46) u104 104),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3415,(R (R Z7705 u40 40) u104 104),(R u65 Z27 65)⟩,⟨Z904,Z4402,Z904,Z904⟩,⟨Z1628,(R Z5211 u86 86),Z1628,Z1628⟩,⟨(R Z2591 u98 98),(R (R Z6728 u6 6) u54 54),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3635,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R (R Z1066 u5 5) u53 53),Z4572,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u101 Z1896 101),(R Z5434 u86 86),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2738 101),(R (R Z6953 u6 6) u46 46),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z554 91),Z4054,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4911 u78 78),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2228,(R Z5721 u120 120),Z2228,Z2228⟩,⟨(R u121 Z2976 121),Z7175,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z744,Z4210,Z744,Z744⟩,⟨Z1455,(R Z5102 u78 78),Z1455,Z1455⟩,⟨(R (R Z2403 u39 39) u45 45),(R (R (R Z6072 u6 6) u40 40) u104 104),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R u126 Z3210 126),(R (R Z7403 u40 40) u104 104),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3470,(R (R (R Z7797 u40 40) u46 46) u104 104),(R u65 Z63 65)⟩,⟨(R Z935 u86 86),Z4448,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1655,(R Z5303 u120 120),Z1655,Z1655⟩,⟨Z2642,(R (R Z6810 u40 40) u104 104),Z2642,Z2642⟩⟩,⟨⟨(R u72 Z400 72),Z3724,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1161,Z4610,Z1161,Z1161⟩,⟨(R u121 Z2093 121),(R Z5500 u86 86),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2847,(R (R (R Z7001 u6 6) u40 40) u104 104),Z2847,Z2847⟩⟩,⟨⟨Z592,Z4094,Z592,Z592⟩,⟨Z1350,Z4990,Z1350,Z1350⟩,⟨Z2245,(R Z5770 u120 120),Z2245,Z2245⟩,⟨Z3069,Z7211,Z3069,Z3069⟩⟩,⟨⟨Z771,Z4252,Z771,Z771⟩,⟨Z1496,(R Z5127 u78 78),Z1496,Z1496⟩,⟨Z2428,(R (R Z6204 u40 40) u104 104),Z2428,Z2428⟩,⟨Z3262,(R (R (R Z7465 u40 40) u54 54) u104 104),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,(R (R Z7814 u40 40) u104 104),(R u65 Z127 65)⟩,⟨Z1001,Z4492,Z1001,Z1001⟩,⟨Z1796,Z5343,Z1796,Z1796⟩,⟨Z2659,(R Z6887 u6 6),Z2659,Z2659⟩⟩,⟨⟨Z459,Z3820,Z459,Z459⟩,⟨Z1188,Z4654,Z1188,Z1188⟩,⟨Z2159,Z5605,Z2159,Z2159⟩,⟨(R u57 Z2915 57),(R (R Z7025 u6 6) u46 46),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z613,(R (R Z4132 u78 78) u86 86),Z613,Z613⟩,⟨(R u91 Z1384 91),Z5039,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2264,Z5829,Z2264,Z2264⟩,⟨Z3105,(R (R Z7268 u40 40) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z796,Z4302,Z796,Z796⟩,⟨(R Z1526 u62 62),(R Z5150 u78 78),(R Z1526 u62 62),(R Z1526 u62 62)⟩,⟨Z2465,Z6480,Z2465,Z2465⟩,⟨(R u126 Z3294 126),(R (R Z7542 u40 40) u104 104),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨Z176,Z3575,Z176,Z176⟩,⟨Z1029,Z4532,Z1029,Z1029⟩,⟨(R u34 Z1832 34),Z5392,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2681,(R Z6921 u6 6),Z2681,Z2681⟩⟩,⟨⟨Z501,Z3862,Z501,Z501⟩,⟨Z1208,(R Z4696 u120 120),Z1208,Z1208⟩,⟨Z2201,(R Z5659 u120 120),Z2201,Z2201⟩,⟨(R u121 Z2940 121),(R Z7115 u54 54),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z668 u78 78),(R Z4164 u78 78),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u27 Z1401 27),(R Z5076 u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2313 101),Z5966,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u126 Z3194 126),(R (R Z7324 u40 40) u104 104),(R u126 Z3194 126),(R u126 Z3194 126)⟩⟩,⟨⟨(R Z826 u78 78),(R Z4348 u86 86),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u91 Z1584 91),(R (R Z5179 u78 78) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2529 121),(R (R (R Z6617 u40 40) u54 54) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3339,(R (R Z7610 u40 40) u104 104),Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33066 ok33066)
