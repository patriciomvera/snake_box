import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s35266 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506467) (lf 7305604288900155785236) (lf 57349)) (node (lf 53328528777241) (lf 1080989264559079524) (lf 53328528777241) (lf 53328528777241)) (node (lf 16845856923) (lf 8265105209906579554348) (lf 16845856923) (lf 16845856923)) (node (lf 15369781412) (lf 6174572595) (lf 15369781412) (lf 15369781412))) (node (node (lf 110512261243017) (lf 3391829) (lf 8781442897289941483546) (lf 110512261243017)) (node (lf 6912598055) (lf 8412426952121298173980) (lf 6912598055) (lf 6912598055)) (node (lf 12953460897) (lf 9150485886046581620800) (lf 12953460897) (lf 12953460897)) (node (lf 1657395039200722992) (lf 6493893499862860808200) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 86321931657363) (lf 3449251) (lf 792723700545093668) (lf 86321931657363)) (node (lf 11879702671) (lf 8855446047466539712540) (lf 11879702671) (lf 11879702671)) (node (lf 14430134419) (lf 666607519627640840) (lf 14430134419) (lf 14430134419)) (node (lf 17249018101) (lf 140746616209416) (lf 17249018101) (lf 17249018101))) (node (node (lf 102815008792731) (lf 1144001176435408926) (lf 15972810820) (lf 102815008792731)) (node (lf 11363716797751741530132) (lf 8855301938875533361192) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725987057749) (lf 891794098066341908) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926084087873) (lf 130849266434060) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 89070240841860) (lf 3244337) (lf 90169885884436) (lf 89070240841860)) (node (lf 8264866511433774596240) (lf 7084261376612771282968) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 16980123805) (lf 9150666019036560490540) (lf 16980123805) (lf 16980123805)) (node (lf 7315742819) (lf 13289021510) (lf 7315742819) (lf 7315742819))) (node (node (lf 9961448981879698046982) (lf 3211615) (lf 1153006175592874010) (lf 9961448981879698046982)) (node (lf 31338833158153) (lf 6420241642551826022428) (lf 31338833158153) (lf 31338833158153)) (node (lf 56630687899719) (lf 9298276011418640646208) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007267) (lf 6493947543058389352456) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 3309953) (lf 11006607396) (lf 1237015)) (node (lf 26941189365801) (lf 7084306415907579953182) (lf 26941189365801) (lf 26941189365801)) (node (lf 134154714497172) (lf 1112511162878771208) (lf 134154714497172) (lf 134154714497172)) (node (lf 70926889492573) (lf 1153002877057400844) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 51129237020685) (lf 1008900884195442732) (lf 1071965570348187718) (lf 51129237020685)) (node (lf 93696104730989123072213014) (lf 9150593959243499175976) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105785658228184424664186958) (lf 1071955127940530202) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9482761497348356702400) (lf 8191020979543525720078) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1105927) (lf 3391803) (lf 108861583835156) (lf 1105927)) (node (lf 29139809902627) (lf 8855211858086892765208) (lf 29139809902627) (lf 29139809902627)) (node (lf 4228341807) (lf 9298059828740921819182) (lf 4228341807) (lf 4228341807)) (node (lf 13429788191944845590572) (lf 14899634270) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731956873) (lf 3359079) (lf 792721499911225376) (lf 9731956873)) (node (lf 828755251310133384) (lf 7895990175650529263644) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1646791) (lf 9298276015816687157320) (lf 1646791) (lf 1646791)) (node (lf 8121131109) (lf 738665111853760520) (lf 8121131109) (lf 8121131109))) (node (node (lf 1253401) (lf 900803498022076440) (lf 1071953475719954480) (lf 1253401)) (node (lf 132503030849709) (lf 7379562407478526738462) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101255833) (lf 16576446476) (lf 15101255833) (lf 15101255833)) (node (lf 141304358985967) (lf 87968178241548) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 86441664369572614550798358) (lf 1026922979286351930) (lf 1071978764487721054) (lf 86441664369572614550798358)) (node (lf 4362543157) (lf 8264925065921484406828) (lf 4362543157) (lf 4362543157)) (node (lf 1585337444088922204) (lf 10738393120) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3195149) (lf 9445453619753585475598) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 9445804903823055896596) (lf 13356032135)) (node (lf 95119098552453) (lf 9371846792941266337816) (lf 95119098552453) (lf 95119098552453)) (node (lf 9371810785588751483038) (lf 8855446060660679245876) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 110621361578709332299202606) (lf 130849870561388) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 82814444134824463330082835) (lf 3342703) (lf 8781541979780278698016) (lf 82814444134824463330082835)) (node (lf 11879686309) (lf 8855301932278463594524) (lf 11879686309) (lf 11879686309)) (node (lf 1843401) (lf 9371981940512506298464) (lf 1843401) (lf 1843401)) (node (lf 16443547861) (lf 1071931485487398920) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715094446217) (lf 1008892088102420508) (lf 108857825738820) (lf 101715094446217)) (node (lf 8855234388183685070992) (lf 7379472340983537303592) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1117015867253129368) (lf 78069889392654) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70927023841345) (lf 1153018270220419084) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 122606218043535) (lf 1008922874427998292) (lf 122606218043535) (lf 122606218043535)) (node (lf 12416524441) (lf 7379562415175108132908) (lf 12416524441) (lf 12416524441)) (node (lf 6778806307) (lf 11006828580) (lf 6778806307) (lf 6778806307)) (node (lf 3408153) (lf 1071934784022282254) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 6493974571253223391252) (lf 155655)) (node (lf 10625756950164884652056) (lf 1135039057157390448) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 16980123835) (lf 9371909854331165917228) (lf 16980123835) (lf 16980123835)) (node (lf 13208400242012121219142) (lf 122053777408068) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7379454317793297612932) (lf 3408215) (lf 10335322138) (lf 7379454317793297612932)) (node (lf 15503532199) (lf 6420223628153316507676) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695649) (lf 9298113881832055013440) (lf 141300197695649) (lf 141300197695649)) (node (lf 17248952497) (lf 5903624711100845686792) (lf 17248952497) (lf 17248952497))) (node (node (lf 99516339658901) (lf 3375485) (lf 8781442902787499622436) (lf 99516339658901)) (node (lf 105015240155279) (lf 8855464061865049227292) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132995624981) (lf 1112479277041090568) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 78071499702284) (lf 2056315) (lf 2056315))) (node (node (lf 102265051635858) (lf 963862688898400296) (lf 1153052355081388100) (lf 102265051635858)) (node (lf 12416622741) (lf 8855337967672552390696) (lf 12416622741) (lf 12416622741)) (node (lf 12839492374438441861204) (lf 9933086740) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304358969585) (lf 1153043558988234764) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 792714904452071444) (lf 2483101701)) (node (lf 8265006124671490523280) (lf 9150296712871999160344) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 16979959965) (lf 9372062976718496792620) (lf 16979959965) (lf 16979959965)) (node (lf 13355992209000642732130) (lf 1153030364848906310) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 81605370723245044522893318) (lf 3342687) (lf 10335649818) (lf 81605370723245044522893318)) (node (lf 10920724715757726105608) (lf 7895981168451274506268) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 98531217821732469624815622) (lf 9371909869724328706120) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023651) (lf 84671522357256) (lf 2023651) (lf 2023651))) (node (node (lf 2080563219) (lf 1116978477548142603) (lf 122056797306916) (lf 2080563219)) (node (lf 62125695688745) (lf 7379472335485979164702) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104422856248573974) (lf 16577003528) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 14020102025499227553884) (lf 84666958954508) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10805813397) (lf 1135001673762045996) (lf 122053039210588) (lf 10805813397)) (node (lf 1515671) (lf 9298185926231953539112) (lf 1515671) (lf 1515671)) (node (lf 140202833862815) (lf 1112479278651703328) (lf 140202833862815) (lf 140202833862815)) (node (lf 3252619) (lf 9445399576558056931342) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 9932865556) (lf 4764803079)) (node (lf 24741763391493) (lf 8855220865286147522584) (lf 24741763391493) (lf 24741763391493)) (node (lf 8523341871) (lf 9150593962542034059310) (lf 8523341871) (lf 8523341871)) (node (lf 62129856929839) (lf 884787) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 97317584773257) (lf 3506535) (lf 792721502595579936) (lf 97317584773257)) (node (lf 102266259734690) (lf 9150368772665060474908) (lf 102266259734690) (lf 102266259734690)) (node (lf 647235) (lf 8855446078252865290324) (lf 647235) (lf 647235)) (node (lf 8389566549) (lf 8781388844198808289288) (lf 8389566549) (lf 8389566549))) (node (node (lf 31338296188949) (lf 1134990678645768216) (lf 999895880608481328) (lf 31338296188949)) (node (lf 106114751783057) (lf 8855337962174994251806) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711950549) (lf 1466380) (lf 16711950549) (lf 16711950549)) (node (lf 141304358756543) (lf 90164517175308) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 105014166282395) (lf 1008911879311720512) (lf 140753461313646) (lf 105014166282395)) (node (lf 4362543145) (lf 9297942734051098345516) (lf 4362543145) (lf 4362543145)) (node (lf 17248821471) (lf 1071955128343183392) (lf 17248821471) (lf 17248821471)) (node (lf 3326221) (lf 90169483231246) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40134926082057) (lf 3375433) (lf 720660610022637594) (lf 40134926082057)) (node (lf 125905692565637) (lf 9371954879332323426328) (lf 125905692565637) (lf 125905692565637)) (node (lf 70922862469153) (lf 8265042167208377647162) (lf 70922862469153) (lf 70922862469153)) (node (lf 140203773452463) (lf 693629111150673928) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 87968178733088) (lf 7748434236364146507923)) (node (lf 1433647) (lf 8855337961075482624028) (lf 1433647) (lf 1433647)) (node (lf 1843345) (lf 9298276029010826690656) (lf 1843345) (lf 1843345)) (node (lf 1040503) (lf 108860778528776) (lf 1040503) (lf 1040503))) (node (node (lf 10805780617) (lf 1116978479159509020) (lf 1071965570347876420) (lf 10805780617)) (node (lf 1466419) (lf 8855211866882985787432) (lf 1466419) (lf 1466419)) (node (lf 8255152219) (lf 12013649934) (lf 8255152219) (lf 8255152219)) (node (lf 70927023743073) (lf 557068) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 8191210140627843104918) (lf 1135023663994601556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1531963) (lf 9150449846254446313516) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 1153057305299779620) (lf 15504007331) (lf 15504007331)) (node (lf 3277083) (lf 891790798793261070) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548883) (lf 3457321) (lf 8191075026037589147668) (lf 548883)) (node (lf 88521357631641) (lf 1144052853481914492) (lf 88521357631641) (lf 88521357631641)) (node (lf 12550774941) (lf 9298167914032467279916) (lf 12550774941) (lf 12550774941)) (node (lf 131407143526599) (lf 974916) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 122891) (lf 3539287) (lf 108861986488346) (lf 122891)) (node (lf 15503581351) (lf 7822176177757792567324) (lf 15503581351) (lf 15503581351)) (node (lf 581699) (lf 9150593972437638709312) (lf 581699) (lf 581699)) (node (lf 1007715) (lf 7305577260705321746440) (lf 1007715) (lf 1007715))) (node (node (lf 117108525670533) (lf 3506557) (lf 90167201792036) (lf 117108525670533)) (node (lf 16040452263) (lf 9150666010240467468316) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045589) (lf 74774777200648) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615675) (lf 738671705165299724) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143888236557) (lf 1116985076229275688) (lf 1071965570348056646) (lf 18143888236557)) (node (lf 16443154581) (lf 8265096200508301541416) (lf 16443154581) (lf 16443154581)) (node (lf 12839492374438441811996) (lf 720660606197432346) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224751809) (lf 130849266565132) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4630618117) (lf 3522869) (lf 8781442893991406600212) (lf 4630618117)) (node (lf 10699552943005363372067) (lf 6862945483724127797272) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1135012671697289372) (lf 8855247898978539700270) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 68726792478765) (lf 974940) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96217938911367) (lf 3490145) (lf 1153006175593005082) (lf 96217938911367)) (node (lf 97318121824393) (lf 9150359765465805717532) (lf 97318121824393) (lf 97318121824393)) (node (lf 117661167575174) (lf 9298167929425630068808) (lf 117661167575174) (lf 117661167575174)) (node (lf 2056403) (lf 720650711733633032) (lf 2056403) (lf 2056403))) (node (node (lf 10268893319) (lf 1144024264971190283) (lf 140748495257636) (lf 10268893319)) (node (lf 62126769446957) (lf 8855211861385427648542) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967038103) (lf 1153057303420731400) (lf 14967038103) (lf 14967038103)) (node (lf 17249050869) (lf 10334978060) (lf 17249050869) (lf 17249050869))) (node (node (lf 52229017165851) (lf 963865987433283630) (lf 15972810844) (lf 52229017165851)) (node (lf 1466519) (lf 9298239969427482083368) (lf 1466519) (lf 1466519)) (node (lf 139653010940062) (lf 87968916733984) (lf 139653010940062) (lf 139653010940062)) (node (lf 3514795) (lf 84671925010446) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 122055723565076) (lf 9597689991)) (node (lf 88253503491431971867082756) (lf 8855247886883911794712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575583) (lf 9298239972726016966702) (lf 12953575583) (lf 12953575583)) (node (lf 62129856700463) (lf 15972810803) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 792721505079378056) (lf 3195245) (lf 999887084515262496) (lf 792721505079378056)) (node (lf 12483674274) (lf 8855247889082935050268) (lf 12483674274) (lf 12483674274)) (node (lf 876635) (lf 9298185950421209350228) (lf 876635) (lf 876635)) (node (lf 7852433461) (lf 8191147077034557440008) (lf 7852433461) (lf 7852433461))) (node (node (lf 88520954929301) (lf 774704907478728732) (lf 122057602613296) (lf 88520954929301)) (node (lf 106114751766673) (lf 9150593953745941037086) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711852185) (lf 130853897093132) (lf 16711852185) (lf 16711852185)) (node (lf 9445881521099734106302) (lf 11006148620) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 105014166282383) (lf 1135012668878323776) (lf 105014166282383) (lf 105014166282383)) (node (lf 8120639529) (lf 9371756731943835041836) (lf 8120639529) (lf 8120639529)) (node (lf 141302345490593) (lf 98417297096740) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260687) (lf 7305703364793423233038) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9740205152083657170950) (lf 3162443) (lf 738675008532152346) (lf 9740205152083657170950)) (node (lf 8412490009117514285188) (lf 9298275989428408090648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575601) (lf 9150611983537613340730) (lf 12953575601) (lf 12953575601)) (node (lf 1144046262788341934) (lf 891787497707765768) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 46731190542357) (lf 3424627) (lf 8781650066171335786528) (lf 46731190542357)) (node (lf 61027123601455) (lf 8486457122796149047324) (lf 61027123601455) (lf 61027123601455)) (node (lf 16174882961) (lf 9372063014101892137072) (lf 16174882961) (lf 16174882961)) (node (lf 2089207) (lf 74774039199752) (lf 2089207) (lf 2089207))) (node (node (lf 1269787) (lf 774706006990356510) (lf 7248511044) (lf 1269787)) (node (lf 417811) (lf 7379481348182792060968) (lf 417811) (lf 417811)) (node (lf 6376087579) (lf 1071955127135223822) (lf 6376087579) (lf 6376087579)) (node (lf 70926889590881) (lf 108857825738764) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1318945) (lf 1117010364996714582) (lf 1318945) (lf 1318945)) (node (lf 11585104751532957909018) (lf 9298059827641410191404) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 59930162520101) (lf 12013928496) (lf 59930162520101) (lf 59930162520101)) (node (lf 3522847) (lf 9445732842930482954254) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 9445453623052120358932) (lf 1335429)) (node (lf 123708011454623) (lf 8264843990133075312664) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953493661) (lf 9298185928430976794668) (lf 12953493661) (lf 12953493661)) (node (lf 1108016365720846502) (lf 130853897093188) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1206988891270258698) (lf 3277149) (lf 999883785980575770) (lf 1206988891270258698)) (node (lf 22542605918217) (lf 8855193845887406506012) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953868501719538221060) (lf 9298185939426093072448) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 811059) (lf 666607518889443336) (lf 811059) (lf 811059))) (node (node (lf 7822230220957885309074) (lf 3408255) (lf 891802893421166628) (lf 7822230220957885309074)) (node (lf 131403384938639) (lf 9372062967922403770396) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308434414017740820) (lf 135798813589512) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114816699) (lf 81370034634764) (lf 17114816699) (lf 17114816699))) (node (node (lf 51129237069837) (lf 864785696119324716) (lf 8781650087062056714310) (lf 51129237069837)) (node (lf 466967) (lf 8855401018067335692328) (lf 466967) (lf 466967)) (node (lf 53332689936415) (lf 891797393312735258) (lf 53332689936415) (lf 53332689936415)) (node (lf 9482770506747171700960) (lf 5903624714399380570126) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 10000343173) (lf 3473719) (lf 81371108769812) (lf 10000343173)) (node (lf 1368227) (lf 8855193843688383250456) (lf 1368227) (lf 1368227)) (node (lf 4362592315) (lf 8412616113201252728878) (lf 4362592315) (lf 4362592315)) (node (lf 68726792429613) (lf 140746079043635) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 95668115996815) (lf 3375461) (lf 7305649331493499338784) (lf 95668115996815)) (node (lf 101716705222793) (lf 6862972507520915324956) (lf 101716705222793) (lf 101716705222793)) (node (lf 40136939708425) (lf 9371981927318366765128) (lf 40136939708425) (lf 40136939708425)) (node (lf 1728691) (lf 87970057289736) (lf 1728691) (lf 1728691))) (node (node (lf 10671546503) (lf 756688309945958424) (lf 96763197816880) (lf 10671546503)) (node (lf 11216124835161333678124) (lf 7084333437505344225310) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430150857) (lf 135800423710732) (lf 14430150857) (lf 14430150857)) (node (lf 115457138711704186634747998) (lf 792721498568917004) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 17044242358287) (lf 1008905282241953844) (lf 1153052355081388124) (lf 17044242358287)) (node (lf 1368215) (lf 9372080988917983051816) (lf 1368215) (lf 1368215)) (node (lf 70925010329693) (lf 999887084515123232) (lf 70925010329693) (lf 70925010329693)) (node (lf 3211529) (lf 720654011879129102) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 130851816718356) (lf 10134610055)) (node (lf 88255274414894044227608580) (lf 9298023787849274884120) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325179) (lf 8855337974269622157364) (lf 17114325179) (lf 17114325179)) (node (lf 110621361578709332567834702) (lf 17180917811) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 5570207763) (lf 3211631) (lf 1153009474127560736) (lf 5570207763)) (node (lf 59926672416781) (lf 9297996768450533867548) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302181903) (lf 9372081013107238862932) (lf 5302181903) (lf 5302181903)) (node (lf 16712114357) (lf 74772965261320) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893321) (lf 864776900026302492) (lf 130853695766576) (lf 10268893321)) (node (lf 132503030800529) (lf 9372080983420424912926) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711753881) (lf 693632411363393550) (lf 16711753881) (lf 16711753881)) (node (lf 2105473) (lf 999895880608120844) (lf 2105473) (lf 2105473))) (node (node (lf 122606218076311) (lf 1080973871396290632) (lf 122606218076311) (lf 122606218076311)) (node (lf 16711622837) (lf 8855274919476792344620) (lf 16711622837) (lf 16711622837)) (node (lf 17248821409) (lf 135800692637732) (lf 17248821409) (lf 17248821409)) (node (lf 3391763) (lf 78071500144654) (lf 3391763) (lf 3391763)))) (node (node (node (lf 92919001325701) (lf 3293515) (lf 792718202986954778) (lf 92919001325701)) (node (lf 1368103) (lf 6641539521041959993372) (lf 1368103) (lf 1368103)) (node (lf 141300197744801) (lf 8265042170506912530496) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129856946225) (lf 74774038544392) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 83418980732527781374738436) (lf 3252619) (lf 1071944679627259936) (lf 83418980732527781374738436)) (node (lf 91277957943850287122137102) (lf 8855401011470265925660) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5704933395) (lf 135804584968243) (lf 5704933395) (lf 5704933395)) (node (lf 1693423836756623476) (lf 8781650052977196253192) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 85232590957989897477251082) (lf 1026907586123563038) (lf 122053039210564) (lf 85232590957989897477251082)) (node (lf 1466515) (lf 8264952085320225423400) (lf 1466515) (lf 1466515)) (node (lf 68725987057755) (lf 81368424275988) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889394241) (lf 1153030364848504844) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 35736342749209) (lf 1080987065535823968) (lf 35736342749209) (lf 35736342749209)) (node (lf 1532059) (lf 8412670155297269645356) (lf 1532059) (lf 1532059)) (node (lf 13134604257418382426148) (lf 108856349327411) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3277089) (lf 1152999578523238414) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155653) (lf 3522851) (lf 693635712649740308) (lf 155653)) (node (lf 53330676293661) (lf 1117018061578109028) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953542837) (lf 8412679162496524402732) (lf 12953542837) (lf 12953542837)) (node (lf 134155788370084) (lf 12013240388) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 6198790635083801870468) (lf 3424597) (lf 891797393312874522) (lf 6198790635083801870468)) (node (lf 11342766243) (lf 8855148809891132719132) (lf 11342766243) (lf 11342766243)) (node (lf 17248559281) (lf 9298059838636526469184) (lf 17248559281) (lf 17248559281)) (node (lf 1657395039200706608) (lf 8190993954647226564616) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 99516071190675) (lf 3473785) (lf 8191147092427720228900) (lf 99516071190675)) (node (lf 16040468655) (lf 9150593952646429409308) (lf 16040468655) (lf 16040468655)) (node (lf 117661972979858) (lf 720650710592782344) (lf 117661972979858) (lf 117661972979858)) (node (lf 16712114361) (lf 1152996279988355080) (lf 16712114361) (lf 16712114361))) (node (node (lf 837756402579759250) (lf 774711504548495400) (lf 17180917828) (lf 837756402579759250)) (node (lf 93091568007182266614972436) (lf 9298023796645367906344) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332555767837) (lf 999880487445356564) (lf 53332555767837) (lf 53332555767837)) (node (lf 116061638510497148122693696) (lf 140746079043596) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1089541) (lf 3309873) (lf 9445471637450629873684) (lf 1089541)) (node (lf 8265006124671624773784) (lf 7379409281792660979736) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12148121757) (lf 9298239971626505338924) (lf 12148121757) (lf 12148121757)) (node (lf 8255283307) (lf 108863664521286) (lf 8255283307) (lf 8255283307))) (node (node (lf 9961593097067773902854) (lf 3244383) (lf 122056126218266) (lf 9961593097067773902854)) (node (lf 31339370061833) (lf 6862963500321660567580) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217821735768226848834) (lf 9372062987713613070400) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2007251) (lf 693629113969360904) (lf 2007251) (lf 2007251))) (node (node (lf 1677910035) (lf 85771571191836) (lf 90167201988644) (lf 1677910035)) (node (lf 35737416622125) (lf 7379454321087469649950) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761367) (lf 9127223304) (lf 1761367) (lf 1761367)) (node (lf 68727329366109) (lf 720660604922314764) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88521223397525) (lf 1026915282704957484) (lf 1153030364848816198) (lf 88521223397525)) (node (lf 1515699) (lf 9298167911833444024360) (lf 1515699) (lf 1515699)) (node (lf 105784551419033653416149022) (lf 1112519960179884058) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162371) (lf 81373390077966) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3440955) (lf 891794097328144404) (lf 1006706695)) (node (lf 55528088969251) (lf 6641611576436974796824) (lf 55528088969251) (lf 55528088969251)) (node (lf 4228341791) (lf 9371846805035894243374) (lf 4228341791) (lf 4228341791)) (node (lf 13429788193594314358828) (lf 14899142750) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 97317584773263) (lf 3408231) (lf 792721501521838112) (lf 97317584773263)) (node (lf 828759099802173576) (lf 8264925057125391384604) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13490512009) (lf 9372062992111659581512) (lf 13490512009) (lf 13490512009)) (node (lf 8121131093) (lf 8191093033839028895752) (lf 8121131093) (lf 8121131093))) (node (node (lf 13745439023113) (lf 1026904287588679704) (lf 891809489417191472) (lf 13745439023113)) (node (lf 106114751783081) (lf 8265006123018195828766) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430052505) (lf 12013240332) (lf 14430052505) (lf 14430052505)) (node (lf 141304358985951) (lf 1071944679626637324) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 86441664369572614550765582) (lf 1116994971833925690) (lf 1153043558988349534) (lf 86441664369572614550765582)) (node (lf 3825639465) (lf 8412499018511429255212) (lf 3825639465) (lf 3825639465)) (node (lf 1585337444088922144) (lf 16577200160) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3244301) (lf 6493992582353198022670) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3162439) (lf 6051252716781923729434) (lf 1122313)) (node (lf 125905692598437) (lf 8855446045267516456984) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581121) (lf 9298167918430513791028) (lf 1581121) (lf 1581121)) (node (lf 140203907735783) (lf 140749501890668) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 3375473) (lf 9445624766435030515744) (lf 10134659219)) (node (lf 1450157) (lf 9150449837458353291292) (lf 1450157) (lf 1450157)) (node (lf 1974473) (lf 9150666047623862812768) (lf 1974473) (lf 1974473)) (node (lf 16443547829) (lf 1152996279988027400) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268876937) (lf 1026906486611935260) (lf 999907975236206660) (lf 10268876937)) (node (lf 8855301943827497320592) (lf 7822194198753371848744) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1117015867118911640) (lf 78073312083982) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70927023808625) (lf 108856349327372) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 122608365592719) (lf 1026937272937513044) (lf 122608365592719) (lf 122608365592719)) (node (lf 16711622825) (lf 8265006130714777223212) (lf 16711622825) (lf 16711622825)) (node (lf 6913024035) (lf 16577232932) (lf 6913024035) (lf 6913024035)) (node (lf 3490073) (lf 1152999578522910734) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 286727) (lf 3375401) (lf 720657308803399700) (lf 286727)) (node (lf 87046201075363972919820312) (lf 1144046256412147824) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12550840493) (lf 8412724198492798189612) (lf 12550840493) (lf 12550840493)) (node (lf 13208400242012121219110) (lf 135804584968260) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7379454317793767399558) (lf 3424599) (lf 84669643653146) (lf 7379454317793767399558)) (node (lf 11745419427) (lf 6862945485923151052828) (lf 11745419427) (lf 11745419427)) (node (lf 141300197630113) (lf 9371900858127027437632) (lf 141300197630113) (lf 141300197630113)) (node (lf 140753663541424) (lf 6051198663690790535176) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 117108525703317) (lf 3391869) (lf 90166128050212) (lf 117108525703317)) (node (lf 131404458762415) (lf 9298185919634883772444) (lf 131404458762415) (lf 131404458762415)) (node (lf 46734814781461) (lf 1112485874110955528) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523849851) (lf 9529573388) (lf 8523849851) (lf 8523849851))) (node (node (lf 102265185853586) (lf 1008898685172187176) (lf 999907975236386886) (lf 102265185853586)) (node (lf 101716973625493) (lf 9150485872852442087464) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839366271999406669852) (lf 81371108630548) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304358969537) (lf 884748) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 8191147083631627206676) (lf 4630585349)) (node (lf 1335331) (lf 6346436649659320827928) (lf 1335331) (lf 1335331)) (node (lf 864793395117523100) (lf 9372080991117006307372) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 68727060930667) (lf 135804584968284) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 87420906365063) (lf 3375457) (lf 130852219371546) (lf 87420906365063)) (node (lf 10920724719606218145800) (lf 8264916049926136627228) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 98531217821735768159698950) (lf 8412724213885960978504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023635) (lf 693629116653715464) (lf 2023635) (lf 2023635))) (node (node (lf 5838725143) (lf 1116978477548462108) (lf 999889284478255140) (lf 5838725143)) (node (lf 62126769446959) (lf 7822194193255813709854) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967038163) (lf 98415418376200) (lf 14967038163) (lf 14967038163)) (node (lf 14020088513050675347548) (lf 891797393312530444) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 87971467575444) (lf 1144008873016803372) (lf 1071978764487606364) (lf 87971467575444)) (node (lf 2023609) (lf 9371972902526925963304) (lf 2023609) (lf 2023609)) (node (lf 140202699579551) (lf 792721498770374688) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260675) (lf 6493947546356924235790) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543626759) (lf 3375425) (lf 81371108966420) (lf 1543626759)) (node (lf 55528357437477) (lf 9150368770466037219352) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341855) (lf 9371954891426951331886) (lf 8523341855) (lf 8523341855)) (node (lf 69826572574823) (lf 1466476) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10805715081) (lf 3539303) (lf 8781442900588476366880) (lf 10805715081)) (node (lf 11678351522) (lf 9297942725255005323292) (lf 11678351522) (lf 11678351522)) (node (lf 745551) (lf 9150593983432754987092) (lf 745551) (lf 745551)) (node (lf 8389566517) (lf 792708305771692040) (lf 8389566517) (lf 8389566517))) (node (node (lf 31338296188937) (lf 1143997877900525592) (lf 11811913776) (lf 31338296188937)) (node (lf 132504104607919) (lf 9371846796239801221150) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101239449) (lf 2023436) (lf 15101239449) (lf 15101239449)) (node (lf 140204578824415) (lf 891802890870751244) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122606352326811) (lf 1026926277821235264) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362543129) (lf 8264952087519248678956) (lf 4362543129) (lf 4362543129)) (node (lf 15101321377) (lf 1071944680231256096) (lf 15101321377) (lf 15101321377)) (node (lf 3162383) (lf 738668411462385678) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740061028098481635332) (lf 3408201) (lf 6493992588950267789338) (lf 9740061028098481635332)) (node (lf 125906229436549) (lf 9150666008041444212760) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806208975238511067168) (lf 8855337977568157040698) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 139654084813030) (lf 720650709317550088) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 1220629) (lf 3539313) (lf 1071944679627128864) (lf 1220629)) (node (lf 26941189316623) (lf 9371846795140289593372) (lf 26941189316623) (lf 26941189316623)) (node (lf 1974417) (lf 9372063005305799114848) (lf 1974417) (lf 1974417)) (node (lf 974951) (lf 891787500258377736) (lf 974951) (lf 974951))) (node (node (lf 12416458905) (lf 1134992877669023772) (lf 1153030364848504900) (lf 12416458905)) (node (lf 434227) (lf 9150359772062875484200) (lf 434227) (lf 434227)) (node (lf 6241869851) (lf 9530433550) (lf 6241869851) (lf 6241869851)) (node (lf 70927023743041) (lf 7248314380) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 8191210140627843104910) (lf 1144030863249358932) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 67624193450011) (lf 9371810775139363586092) (lf 67624193450011) (lf 67624193450011)) (node (lf 126459139874978) (lf 135801497944112) (lf 126459139874978) (lf 126459139874978)) (node (lf 3326235) (lf 999877188910809102) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 87970862596116) (lf 77978150488493595035746308)) (node (lf 88521357631633) (lf 5829873772398985314328) (lf 88521357631633) (lf 88521357631633)) (node (lf 16980074669) (lf 9371954890327439704108) (lf 16980074669) (lf 16980074669)) (node (lf 127008828350631) (lf 2023492) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 221195) (lf 3178845) (lf 891797395863027738) (lf 221195)) (node (lf 15503515783) (lf 7895963154052764991516) (lf 15503515783) (lf 15503515783)) (node (lf 680003) (lf 9298167925027583557696) (lf 680003) (lf 680003)) (node (lf 1007699) (lf 666607517815701512) (lf 1007699) (lf 1007699))) (node (node (lf 117110136348821) (lf 3539325) (lf 1153011673150816292) (lf 117110136348821)) (node (lf 12819226767) (lf 9298239962830412316700) (lf 12819226767) (lf 12819226767)) (node (lf 64327135043605) (lf 891787500996575240) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523833403) (lf 792714901499052044) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129505521691) (lf 1134999474738790440) (lf 1153030364848685126) (lf 51129505521691)) (node (lf 9002839869819446395028) (lf 8412670153098246389800) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826911) (lf 792718200235491354) (lf 1826911) (lf 1826911)) (node (lf 141303956250817) (lf 140746079174668) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 891794094777991188) (lf 2483200005)) (node (lf 11208532131) (lf 7084306412609045069848) (lf 11208532131) (lf 11208532131)) (node (lf 1135009372759752860) (lf 7379562416274619760686) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 68727060930661) (lf 2023516) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 783713206245908614) (lf 3514795) (lf 9445804907121590779930) (lf 783713206245908614)) (node (lf 101716705222821) (lf 9297933718055750565916) (lf 101716705222821) (lf 101716705222821)) (node (lf 126457260597382) (lf 9371954905720602493000) (lf 126457260597382) (lf 126457260597382)) (node (lf 2056371) (lf 7305631303900850290696) (lf 2056371) (lf 2056371))) (node (node (lf 14429659287) (lf 1144024264971190339) (lf 1071946878650515492) (lf 14429659287)) (node (lf 62126769446953) (lf 9150359766565317345310) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430036119) (lf 98416222961676) (lf 14430036119) (lf 14430036119)) (node (lf 140754468946164) (lf 84669643309068) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 18144022421519) (lf 1008901983707070510) (lf 17180917852) (lf 18144022421519)) (node (lf 1564839) (lf 9372026945722454507560) (lf 1564839) (lf 1564839)) (node (lf 1144037465621446814) (lf 891800691847618592) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3547567) (lf 6051252710184853962766) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 999880488385232916) (lf 10134560903)) (node (lf 88255274414894044227608610) (lf 7379562404179991855128) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114341567) (lf 7379562419573154644020) (lf 17114341567) (lf 17114341567)) (node (lf 61030076833839) (lf 15973376110) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1204243) (lf 3244397) (lf 10737975328) (lf 1204243)) (node (lf 1417261) (lf 7822257242551085383708) (lf 1417261) (lf 1417261)) (node (lf 12175328519692063621130) (lf 9298239993616737894484) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16980582645) (lf 96766150443016) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893333) (lf 783712106733486108) (lf 999895881548021808) (lf 10268893333)) (node (lf 132503030833297) (lf 9298185920734395400222) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711950537) (lf 140749501890572) (lf 16711950537) (lf 16711950537)) (node (lf 9445881521099733975230) (lf 90167201529868) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122606352326799) (lf 1144019868133081152) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953526453) (lf 7822257251347178405932) (lf 12953526453) (lf 12953526453)) (node (lf 2105569) (lf 891802890870874148) (lf 2105569) (lf 2105569)) (node (lf 3293455) (lf 8191147080333092323342) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205152083657170948) (lf 3195211) (lf 9445471640749164757018) (lf 9740205152083657170948)) (node (lf 8412526037914533249156) (lf 9372080980121890029592) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575585) (lf 9298185936127558189114) (lf 12953575585) (lf 12953575585)) (node (lf 139654017630382) (lf 74772964802568) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46732801155093) (lf 3473779) (lf 10738303008) (lf 46732801155093)) (node (lf 61026184060943) (lf 8855392004271011168284) (lf 61026184060943) (lf 61026184060943)) (node (lf 16175079569) (lf 9372081028500401651824) (lf 16175079569) (lf 16175079569)) (node (lf 2023655) (lf 1071931485487595528) (lf 2023655) (lf 2023655))) (node (node (lf 32437673631771) (lf 864777999537930270) (lf 130849266434116) (lf 32437673631771)) (node (lf 1482931) (lf 8264925063722461151272) (lf 1482931) (lf 1482931)) (node (lf 6107586587) (lf 720657307662549012) (lf 6107586587) (lf 6107586587)) (node (lf 70926889590849) (lf 13288128524) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 18144022470681) (lf 1135024763506229334) (lf 18144022470681) (lf 18144022470681)) (node (lf 1414197357163462682) (lf 9371846803936382615596) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 55531981545509) (lf 11812134960) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178785) (lf 9530343438) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204359) (lf 3522863) (lf 6493992585651732906004) (lf 1204359)) (node (lf 106113677861009) (lf 8855139800492854706200) (lf 106113677861009) (lf 106113677861009)) (node (lf 16980123829) (lf 9371972904725949218860) (lf 16980123829) (lf 16980123829)) (node (lf 1108012517094375590) (lf 140746079264836) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 9887652997285959254020) (lf 3293533) (lf 10335518746) (lf 9887652997285959254020)) (node (lf 26940786663433) (lf 9150341751067296202780) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940559313576148996) (lf 9150666030031676768320) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 111830139851395718072385586) (lf 8781316786604770230280) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230218758660702340) (lf 3441023) (lf 8781541981979301953572) (lf 7822230218758660702340)) (node (lf 131404458745999) (lf 9372080982320913285148) (lf 131404458745999) (lf 131404458745999)) (node (lf 12544308438262509764628) (lf 999873890375589896) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139654890217658) (lf 999880487445102604) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 18143888187405) (lf 900814493138354220) (lf 13288439878) (lf 18143888187405)) (node (lf 417831) (lf 8412724196293774934056) (lf 417831) (lf 417831)) (node (lf 69825498701855) (lf 135800021549082) (lf 69825498701855) (lf 69825498701855)) (node (lf 9482770506747171569856) (lf 6051198666989325418510) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 11074084997) (lf 3506487) (lf 1071938082557165588) (lf 11074084997)) (node (lf 15235080355) (lf 6420241640352802766872) (lf 15235080355) (lf 15235080355)) (node (lf 4362592303) (lf 8486403089496225153070) (lf 4362592303) (lf 4362592303)) (node (lf 13429788193594314408036) (lf 140746079264860) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 95668115988614) (lf 3391845) (lf 738678305993293856) (lf 95668115988614)) (node (lf 6789194545579406164104) (lf 7084333436405832597532) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 180324806475844) (lf 9150666034429723279432) (lf 180324806475844) (lf 180324806475844)) (node (lf 9224480056518695862450) (lf 720650714417987592) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429708439) (lf 774702708455473176) (lf 999895880608284720) (lf 14429708439)) (node (lf 11216124835161333678120) (lf 8855220868584682405918) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16711868629) (lf 135800692178956) (lf 16711868629) (lf 16711868629)) (node (lf 115457138711704186634747966) (lf 87965493886988) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 34636696870927) (lf 900822189719748666) (lf 14899052638) (lf 34636696870927)) (node (lf 2023591) (lf 6641611587432091074604) (lf 2023591) (lf 2023591)) (node (lf 53332690051105) (lf 1112511164489383968) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227913) (lf 87970459942926) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 140747421515796) (lf 11208351879)) (node (lf 95119098552483) (lf 9371810764144247308312) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819226783) (lf 9371846808334429126708) (lf 12819226783) (lf 12819226783)) (node (lf 110621361578709332567834670) (lf 17181335680) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1812127763) (lf 3260783) (lf 891800693324169248) (lf 1812127763)) (node (lf 59926403915789) (lf 9371783744745506291740) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449862223) (lf 8855464099248444571744) (lf 7449862223) (lf 7449862223)) (node (lf 16980549861) (lf 999873890375729160) (lf 16980549861) (lf 16980549861))) (node (node (lf 88520954912905) (lf 900805697045331996) (lf 140749300564016) (lf 88520954912905)) (node (lf 132504104607889) (lf 6420241649148895789096) (lf 132504104607889) (lf 132504104607889)) (node (lf 1117015867253227720) (lf 720654013691068430) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70927023841401) (lf 11811553292) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 105014032031887) (lf 1117002668415320136) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953526441) (lf 9150422824656682041388) (lf 12953526441) (lf 12953526441)) (node (lf 1859683) (lf 999889283538378788) (lf 1859683) (lf 1859683)) (node (lf 3227925) (lf 999877188910612494) (lf 3227925) (lf 3227925)))) (node (node (node (lf 110511187370117) (lf 3342667) (lf 8191147086930162090010) (lf 110511187370117)) (node (lf 3154452519) (lf 7084261378811794538524) (lf 3154452519) (lf 3154452519)) (node (lf 12953526449) (lf 8412616123096857378880) (lf 12953526449) (lf 12953526449)) (node (lf 70926084202545) (lf 1152996279987568648) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 83418980840616371656237074) (lf 3375481) (lf 1153009474127888416) (lf 83418980840616371656237074)) (node (lf 11142328850567594819598) (lf 9298122869240100470812) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102157552558725185994768402) (lf 2023475) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872528070710259515448) (lf 9445732839631948070920) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85232590957988797898440714) (lf 1080950781652107294) (lf 1071978764487606340) (lf 85232590957988797898440714)) (node (lf 1482805) (lf 7379535391378320605224) (lf 1482805) (lf 1482805)) (node (lf 68725718605909) (lf 98416223354900) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926621089889) (lf 122052099670028) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 53328528793625) (lf 1117015862554853472) (lf 53328528793625) (lf 53328528793625)) (node (lf 2056379) (lf 9150539918246993887276) (lf 2056379) (lf 2056379)) (node (lf 13134604253569890156580) (lf 108863664209988) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3326241) (lf 5903651739295679725588) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 84672327663636) (lf 286725)) (node (lf 53330676293657) (lf 1135032460087623780) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953542829) (lf 9150548925446248644652) (lf 12953542829) (lf 12953542829)) (node (lf 16376438948) (lf 7986708548) (lf 16376438948) (lf 16376438948))) (node (node (lf 7379382255801213173892) (lf 3490133) (lf 84668569911322) (lf 7379382255801213173892)) (node (lf 11745435815) (lf 9297870667660967264284) (lf 11745435815) (lf 11745435815)) (node (lf 17248559265) (lf 9371846814931498893376) (lf 17248559265) (lf 17248559265)) (node (lf 17248952559) (lf 78074452492296) (lf 17248952559) (lf 17248952559))) (node (node (lf 117108525670547) (lf 3187075) (lf 96768029491236) (lf 117108525670547)) (node (lf 97318524477583) (lf 9298167905236374257692) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 720650715156185096) (lf 1744981) (lf 1744981)) (node (lf 17249018041) (lf 9445804897225986129928) (lf 17249018041) (lf 17249018041))) (node (node (lf 86871888846994) (lf 783718703803252776) (lf 130849266565188) (lf 86871888846994)) (node (lf 11363716796102272647188) (lf 9371810772940340330536) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 68725987057693) (lf 9932529684) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304359002361) (lf 14898937868) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 872488965) (lf 3326257) (lf 792714902841458708) (lf 872488965)) (node (lf 8265006124671624773776) (lf 8264852997332330070040) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 16980025517) (lf 9372026947921477763116) (lf 16980025517) (lf 16980025517)) (node (lf 7449960547) (lf 135802974470214) (lf 7449960547) (lf 7449960547))) (node (node (lf 9961593105863866925062) (lf 3277151) (lf 999883786920116250) (lf 9961593105863866925062)) (node (lf 10920724719606218145828) (lf 7379472334386467536924) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 98530627489893313900199942) (lf 9372081002112122585152) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007219) (lf 693629115579973640) (lf 2007219) (lf 2007219))) (node (node (lf 2080579607) (lf 123154966773771) (lf 1071946878650384420) (lf 2080579607)) (node (lf 62125695688749) (lf 8264898036627138740254) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104422856248672278) (lf 12013600776) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020102025499227619436) (lf 738675003700232204) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10805813403) (lf 1080958478233501740) (lf 9445804931310846591046) (lf 10805813403)) (node (lf 1564857) (lf 9371954888128416448552) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424664121374) (lf 1153057304628690970) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195139) (lf 666610817424326670) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543577607) (lf 3473723) (lf 8781541973183208931348) (lf 1543577607)) (node (lf 55528894275619) (lf 7379481339386699038744) (lf 55528894275619) (lf 55528894275619)) (node (lf 8523341883) (lf 8486511175887282241582) (lf 8523341883) (lf 8523341883)) (node (lf 1957999) (lf 16577708126) (lf 1957999) (lf 1957999))) (node (node (lf 10805715087) (lf 3424615) (lf 8191147090228696973344) (lf 10805715087)) (node (lf 828759099802157192) (lf 8486285986010308657180) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 13490512009) (lf 9372081006510169096264) (lf 13490512009) (lf 13490512009)) (node (lf 8121131061) (lf 90169080578056) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143619768329) (lf 1080947483117223960) (lf 108863462883376) (lf 18143619768329)) (node (lf 97318524493969) (lf 8855301933377975222302) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711868569) (lf 16576643084) (lf 16711868569) (lf 16711868569)) (node (lf 141304358887647) (lf 1153009474127265804) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 86441664369572064459407374) (lf 1135009370343440442) (lf 15972810860) (lf 86441664369572064459407374)) (node (lf 3825639449) (lf 8855220876281263800364) (lf 3825639449) (lf 3825639449)) (node (lf 1585337444088905760) (lf 98417028988960) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3260685) (lf 738668410388643854) (lf 3260685) (lf 3260685)))) (node (node (node (lf 22541666164743) (lf 3211591) (lf 720660608948895770) (lf 22541666164743)) (node (lf 125906229469349) (lf 9150593950447406153752) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356162593) (lf 9371954894725486215220) (lf 35738356162593) (lf 35738356162593)) (node (lf 132507192058031) (lf 1153057310265835630) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10403094675) (lf 3441009) (lf 999887084515459104) (lf 10403094675)) (node (lf 1417381) (lf 9371810766343270563868) (lf 1417381) (lf 1417381)) (node (lf 1646737) (lf 9298240000213807661152) (lf 1646737) (lf 1646737)) (node (lf 16443416757) (lf 891787499184635912) (lf 16443416757) (lf 16443416757))) (node (node (lf 12416393365) (lf 1035913685866692636) (lf 13288128580) (lf 12416393365)) (node (lf 8855301943827497287824) (lf 8264916056523206393896) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6376104027) (lf 999877188910473230) (lf 6376104027) (lf 6376104027)) (node (lf 70927023808609) (lf 6174572556) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 7010483411371519295630) (lf 1080980468466057300) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16711622809) (lf 8412580083304722071596) (lf 16711622809) (lf 16711622809)) (node (lf 106993846205060452603936802) (lf 135800692768804) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3162395) (lf 8191246159524894654478) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548871) (lf 3408169) (lf 7305631310497920057364) (lf 548871)) (node (lf 10625756967207516225564) (lf 1135043455203901560) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12550840477) (lf 8855446056262632734764) (lf 12550840477) (lf 12550840477)) (node (lf 13208400238163494748198) (lf 557107) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 7379454317793767399556) (lf 3473751) (lf 1071941381092048922) (lf 7379454317793767399556)) (node (lf 15503515811) (lf 7084306414808068325404) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933327044768) (lf 8412724209487914467392) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1007733) (lf 6493920521460625080328) (lf 1007733) (lf 1007733))) (node (node (lf 99516071190661) (lf 3416479) (lf 999889283538518052) (lf 99516071190661)) (node (lf 131403519221903) (lf 9298194926834138529820) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327672045637) (lf 74771354509320) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615723) (lf 693635708220506124) (lf 8389615723) (lf 8389615723))) (node (node (lf 1286173) (lf 1026913083681701928) (lf 13288308806) (lf 1286173)) (node (lf 12148056213) (lf 9298059825442386935848) (lf 12148056213) (lf 12148056213)) (node (lf 12839492374438441861148) (lf 1071955127537877012) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304358904001) (lf 15972810764) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1409392645) (lf 3473717) (lf 96766955749396) (lf 1409392645)) (node (lf 2617548835) (lf 6420223625954293252120) (lf 2617548835) (lf 2617548835)) (node (lf 1135012671697354924) (lf 7379508373079091216430) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 68726792478821) (lf 753715) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 96216999387271) (lf 3408225) (lf 140747824168986) (lf 96216999387271)) (node (lf 97318121824421) (lf 8412490002516081475612) (lf 97318121824421) (lf 97318121824421)) (node (lf 127008023060679) (lf 8855446071655795523656) (lf 127008023060679) (lf 127008023060679)) (node (lf 2023603) (lf 6051252706886319079432) (lf 2023603) (lf 2023603))) (node (node (lf 10268893331) (lf 1008916274136809483) (lf 11006738468) (lf 10268893331)) (node (lf 35737416605737) (lf 7895981169550786134046) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134471) (lf 135798813720584) (lf 14430134471) (lf 14430134471)) (node (lf 14020102025498824900700) (lf 84668569567244) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1302559) (lf 864786795630952494) (lf 1153043558988234844) (lf 1302559)) (node (lf 1564851) (lf 9298194933431208296488) (lf 1564851) (lf 1564851)) (node (lf 139653010940118) (lf 87965494042656) (lf 139653010940118) (lf 139653010940118)) (node (lf 3326211) (lf 693632412504244238) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 1071938082557362196) (lf 2617368583)) (node (lf 55528894308389) (lf 9371729699350954491928) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575611) (lf 8486529190285791756334) (lf 12953575611) (lf 12953575611)) (node (lf 62129856897071) (lf 974956) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879456905) (lf 3391851) (lf 891800691847757856) (lf 11879456905)) (node (lf 12483674284) (lf 9371729701549977747484) (lf 12483674284) (lf 12483674284)) (node (lf 876623) (lf 9298167936022699835476) (lf 876623) (lf 876623)) (node (lf 7852564565) (lf 7305703361494888349704) (lf 7852564565) (lf 7852564565))) (node (node (lf 10330428900450345598996) (lf 711654512695427100) (lf 96764271755312) (lf 10330428900450345598996)) (node (lf 106114751766697) (lf 8412724190796216795166) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711852233) (lf 12013371404) (lf 16711852233) (lf 16711852233)) (node (lf 140203773386943) (lf 90166127788044) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88521357582479) (lf 1080969473349779520) (lf 88521357582479) (lf 88521357582479)) (node (lf 8120705081) (lf 8855247897879028072492) (lf 8120705081) (lf 8120705081)) (node (lf 17248821471) (lf 1112519960582537248) (lf 17248821471) (lf 17248821471)) (node (lf 3211535) (lf 8781388847497343172622) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205143286557491204) (lf 3424585) (lf 738675005847797786) (lf 9740205143286557491204)) (node (lf 6641602578041397330052) (lf 9298239960631389061144) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806492703664705568816) (lf 9371846811632964010042) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 131957436235950) (lf 738665108095467528) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 46730922074131) (lf 3359091) (lf 122056528871456) (lf 46730922074131)) (node (lf 61026184060967) (lf 8265096193911231774748) (lf 61026184060967) (lf 61026184060967)) (node (lf 16175079625) (lf 9372081019704308629600) (lf 16175079625) (lf 16175079625)) (node (lf 974935) (lf 999873890375925768) (lf 974935) (lf 974935))) (node (node (lf 12416393353) (lf 1144000076923781148) (lf 122052099670084) (lf 12416393353)) (node (lf 483379) (lf 9297933724652820332584) (lf 483379) (lf 483379)) (node (lf 6376087635) (lf 16577052686) (lf 6376087635) (lf 6376087635)) (node (lf 70927023611969) (lf 130849266237452) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8191210140627843072142) (lf 1008923973939626070) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1414164371814629402) (lf 8265042159511796252716) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1876069) (lf 999895880608145456) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 9530212366) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 720657311487754260) (lf 1106053)) (node (lf 106113677910173) (lf 6198808653873847435288) (lf 106113677910173) (lf 106113677910173)) (node (lf 16980074653) (lf 8486529189186280128556) (lf 16980074653) (lf 16980074653)) (node (lf 131407143297191) (lf 12013371460) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1206980094170578948) (lf 3195229) (lf 8781541976481743814682) (lf 1206980094170578948)) (node (lf 8486285992611741450374) (lf 8264898035527627112476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 811075) (lf 9371954901322555981888) (lf 811075) (lf 811075)) (node (lf 1007667) (lf 8191020976244990836744) (lf 1007667) (lf 1007667))) (node (node (lf 6641530511650192507012) (lf 3359103) (lf 891802892347424804) (lf 6641530511650192507012)) (node (lf 16040583343) (lf 9372026939125384740892) (lf 16040583343) (lf 16040583343)) (node (lf 12544308438262509879364) (lf 74772965122056) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114833147) (lf 81368424022028) (lf 17114833147) (lf 17114833147))) (node (node (lf 15944730714125) (lf 1144006673993547816) (lf 122059079008326) (lf 15944730714125)) (node (lf 516153) (lf 9298113868637915480104) (lf 516153) (lf 516153)) (node (lf 69825498701911) (lf 1112485875318915098) (lf 69825498701911) (lf 69825498701911)) (node (lf 141303956119745) (lf 1153052355081388044) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 81370035027988) (lf 4630683653)) (node (lf 1351843) (lf 8264898033328603856920) (lf 1351843) (lf 1351843)) (node (lf 1135012671294636188) (lf 8265006131814288850990) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 62129722662957) (lf 16576774236) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 86871083442310) (lf 3539297) (lf 6493992592248802672672) (lf 86871083442310)) (node (lf 97318121808009) (lf 9371720694350722990108) (lf 97318121808009) (lf 97318121808009)) (node (lf 126458200121478) (lf 9371972920119112007752) (lf 126458200121478) (lf 126458200121478)) (node (lf 1859795) (lf 720650713344245768) (lf 1859795) (lf 1859795))) (node (node (lf 10671546515) (lf 1144052852273938443) (lf 1153011673151143972) (lf 10671546515)) (node (lf 11215908654132681343016) (lf 9297933719155262193694) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 122609976533143) (lf 98417028366348) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089087) (lf 1153006175592333324) (lf 2089087) (lf 2089087))) (node (node (lf 34636831121423) (lf 1035923581471342638) (lf 130849266565212) (lf 34636831121423)) (node (lf 1564823) (lf 9298275998224501112872) (lf 1564823) (lf 1564823)) (node (lf 139652943757470) (lf 98417028857888) (lf 139652943757470) (lf 139652943757470)) (node (lf 3383707) (lf 6493974567954688507918) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 8781650059574266019860) (lf 11208302727)) (node (lf 88255274378863047984037892) (lf 8265006119719660945432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325103) (lf 8855301945472603127860) (lf 12819325103) (lf 12819325103)) (node (lf 69826438324271) (lf 15972884590) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1543675923) (lf 3309933) (lf 87968178536480) (lf 1543675923)) (node (lf 26941055082509) (lf 8855274910680699322396) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 9372026969911710318676) (lf 6375989319) (lf 6375989319)) (node (lf 16712114405) (lf 792708308456046600) (lf 16712114405) (lf 16712114405))) (node (node (lf 88520954929289) (lf 810733704497758236) (lf 8781650074967428808752) (lf 88520954929289)) (node (lf 106114751733905) (lf 9298194927933650157598) (lf 106114751733905) (lf 106114751733905)) (node (lf 15101141145) (lf 140754065293324) (lf 15101141145) (lf 15101141145)) (node (lf 9445881518900173848766) (lf 96761587040268) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 122608365609119) (lf 1008916277358231624) (lf 122608365609119) (lf 122608365609119)) (node (lf 12416622761) (lf 7896044227642150830124) (lf 12416622761) (lf 12416622761)) (node (lf 1843361) (lf 90166127910948) (lf 1843361) (lf 1843361)) (node (lf 3326223) (lf 96766553096206) (lf 3326223) (lf 3326223)))) (node (node (node (lf 92918464454791) (lf 3244363) (lf 792718201376342042) (lf 92918464454791)) (node (lf 8412526040113556504708) (lf 6198817663272125448220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248559295) (lf 7822320312737077985344) (lf 17248559295) (lf 17248559295)) (node (lf 1974385) (lf 999873890375270408) (lf 1974385) (lf 1974385))) (node (node (lf 46732801187861) (lf 3506547) (lf 130852622024736) (lf 46732801187861)) (node (lf 61026049777679) (lf 9150539909450900865052) (lf 61026049777679) (lf 61026049777679)) (node (lf 131956429357200) (lf 9372081032898448162936) (lf 131956429357200) (lf 131956429357200)) (node (lf 2023639) (lf 122054918258696) (lf 2023639) (lf 2023639))) (node (node (lf 85231410240267290920763402) (lf 963857191340261406) (lf 140746079043652) (lf 85231410240267290920763402)) (node (lf 1532083) (lf 8855220874082240544808) (lf 1532083) (lf 1532083)) (node (lf 8255135771) (lf 738671706172063764) (lf 8255135771) (lf 8255135771)) (node (lf 70926889525345) (lf 108858899480588) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 35736342749213) (lf 1144031962760986710) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564859) (lf 7896161321232462676012) (lf 1564859) (lf 1564859)) (node (lf 64328745918533) (lf 16577331248) (lf 64328745918533) (lf 64328745918533)) (node (lf 3211553) (lf 130851414065166) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 738671707312914452) (lf 1335431)) (node (lf 123708011454617) (lf 6198817661073102192664) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953428125) (lf 9150620983040286703660) (lf 12953428125) (lf 12953428125)) (node (lf 1108016365720617126) (lf 999907975236206643) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1171471) (lf 3342685) (lf 84669643849754) (lf 1171471)) (node (lf 31339370061861) (lf 9297915703657241051164) (lf 31339370061861) (lf 31339370061861)) (node (lf 11953940565910645915652) (lf 9298239982621621616704) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2023669) (lf 9445399573259522048008) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957683957892) (lf 3178881) (lf 9445624768634053771300) (lf 7822230220957683957892)) (node (lf 8781505959783715618958) (lf 6346436652957855711262) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916693) (lf 999897532694511624) (lf 14295916693) (lf 14295916693)) (node (lf 2072701) (lf 9932275724) (lf 2072701) (lf 2072701))) (node (node (lf 51129505521685) (lf 954857688666898476) (lf 130855172161606) (lf 51129505521685)) (node (lf 516135) (lf 8486511172588747358248) (lf 516135) (lf 516135)) (node (lf 69825364451359) (lf 999883785980239898) (lf 69825364451359) (lf 69825364451359)) (node (lf 9482770506746634698944) (lf 6493920524759159963662) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 11074183301) (lf 3522871) (lf 891794096254402580) (lf 11074183301)) (node (lf 1859747) (lf 7084324427007554584600) (lf 1859747) (lf 1859747)) (node (lf 4362592287) (lf 8855337970971087274030) (lf 4362592287) (lf 4362592287)) (node (lf 13429734148749317144620) (lf 140754065293404) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 88520417992841) (lf 3457381) (lf 90170691190816) (lf 88520417992841)) (node (lf 828759099802173604) (lf 7379481341585722294300) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1477220814650114056) (lf 9298239987019668127816) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2007157) (lf 9445453616455050592264) (lf 2007157) (lf 2007157))) (node (node (lf 14429642887) (lf 810731505474502680) (lf 11811717168) (lf 14429642887)) (node (lf 11216124835161333661736) (lf 9297942726354516951070) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14430150809) (lf 135801497583628) (lf 14430150809) (lf 14430150809)) (node (lf 115457138711704186634616894) (lf 87967104499724) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52228882915343) (lf 954865385248292922) (lf 130856782774366) (lf 52228882915343)) (node (lf 2023575) (lf 7084333445201925619756) (lf 2023575) (lf 2023575)) (node (lf 70925010329633) (lf 10737836064) (lf 70925010329633) (lf 70925010329633)) (node (lf 3326217) (lf 720654012952870926) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 1071938082557493268) (lf 13355835527)) (node (lf 125906229436579) (lf 8265042148516679974936) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325167) (lf 8412724202890844700724) (lf 17114325167) (lf 17114325167)) (node (lf 110620845065368920025317422) (lf 17180917879) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5570224147) (lf 3285391) (lf 108862389141536) (lf 5570224147)) (node (lf 1351139265060642852) (lf 7379562406379015110684) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 6375989263) (lf 9298185957018279116896) (lf 6375989263) (lf 6375989263)) (node (lf 16980549845) (lf 9127362568) (lf 16980549845) (lf 16980549845))) (node (node (lf 101715631349909) (lf 954848892573876252) (lf 1071953475720282160) (lf 101715631349909)) (node (lf 7084346957107568115856) (lf 6862963506918730334248) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1008923978503880856) (lf 738668407637180430) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70927023841393) (lf 96764271394828) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 122606218076303) (lf 1135017066924834888) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953526425) (lf 9297996777246626889772) (lf 12953526425) (lf 12953526425)) (node (lf 6913040483) (lf 11006271524) (lf 6913040483) (lf 6913040483)) (node (lf 3277077) (lf 9530015758) (lf 3277077) (lf 3277077)))) (node (node (node (lf 92919001391241) (lf 3342675) (lf 96767358402586) (lf 92919001391241)) (node (lf 6912548903) (lf 7822131141761518780444) (lf 6912548903) (lf 6912548903)) (node (lf 12953526433) (lf 8486403099391829803072) (lf 12953526433) (lf 12953526433)) (node (lf 70926084186161) (lf 5460875831733246869512) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 83418980840616371454885892) (lf 3408249) (lf 792723698934480932) (lf 83418980840616371454885892)) (node (lf 11879702695) (lf 9371909845535072895004) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 135798812934152) (lf 14430150867) (lf 14430150867)) (node (lf 1693419988264583224) (lf 9127690248) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 85232590957989897410068490) (lf 1116979578671136798) (lf 1153043558988234820) (lf 85232590957989897410068490)) (node (lf 11363446580124630417428) (lf 7379562412976084877352) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 51133398294557) (lf 81371846967316) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926621089857) (lf 753676) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 53330676293663) (lf 1135030261064368224) (lf 53330676293663) (lf 53330676293663)) (node (lf 16845856923) (lf 9298113870836938735660) (lf 16845856923) (lf 16845856923)) (node (lf 16376439010) (lf 108859637678148) (lf 16376439010) (lf 16376439010)) (node (lf 3391779) (lf 6493947549655459119124) (lf 3391779) (lf 3391779)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 6051252713483388846100) (lf 90119)) (node (lf 10625612834976808796184) (lf 1117024658647875696) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953542813) (lf 9298122878036193493036) (lf 12953542813) (lf 12953542813)) (node (lf 1892455) (lf 122052099473459) (lf 1892455) (lf 1892455))) (node (node (lf 7379454313395251101828) (lf 3359063) (lf 999883785980379162) (lf 7379454313395251101828)) (node (lf 11342766215) (lf 6346436651858344083484) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695665) (lf 8855392024062220468288) (lf 141300197695665) (lf 141300197695665)) (node (lf 16175194289) (lf 639585921125171208) (lf 16175194289) (lf 16175194289))) (node (node (lf 86321931657349) (lf 3219847) (lf 792723701618835492) (lf 86321931657349)) (node (lf 131403519221927) (lf 9371954881531346681884) (lf 131403519221927) (lf 131403519221927)) (node (lf 51132995625029) (lf 806234502379896840) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315284664) (lf 78069889089548) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 102265185861787) (lf 864783497096069160) (lf 140746079174724) (lf 102265185861787)) (node (lf 12416622757) (lf 8265042157312772997160) (lf 12416622757) (lf 12416622757)) (node (lf 68725718556701) (lf 12013699092) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304359002305) (lf 122053039210508) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1409359877) (lf 3375413) (lf 7305703368091958116372) (lf 1409359877)) (node (lf 8265006124671624741008) (lf 8855148807692109463576) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 16980025501) (lf 9298276000423524368428) (lf 16980025501) (lf 16980025501)) (node (lf 8255299691) (lf 1112519963132674118) (lf 8255299691) (lf 8255299691))) (node (node (lf 9961593105864873598986) (lf 3318163) (lf 9445732849527552720922) (lf 9961593105864873598986)) (node (lf 10920688686960707141640) (lf 7822194192156302082076) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 98531217785703672605851654) (lf 9371900862525073948744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056439) (lf 8191047997842755108872) (lf 2056439) (lf 2056439))) (node (node (lf 5838675991) (lf 123154966773827) (lf 1153011673151012900) (lf 5838675991)) (node (lf 35737416622121) (lf 8855193846986918133790) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104419007622332438) (lf 9127780360) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14020102025499227619420) (lf 792718200033984524) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10537361557) (lf 1116987275252531244) (lf 14898937948) (lf 10537361557)) (node (lf 1515687) (lf 8855464068462118993960) (lf 1515687) (lf 1515687)) (node (lf 123710025162911) (lf 738678303241830432) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227907) (lf 8781316789903305113614) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 9445624759837960749076) (lf 2617319431)) (node (lf 29140078370853) (lf 8264925054926368129048) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228243487) (lf 8855446057362144362542) (lf 4228243487) (lf 4228243487)) (node (lf 69826572574827) (lf 1071978769118249054) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11879456911) (lf 3457383) (lf 96767761055776) (lf 11879456911)) (node (lf 12550791341) (lf 8855220867485170778140) (lf 12550791341) (lf 12550791341)) (node (lf 1646729) (lf 8412724220483030745172) (lf 1646729) (lf 1646729)) (node (lf 8389566565) (lf 738665112927502344) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143619751945) (lf 1116976280136253464) (lf 8781541988576371720240) (lf 18143619751945)) (node (lf 132503030849705) (lf 8265042151815214858270) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101239497) (lf 122057803939852) (lf 15101239497) (lf 15101239497)) (node (lf 141304358887615) (lf 792723697592205324) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88521357615247) (lf 900825488254632000) (lf 17180917868) (lf 88521357615247)) (node (lf 8120639541) (lf 9150368781461153497132) (lf 8120639541) (lf 8120639541)) (node (lf 1843423) (lf 135800424333344) (lf 1843423) (lf 1843423)) (node (lf 3293453) (lf 8191093037137563779086) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40134925950983) (lf 3227975) (lf 87971265249306) (lf 40134925950983)) (node (lf 125905424130181) (lf 9298167903037351002136) (lf 125905424130181) (lf 125905424130181)) (node (lf 35737953509409) (lf 7379562422871689527354) (lf 35737953509409) (lf 35737953509409)) (node (lf 140203907735727) (lf 666607512983797768) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161191059) (lf 3457393) (lf 10738171936) (lf 14161191059)) (node (lf 11879686309) (lf 8265042150715703230492) (lf 11879686309) (lf 11879686309)) (node (lf 1974497) (lf 9372026976508780085344) (lf 1974497) (lf 1974497)) (node (lf 991351) (lf 8191246156226359771144) (lf 991351) (lf 991351))) (node (node (lf 101715631349897) (lf 1080949682140479516) (lf 108858899480644) (lf 101715631349897)) (node (lf 8855301943827363070096) (lf 8412490009113151242280) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6241869907) (lf 999877190588547086) (lf 6241869907) (lf 6241869907)) (node (lf 70927023808577) (lf 122052099473420) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8191075032088930599054) (lf 1117009265485086804) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9150449853405299277976) (lf 8855301941074556616748) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15504023779) (lf 1153011673151234084) (lf 15504023779) (lf 15504023779)) (node (lf 3195163) (lf 108861181181966) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286739) (lf 3424553) (lf 720657310414012436) (lf 286739)) (node (lf 10625756967207516209176) (lf 1144050654458658936) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 16980074677) (lf 9150593961442522431532) (lf 16980074677) (lf 16980074677)) (node (lf 13208400242012120989734) (lf 1466436) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 106507) (lf 3490135) (lf 1153006175592677402) (lf 106507)) (node (lf 11745419399) (lf 7379454319987958022172) (lf 11745419399) (lf 11745419399)) (node (lf 565315) (lf 8855446067257749012544) (lf 565315) (lf 565315)) (node (lf 958547) (lf 666607516205088776) (lf 958547) (lf 958547))) (node (node (lf 117110136316053) (lf 3441021) (lf 11006410788) (lf 117110136316053)) (node (lf 11745419407) (lf 9371981903129110954012) (lf 11745419407) (lf 11745419407)) (node (lf 51132995510293) (lf 98415418048520) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615707) (lf 720657306387382284) (lf 8389615707) (lf 8389615707))) (node (node (lf 18143888236565) (lf 1080956279210246184) (lf 108858899660870) (lf 18143888236565)) (node (lf 16443154597) (lf 9371846801737359360040) (lf 16443154597) (lf 16443154597)) (node (lf 12839492372788973043740) (lf 1153057304226037780) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224751857) (lf 17180917772) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 2483134469) (lf 3506485) (lf 792714905525813268) (lf 2483134469)) (node (lf 6644080675) (lf 6641584554839210524696) (lf 6644080675) (lf 6644080675)) (node (lf 1135012671697354908) (lf 8264952088618760306734) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 59930565189677) (lf 1466460) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 96217938927759) (lf 3440993) (lf 1071941381092376602) (lf 96217938927759)) (node (lf 92919941079177) (lf 8855211860285916020764) (lf 92919941079177) (lf 92919941079177)) (node (lf 126458200129735) (lf 9150593976835685220424) (lf 126458200129735) (lf 126458200129735)) (node (lf 2056419) (lf 6493974564656153624584) (lf 2056419) (lf 2056419))) (node (node (lf 10671562903) (lf 1008916274136809539) (lf 130852890460196) (lf 10671562903)) (node (lf 62125695672361) (lf 8264916051025648255006) (lf 62125695672361) (lf 62125695672361)) (node (lf 14967038151) (lf 1071955126732570632) (lf 14967038151) (lf 14967038151)) (node (lf 17249050875) (lf 999883785980035084) (lf 17249050875) (lf 17249050875))) (node (node (lf 18144022454287) (lf 900815592649981998) (lf 884828) (lf 18144022454287)) (node (lf 1466535) (lf 9150666016837537234984) (lf 1466535) (lf 1466535)) (node (lf 123160269340830) (lf 98417028661280) (lf 123160269340830) (lf 123160269340830)) (node (lf 3449251) (lf 8191048001141289992206) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764852231) (lf 3440961) (lf 1153002877057990676) (lf 4764852231)) (node (lf 55528894341157) (lf 8264952076524132401176) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575599) (lf 9150666020136072118318) (lf 12953575599) (lf 12953575599)) (node (lf 69826572574767) (lf 2023532) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11879587985) (lf 3178861) (lf 87967104794656) (lf 11879587985)) (node (lf 12483657890) (lf 8264952078723155656732) (lf 12483657890) (lf 12483657890)) (node (lf 647179) (lf 8855464092651374805076) (lf 647179) (lf 647179)) (node (lf 7852564533) (lf 792708307382304776) (lf 7852564533) (lf 7852564533))) (node (node (lf 10330428896601853558792) (lf 756690508969213980) (lf 1071953475720151088) (lf 10330428896601853558792)) (node (lf 132503030833321) (lf 8855446048566051340318) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295834777) (lf 16576774156) (lf 14295834777) (lf 14295834777)) (node (lf 9445881521099734106334) (lf 999889283538255884) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122606352326807) (lf 1116998270368809024) (lf 122606352326807) (lf 122606352326807)) (node (lf 3825541145) (lf 9150395803058917769260) (lf 3825541145) (lf 3825541145)) (node (lf 15101321377) (lf 1153057305031344160) (lf 15101321377) (lf 15101321377)) (node (lf 3244303) (lf 792711604306575374) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205152082650513412) (lf 3457353) (lf 90170288537626) (lf 9740205152082650513412)) (node (lf 8412526040113757855906) (lf 9372026936926361485336) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806492703664705568800) (lf 8412724206189379584058) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 139654084812974) (lf 792708304429219848) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 29139004497941) (lf 3391859) (lf 999887085454999584) (lf 29139004497941)) (node (lf 34637904994319) (lf 8412670146501176623132) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101141137) (lf 9298276037806919712880) (lf 15101141137) (lf 15101141137)) (node (lf 2040055) (lf 9127559176) (lf 2040055) (lf 2040055))) (node (node (lf 6789122479188201341064) (lf 756691608480841758) (lf 753732) (lf 6789122479188201341064)) (node (lf 417827) (lf 9371720700947792756776) (lf 417827) (lf 417827)) (node (lf 8255168603) (lf 98415821029390) (lf 8255168603) (lf 8255168603)) (node (lf 70926889590897) (lf 140746078846988) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 8191210140077751713934) (lf 1026938372449140822) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1414197357364863026) (lf 8855337969871575646252) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 59930162520133) (lf 11811577904) (lf 59930162520133) (lf 59930162520133)) (node (lf 3440927) (lf 122055320911886) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3440943) (lf 8781370836397368541204) (lf 1204357)) (node (lf 106113677910169) (lf 7084252369413516525592) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953493677) (lf 9150611975841031946284) (lf 12953493677) (lf 12953493677)) (node (lf 1108016365720846534) (lf 16576774212) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1206988890263601156) (lf 3244381) (lf 9445624763136495632410) (lf 1206988890263601156)) (node (lf 1384489) (lf 8412471988117571960860) (lf 1384489) (lf 1384489)) (node (lf 55531042054213) (lf 8855464081656258527296) (lf 55531042054213) (lf 55531042054213)) (node (lf 811091) (lf 81372987424776) (lf 811091) (lf 811091))) (node (node (lf 7822122132367603810436) (lf 3383707) (lf 108862657576996) (lf 7822122132367603810436)) (node (lf 16040452239) (lf 9298275991627431346204) (lf 16040452239) (lf 16040452239)) (node (lf 12544308438262509879316) (lf 74774777397256) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980598971) (lf 891794094777597964) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237069845) (lf 837764098355052588) (lf 999907976175927366) (lf 51129237069845)) (node (lf 466983) (lf 9371900844932887904296) (lf 466983) (lf 466983)) (node (lf 53332690001951) (lf 98416626008090) (lf 53332690001951) (lf 53332690001951)) (node (lf 141303419248833) (lf 5682263785514463297550) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 9932668948) (lf 4630814725)) (node (lf 15235063971) (lf 8412471985918548705304) (lf 15235063971) (lf 15235063971)) (node (lf 1564735) (lf 8265042160611307880494) (lf 1564735) (lf 1564735)) (node (lf 68727060930605) (lf 130853897093212) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95667176464518) (lf 3342691) (lf 738678304382681120) (lf 95667176464518)) (node (lf 101716168319113) (lf 6641611578635998052380) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 8855473093253559795784) (lf 1646665) (lf 1646665)) (node (lf 1859763) (lf 8191075019440519381000) (lf 1859763) (lf 1859763))) (node (node (lf 14429642899) (lf 702645114417414168) (lf 891809487940780080) (lf 14429642899)) (node (lf 11216124826914795126824) (lf 9371720695450234617886) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9076798001593970114710) (lf 87968916439052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70927023726687) (lf 738678302235164684) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 52229017165839) (lf 1080959577745129518) (lf 140746079174748) (lf 52229017165839)) (node (lf 2023615) (lf 9372062974519473537064) (lf 2023615) (lf 2023615)) (node (lf 1843297) (lf 135800424202272) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 720654010268516366) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 9932996628) (lf 13355786375)) (node (lf 88255274414894044026257412) (lf 8855301930079440338968) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325087) (lf 8265042163909842763828) (lf 12819325087) (lf 12819325087)) (node (lf 69826438291503) (lf 16577839214) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812111379) (lf 3342701) (lf 1071944679626932256) (lf 1812111379)) (node (lf 59926672416805) (lf 9150422815860589019164) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731143) (lf 9298276022413756923988) (lf 7449731143) (lf 7449731143)) (node (lf 16712114389) (lf 8781442887394336833544) (lf 16712114389) (lf 16712114389))) (node (node (lf 10805780631) (lf 837755302262030364) (lf 11812044848) (lf 10805780631)) (node (lf 132504104607913) (lf 9298239963929923944478) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711950489) (lf 1112470481350590478) (lf 16711950489) (lf 16711950489)) (node (lf 9408965512754617893054) (lf 96763197653004) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 87421577519247) (lf 1026930675867746376) (lf 87421577519247) (lf 87421577519247)) (node (lf 12416622745) (lf 8412553061706957799468) (lf 12416622745) (lf 12416622745)) (node (lf 17248821409) (lf 90167940186148) (lf 17248821409) (lf 17248821409)) (node (lf 3358995) (lf 891790796243107854) (lf 3358995) (lf 3358995)))) (node (node (node (lf 84122371432581) (lf 3260747) (lf 7305703371390492999706) (lf 84122371432581)) (node (lf 8412526040113757855876) (lf 6346391615862070296604) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197744817) (lf 7896107289032050409536) (lf 141300197744817) (lf 141300197744817)) (node (lf 70926084202605) (lf 9126903816) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 83417800140907063963435012) (lf 3539315) (lf 140748226822176) (lf 83417800140907063963435012)) (node (lf 11142328850567662002214) (lf 9298113862040845713436) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5839167571) (lf 135802974158899) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 999873891315466248) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 1008893187614048286) (lf 14898937924) (lf 85232590831888008332066826)) (node (lf 1466531) (lf 9297942731852075089960) (lf 1466531) (lf 1466531)) (node (lf 53332555817045) (lf 792714901700608020) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926889525313) (lf 1071965570347876364) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 53328528793629) (lf 1026943870007279712) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325083) (lf 8265096202707324796972) (lf 12819325083) (lf 12819325083)) (node (lf 59930162274341) (lf 1071953476324278320) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244321) (lf 140747018862606) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335443) (lf 3211569) (lf 738671708923527188) (lf 1335443)) (node (lf 7084274890716363292816) (lf 6641539518842936737816) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 16980123821) (lf 9298194935630231552044) (lf 16980123821) (lf 16980123821)) (node (lf 7449976939) (lf 13288128563) (lf 7449976939) (lf 7449976939))) (node (node (lf 43433863667727) (lf 3162463) (lf 1071941381092245530) (lf 43433863667727)) (node (lf 26940786647049) (lf 9371702679952213475356) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 9372026958916594040896) (lf 1630279) (lf 1630279)) (node (lf 2056437) (lf 5903651732698609958920) (lf 2056437) (lf 2056437))) (node (node (lf 7822230220957885309060) (lf 3277185) (lf 999889283538714660) (lf 7822230220957885309060)) (node (lf 1450033) (lf 6420223629252828135454) (lf 1450033) (lf 1450033)) (node (lf 16443416725) (lf 999873892053663752) (lf 16443416725) (lf 16443416725)) (node (lf 68727732019293) (lf 81371108376588) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51129505521677) (lf 963864887921655852) (lf 140750776959046) (lf 51129505521677)) (node (lf 516119) (lf 8855446054063609479208) (lf 516119) (lf 516119)) (node (lf 69825364418591) (lf 10335182874) (lf 69825364418591) (lf 69825364418591)) (node (lf 9482770504547611443392) (lf 666610814739972110) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 90169886703749) (lf 3359035) (lf 8191246162823429537812) (lf 90169886703749)) (node (lf 1351717) (lf 7379472332187444281368) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 9150485876150976970798) (lf 8523358271) (lf 8523358271)) (node (lf 13429788193594314407980) (lf 14898937907) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 97316511015049) (lf 3539301) (lf 9445471644047699640352) (lf 97316511015049)) (node (lf 792726454291169416) (lf 7822203199355556839452) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 180324806475784) (lf 9372026963314640552008) (lf 180324806475784) (lf 180324806475784)) (node (lf 8389599349) (lf 6493992579054663139336) (lf 8389599349) (lf 8389599349))) (node (node (lf 7895918115861830975622) (lf 864774701003046936) (lf 96764271558704) (lf 7895918115861830975622)) (node (lf 97318524526761) (lf 8264952079822667284510) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711950551) (lf 12013043724) (lf 16711950551) (lf 16711950551)) (node (lf 115457138711701987074490430) (lf 10737680396) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 52228882882575) (lf 1008908580776837178) (lf 140752387571806) (lf 52228882882575)) (node (lf 9076653869361316282518) (lf 7379481350381815316524) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010313249) (lf 12013797408) (lf 70925010313249) (lf 70925010313249)) (node (lf 3178765) (lf 8781370833098833657870) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 1153002877058121748) (lf 13355901063)) (node (lf 99517413531813) (lf 8855337958876459368472) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 8486511179185817124916) (lf 17114325151) (lf 17114325151)) (node (lf 110621361578709332567638062) (lf 17181892736) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5570256915) (lf 3309935) (lf 891800694397911072) (lf 5570256915)) (node (lf 1351139265060642828) (lf 8265006121918684200988) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 7449731087) (lf 9298194964217533874272) (lf 7449731087) (lf 7449731087)) (node (lf 16980549813) (lf 74774039003144) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805780629) (lf 963856091828633628) (lf 1153018270220910640) (lf 10805780629)) (node (lf 8855301943827497320616) (lf 7084324435803647606824) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1117015867253227672) (lf 738668412200583182) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70927023841377) (lf 1071953475719790604) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 122608365592731) (lf 1144024266179592264) (lf 122608365592731) (lf 122608365592731)) (node (lf 16711688377) (lf 9371783753541599313964) (lf 16711688377) (lf 16711688377)) (node (lf 7181475939) (lf 12013830180) (lf 7181475939) (lf 7181475939)) (node (lf 3375385) (lf 78072573886478) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110511187435657) (lf 3375445) (lf 792718204060696602) (lf 110511187435657)) (node (lf 6912532515) (lf 8264852999531353325596) (lf 6912532515) (lf 6912532515)) (node (lf 17248559289) (lf 8855337980866691924032) (lf 17248559289) (lf 17248559289)) (node (lf 13577380161132323242032) (lf 5682236760618164142088) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 83418980840616371656237060) (lf 3424633) (lf 7305703376888051138596) (lf 83418980840616371656237060)) (node (lf 12819243183) (lf 8412724189696705167388) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 666607515064238088) (lf 14295916691) (lf 14295916691)) (node (lf 1693423836756623416) (lf 130851011411976) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 87421711769747) (lf 1134993977180651550) (lf 884804) (lf 87421711769747)) (node (lf 11363716797751741530148) (lf 8265006128515753967656) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725718605853) (lf 891794094777851924) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926620958785) (lf 7248510988) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 35736342732825) (lf 1144037460319125600) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325083) (lf 9371900847131911159852) (lf 12819325083) (lf 12819325083)) (node (lf 134155788370084) (lf 135802974158916) (lf 134155788370084) (lf 134155788370084)) (node (lf 3457315) (lf 693635711039127572) (lf 3457315) (lf 3457315)))))))
set_option maxRecDepth 524288 in
private def p35266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb2a8f5c049258509de1d0869b23d620d2137c277003209ba18cc05b063202da995c1d7077d20f61d0885510791f9e48387e6a653007c08d524d877e016c18780ba912b493444a531f83ba4c7a993c7b90f83241c3e053258b8e2722991c5050ac5132601a84cb0992143c2c784991133226446e885ca6430f6c114531f830a4c7600d80b4a58f0094963531b976a2e8c3b28bb8a633415c287917ea62f0c4c1df53158e8e0c6c3375313862e02ea988c9d313921d944e7530f8b7e1632986c31705954c2e1bd811aa61305a41135307846a0b3a462c90111892096424882491df23bc34d5305803a09c297ac31725e91d2e3a586baa6074c0c27984ed138d4c0e4e684ef18fd4b9e0ee921680e71e74973866e80e301cc0008070a6031f1497fc7f9041d21b6480886ca5fb03f43edc8f90fb51f963f2890510ad222e480888aa5f7014406080b4a5f3007416452f7862e19ba96fc74525bd1fee42487faa5eb0b4400e80baa48700741684881a4862202398c23d05a117462e88730a5e71d342d842c58d0a0b12978c23505914bbe11a826ca5db16e42c652eb86f60962944c38b0235133e26784cb25114ba60ad8084a5cf0ba42318338a5cb141408d52e380a2030405b47c990921f223fcc8dd0ff14b864838894a5bf17242d852dd862e488296dc051017a02d296ac02525a94b661f482d0a5af009404b52d5899a4ada2dac6f50de216d2969c6f50de216b2968c30f04720b2a967c1e308ba02ea966c23500414b2e1d786b70c314b26378870524794b1e04a87bf0f82241448387e50f7205dc004806ea58b0dec13952c3804a01ba960c1912552035c94247e991ba1fa295fc23505a11cc63a285b08e5f1cbc39886baa57b1c142b052bb85ca08d413852b985b24ade959809688f311e424483bea56b0de41bb8020a567201c31f52b1853e0942957c7050f414ab618b80b69047229c41152ab81ca071c0c2528180624a02954c08f005a066c04a52a7839a07441df51cb84fa472a952c8070c79235645388d4a46f1bc422c92368ea71bc43a952a387c60b0a950c70b0dd21d74327873aa53f01b43e5c7cb120a1eda94ec15f04514a6e79c819921854a661d483a503dd21ee43d84d28f7723e43dd48d1920e234291cd2390701042e08581aaa52f1b5c383529588a61e342465293833e41e21f8c36d02e60fc2948c36d07e14a3e4258915922e2452383c6ef07c61c1a946c571037a05da945c3b509194a2606b8176a50f49fc04b4859920e2162942c177250747643df5281812a126493fc7c91092218293ec86711f21f3a93dc6eb239549e60b1808490572404415527781e60e0241fc917107d49d60cc8ffe8f5f20ac1f787af10853a7e0cc8e9ea4e745bc84481991ed149c609584f70a4d49be92a8380a4db1bbc383526b82d20212919c6ef246522b641488aca4d314bc2d752678db61cca932c4510919495e37383c724ad497e37783e32465479622e866c910f1b9c36181070dfa497c4434831854a0e848f2880a8f671ecc418438186d60e02931c6f10e2a1d3a930c90d110148ee379923aa4bf245c47d42ab87a21b9c155481191d2204292ec84f11ff240447f42ab85561bf492dc81111d2240a92cc3d10dce0dac362824724af1bf41bf9255905223f20f5c45f03c9079e0f383b503d5494e0cb8f22a4a30824927c7c1249b241c3fa524b8d5e1cca429c7b310a5492684d8f7d0322439a923c5e70bf9223644688c791d2231a922c6ef0db20f643835243921a1f82476c7df02991ed63da88ed0d35490691287dea47f20a43f0523d874e0e943a886af0c3148ee2f3861aa4732134414c90d105148de38c875290671ed441983a0901f240440748c1922e230291ac14d074247943ef52338da61c1a473c8e911cd3fee0cf8ffaa4631c5435d522f8dc60e4a807c6f108ba1d4c3aa86b3060e0efa3f1c1990322403a307c6ed0c9a128430747b18f621f8a1c9c373072548b60b18088a4571104914c71107dd489e46089171015489648b8886a4471c543a85221846a0b2a90fc85d0fbb23743ee46058de60a342f486188c0318043508604a43b3254673877d19d5486e64d8cef0ec233c290cc1cb242f03940c244878dc217f223bc48708ee0efa90ac52f0961234e469885b91f2216a294c6ed0a51484e17c83a1102e240441b521187b60f84113481991d22062162c7450cdd0afe15f83a70589483e01782d5012e483619b920b8f82241c40f5209860619b23d4c0970f861ea442d849aa40f1f14902c8dd1131480e24785f70935480624785f7006e126a8ffc85f1013229c40451fd87ee07240c151fb85e647da1cfc02f073e025e0478096a3f300dc14f84b9009201ba8fbc091014947d618080b6a3e7021c04291f187c20af28f7c3dd091947b6292869b111247ae48688ee90c7241443151e98cf218f28f3c3a1104e479648b8832a3c70ad404351e1828e08228efc04f014947763df91db920a1f2a0aac155077d476648287e4a3af1f9c48387cc900f235445387c6873f09543e188f9100d0e661cc839f08dd47562c086c90e4d22c645988b087df0db41f7410789ee1492080c101020e00828e9c6f305120efa8e8c2890c31473e2ee85f8849f0dac127837ea39b0f0423651cb8bba182a627c3310646313a130c25b04c2008237cc6e70df1) (ReplayFast.packedGroup 6 0x9f491388b2a82713dc292851724c222229c4c56b035e4e240bb541182c24cdaa07c0d301f1503600e8272a81705940a983bea813500c10487f90fa148b601c922ca80f01841df540389ba500a267c4cf0145501606b80f8a80706dc05154018a56140a9ffc04f09b206bc0c893fd8146477404a53fb8c3e193431e5341846a4d029fcc04300d94fde9f08094a7eb051c036445585960b3c142845506394fce2dc8588a7e349fc96a53ef8fba1f129f6c2d5012d17ae11e85ea848b091407e53eb837a23c29f4d3df23bd4f9e17e82caa7cb13740de80a6a5b7074c96d53e381ca24029f0d27f09354f7e3e687c1012d22f606b819511794f7625382e90c0e19b2975c505092e4bac08c53db8f9221ea9ecc31705a14f5e41c88a0880310040c453d589ba48f29e0c4dd278149f600f8270823f129c93e91de8233047c00b8118a7a70b5414f92d7264e4b0a9e8c16b04514f3e461889f0bf14f360e3935ca79706640bc5387832a4e1a9e4d32701294f1e16a91f9264e4b5a9e2c1a10a1e23d29e1c7bb00d94f060de80a2a77f143c07c53bd8a1e12629ddc7cd0f8202629dcc1ad08c6089a9dbc7bf01354ed638a8756a767116438c8756a763179c30c53af8bf222ec43853ad918e200a9d5c0b500b20efa9d4c23d059d4d8e26f9362a74f123c02484b90f5a218424c53a58ad605ea0b3c5650b1505560b38154a74721849d0c7c901294e7e3df8094a73b129424c886310ad4e6e43287c101294dee9bd9392a73313fc074539780ae02129cac7450b594e4e06b819702ed4e461df938f826a04e4010538da3b6028a9c5c2bf129d4e263f487d101454e1e06b8176a70b03cc03553838dc214829c0c7210cfa190a9bfc5ef12414df6316858e8c63143c01a86310c5e163c44c92d4a6f71f9496a5379803602129bbc8570ad620d20a1c14300d54dd617491f6a6e7015c01053718e4219f431f536f8a5e12ba9b6d34309354dae25c8498a6d305a404553679126162a9b2d33701054d8e02191faa6c30c0c337535f916e230a9aec1a3242d4d6e33985b30c0e4d6629184aaa6af159443d535580ba0ba405d5353846600829a8c2e9268d4d3e2b58178a69b1c842c7534b834200b404d533989a2163296ac50f09390e2e01e838aa59b47642b58177002220d2965c56b2583035c0bd528d804a0252942c57111e14a0602180a2a4e30b6496b525782a205741df430d81860c3405c4245848a1e8a91ec04323ed473602e92aca397017405d49218462200a48fc2f323bd245e0de88bd121b0024051490b8c3e0bcc32f42b185620ae41df490780ba02d2482c0430f7e476c8fb490180ae4b3247cc8a70e4d23de11888709063009441848f5811e4a02479c09325811ea601887a891e300b494248ef85b24b52474c6c524ad23762479338919b1bb493848bd81264a32459c6eb23951f8e0ca87e291071bc491e460d8dd61832304c6eb0c11182e375860a8933123c24c449d891e127224dc48f09350fb61b683ec8a4b1bb429241078dda041a37fc6e70dfd1bee37386fa8dfb1b9c37e45278dda149a39ec6e90e791cfe374873e8e731ba439c473b8dd21cea255c49109550fce1b683f282fb024c0be4175812605d20bdc09302f505e604981788947124425144a9892212a2253c491094d05de0498176814f0244053438586d60e121bec36b06f90dfe1b5837e87070dac1c140a181220282054c0910151028e04880a2894b124425248558872473204ac08f0129026604780988137023c04d47d990aa1f62423c855108d206e42a881a8fe321543f84873920221ca400c9011001212648088828f5b21243d647eb90921faa3eac8490fa920e648388388f4b241c3d24805920e2012447c8b3111d22164598884846323a411848bb91d222f2409c8e9102521be474886e916f24344774629921a18a23ebc90d0fad1eae48687aa914f2434485489f921a22ea420c90d1081038648b80e0902b245c40a487d914e248243cc8dd123d1e9e47c87a690cf23e44334835920a20d23d1c9050f4521de482889e8d3723dc34d487591ea1a6a439c8f10d3521c6479869a8c53233431445e5916e179227dc87d09f5134e43b84d2907721d4269483990e6134a41bc87909a520d643884d2874320ec1d0480390720e82400c83707411ffe41a83a084631ffc11847fd900208c23ecc80304611f5e3fe823081c31f5c07047ab8fb20382009c7ab00251e963d280128f5b1eb400947a78f4e004a3d1c7a30025477e26c809123bd4a8622492a0a4471bc4911474f8de21d3a3abc6f10ead1d4637887508eab1bc43aa40e986f203a230dc6f30c35185e3798616a3a31bcc8e846198de6186230ec6f30c3914de37a85368d5b1ab4965525f8f1e497a9a4c65f0b4a236e46d88a591ba2292942c08f032a035c942809aa68f0b84910534580ae056c01c84c501090e2e1df815d071604529a1c8590f714d061708270a59b00ec966533f860a0efa46fc8a711bd4cf6170826ea6771cdc32f4241848203da052c04f012212443dc87cd10ca01b403780a3014a1294093844704f620c299cc03105b617dc3d4533780a601541df53358c3e197a418d2c300da0f3c4185227a44e0a92999c8d30c794cc6282932e8f7b21243de532f8a4605042ae408d85a60ba4165408b81160054046532d8606)) (q (ReplayFast.packedGroup 6 0x408428794ed0b1e16dc3909131090a069411181850282503a4d8c1c71361377e8908f51034240849ae92ab1363072c7e484dd225126be7a88031135e448209ccf510062448409c87bf135f530404b94cb136241ba09cd1211ea2023c8968ddf22521594a5e9021091e476c8ec8835135e3f2409c935d20de06640de890d921a05da09cc1ad0146013c02191171d8a032c2618039027126be8968f51018a4aac4d780b7017200740d681c705a241bc1f481789bbf3d44890848f0b9e377c9e2902124321efc43193b91f9203140e980b50b5e241c0208523094a445a9dcc8630b9e44847a893b90b5e148c29794dd222d48667a894cb24314ee68ec91db035a072c051906f0012378e0cc856b02ed377e25b85cf1ea200c489691211bbe3b1425c91170a5e48542d7804100ba06b40e58fc9014641bc3e687c12981377e2e78de31bbe032ca1f816925b6537c27a911701163f248828675052e013c16c80970f8e1efc41191db067a4ee405154ed83425314a75d2070b1552ee89794bb222d532e0c694bf1ea1486689094bf2982067c8379219217952ee2979394a3e314ec25849b5809e129a4d8c2d3299126be30f8317225d12860c882d9013104e609c81ad29d63f2425083b3074a26bc4d882bd010e010402b911709b2028c3e687c11ea253140b19020936326bc0a081390942117c8f881ad29d63f24a7889b509ea16dc3378f51225e137c4d849b58d121a1c898912f0b7e137c7a889b1833e08243fa87f30f82476ca658094935f04e4250845723e2490c0424139827204bc04244a1a3e253ac7e48de31bbe53b4042808729760a5c1f09105077e474c14184b3222e53cc4d789b5004212844d8850102c605a481080e9217a06740bf8952a9e7013c0d684d901461f4c41182f3225e19b416586750d0a0b4c19e913108d253c60b490bca9db47c40d694eb1f9200740208057222e136405187cd0f820b4416582d31ea202641fc819920dd47c66f18ddf08b647c4a5d805300aa0ac4a76808aa3e3116c17481ad29d63f246f18ddf220a47c400d804100aa4cdc05087cd0f8244b4a76808b07aa3d44a6282d9013240840c68114a9df00c4a3a54ed9bc6377ca1051f1810a47c404354eb9bc6377c97d8051016e116c2638085010e52ec8f8c28523e153a60428087050a5082a73d2050b21539639b85a4a9c71f2447054e187c20b02959d2b30135537e2e78169098e022c27a8357044e07540e782b0a9bb013c25254db839616ba9c9c56b2725536644c858ea9af175c2428228a9ab1fac44e52ab831a44840cc92ab20dd534e0e380b4a9a30094021923d01464b0c0368447024a0c8413d883082c30584a67c389022953363e387d3012e532e00080a2a9930fe40c494c7803e0b3aa62c02d03420252a61c049094953060cc94bf80620252a5ec48f0062143c0d080950f7e1f0c3e2883510b648149bed37d093952ee0428087025e0ac2a5cc0e507f20622a5bc4c50112151425854b5a48a09b2a59c6c10df152c633294af85221862a56c285057952ae09383c5029a1f7c3f09225105214943478380a953008495a828b077d529e00a801d04e9529618d81d10171528e36286fca9431c4c948549f8d92161c393549d80ba02daa4dc70b0e75526636483cb24ed525e867872121a9525602b84b10a820212a49d0f321ee1c8487354918ec2523e21f846ea91b10f4237548b81e60532a44c773079a1bec92e846ea90f1c543a95459802a12ca976c56525d9480e04881bd0ae2516405148b38f861f0442d92031166126aa42c02f29070b6c04b548180020252a3fc45f0ead51f69af860aa8f7013c05148b380921ee4432806d00de129c1e788b2a3db01242b291eca8f32044416542fa85e485a406c89f10194fd601393f4a8ef0094a3ac19f0129055e0b58157077d51ce9c687b6a8e306642b5858a8b13134c9028588a8df068c90c546d8f4e1f0aa35c1af01451eae3d587fea8d30124995c0252655519e4038096a8cb15ac41c5463805a025aa30c1f5067120768ed881ca8bf13740db80a6a8bb476ca23545b80360222962c5ed258951663ea887aa8af059408b5455801601ba8fcc4b9005647e2a29d3d70b4551460a0811aa3ff47fc12a544f8f7a01ba9b6c1e1016947e68fc85f726d95136004806a906f235441b544b8f7a21eaa24c0370bee1272a23c04f09b2028aa22c533096147b62b48567005612e4252806d024e126424d84a5094e14342ee91eca887168c29184b0a8830bcc053543f80ae131490a51fb89be47eaa1ec7210b7e1642a1dc3c70df550e62fb9380a86f05b498b543590ee224a38cc85d10c21f743de871901f14d0e01a804909724d0a38cc00900d9116638c84590ea150ce4588874a863010c01a9343a7ea4d0c9de542f88ae06229dec035277950b60308619095d50260db85bb281150ae90284d2a853059ca0187d51139509e32e88df0fa550960d79280a84717dc8f4c61f23d102fe02880bea84305b40ac83bea83f136c41a533f816a4cfc05b541da7c2026a98bc30f262d506e0f081e3077d4cfe22d933e82cf16ec0b351f5864e2d9205fc0bf23e950663dc87c12519505e1d281e8a82b06c49e4c57102ed090612087a2a657066c9e493f4a5130594944522780b2016c1df457583b64caa2b9c5730aea145c44288749167) (ReplayFast.packedGroup 6 0x54d602484a6aa670b6404b5531816a089c02c805b08f154be42f88d50c7554b62e984f4aa57067c9d0c58d27422272a94c0cf09e9549e35a86a10a4111ee23d82b306cd54960cf9523a9d60262a45c3c52915548609581068a371604364851aa80f017ca03551faa3654761dc82c2aa3701f41f0816eaa33245c3df551189825442a8bc049097201b2023c0471065545626b84a4a65300f49948274a4b70a9492d86fcaa2708d413a55118a5e156aa87c4f70a2d54360c894beaa1701742585509892e45faa83c0152819541692a8382aa0700f408d9501803e09caa7fc52329fb1364a6e54fb837a4a02a7cc95b12ba125c4b149d593aa278424b89f6825b04b407454f78d861beaa7ac6dd0e6553ce22f8754a9e33f247ee85f71fe51fa606b802d0fd205eaa09c59728254ee608793b8a9bf3f9c0de9090a99704c40968020a97700c404b529f80864a7c8fb543b86220c541df4917a3b2476c26e89168abf1bd4377855e9ce3010c0278e70a7ef00c49fb540f826e00823f4c7e90f8a026a9dcc6e507253d467a885f71f154e3602180a0a70f116c22b82d0a5571c2ca4d87272433229c48c51ed8f661a6a134c2690c0144a6362943aa22f1c4439251058d960e043968de18f66244a6eec83f121135be01892870931336e37986f10cd531be021806e935f00f408a48ef81c604523d4c48f0f5122b68ed91de8e7335bc8ef8e228ba31efc04b44ad8a6e12b42b14577a87e485402e80d080e701cc887438580864e343df4139834a5322039cf51224226bc3e29205027242f40cf88ef00e616dc2e3858d0aca44a2039d121027242f41c285bf0b7644c4894873900e644bc3a282c50d0a4e542d8845b0a624bdc0f24073a24204e485e85bb225201cc2bb89af0f7e3d44047912d091e187c41a84d70ba2130488b4739a24204e485e83850b7644a42df9131115a1ce47e481dd0b6216bc3a2852f225e135c88b48ada24204e485e83850b7644a42df913100e615dc4d787bf23b63d44047912d091e20d4456861f0e8a44ba39cc4d909be52ea1c2c8ef224201cc28790210a0e14347a88139217a067c4d787c5240a18048968de11bba163439c856b0ad241bc63785ef0c6a1a6c3d9902101ca0e140d38acf1556102c0c44c6f834e2bfa477d12100e6143c2868f51027242f40cf8601225a1604390871f2262174c39c86330c6e2bfc605841d084610446468c5d18de0e1421c87ae8e7323bc24b873909c613944fc48ef99b613ac4fb473993aa13ac65640739bc244b47a88031135e1f0c42d849d0bde17d489080730ad237742b388b7118615ac83784d1099604e485e819f0f8a48140b391290f761efc43191db0f8e237c2e38739225e22b439a88ef0e4218cc2bc91310cb2197c140860d23da3b1490c910512163f240ee92faa4331a2406689f891df1ce48978f51224204e485e819f135e1f1490281672252171c03984d1091e23d425b87c711aa44b42c885bf2262377c882868909ea23bc0638fc89bbf0b6433c863e91df1ce48978f51224204e485e819f135e1f1490281672252171c6f0912d00621f0c42d849d0bde17d403985691bba159c45b886b0996123c47a87bb0f7e218c8ed88ef222e12fc2979281136306b42d748ef899637846ee91ed23be3b1417980cd220922b62d885ad035a07742978fc928f6445a39ccf51224204e485e819f135e1f1490281672252171c6f0912d00621f0c42d849d0bea377403985690bde159c439891b091e23d425b87bf23b61ce42c885bf22621d149ca82c50d0a16c429782e909ea02bc88b91df1f911ce6322856922521c84319857922621ce43a2868519cd01ce7a89121027242f40cf89af0f8a48140b39129091e23d425b80310f86216c24e87c710461efc047912d0b16163c2db85bf0e3a18b431c8633226220d42e8912f0e8a1a14039879d090644122e8c4df09ae3f2488b830d80ba485209cc9af0f8a48143e1885b0fb61efc8ec8f51006244b48908de11bba07c409c84cb136241bc0cc88ad20420c340bb80df0ba212742c5858f0bde17d4390871f10e644c44578485035216dc0f885c302be13746ef82288ba344842e885811ea244b44d787bf23b21f0c3ed885b0f8a48140f88139136241bc456902102be17542828199035204644778229083625aa477cf51224244b44d787bf23b21f0c3ed885b0f8a48140f88139136241bc456902102be1754282819909960c340bb800923b6033c27280c5220a158c7e491fb248a1374050912f22520ba416245d1a24217547a8912d135e1efc8ec87c30fb6216c3e2920503e204e44d8906f115a40840cc860103522bfc4b0849709ca2b9a186cf51224244b44d787bf23b21f0c3ed885b0f8a48140f88139136241bc45690210332132c0d692190baa057c186858d0e4244c42ccc1a9090a088a186c5d5035a44b48908f510b02166489485af0a5e445c26b84d9225e3f242e892db061a44c476291050cfa23ba90cc1ad1ea2448489689af0f7e47643e187db10b61f1490281f1027226c483788ad20420664265858b0b1e16dc2cc8721225244c42e88485035244bc11284df1bbf03147e448ad8332132c018850f25aa035c9c394ed0b1e17d407e80f90b321c841e2837f115a170a4d8c139099626bc3e292050f861f6c7a88031225a44846ef89b126ba))) (q (q (ReplayFast.packedGroup 6 0x2441b8836f0d321e9c3e780a3035a18a234cc041009e1a62314c83b2506364c247809123ca06343148d7690774bf46c9839b1ca2137c018848f01220dc41b7883b1b0650fc6bf804f0f4e47943e7818d033e47ec05181ad1ae520ee6c984c725fa0e6c72884df0122159441d8d8a99ef53bc2dd81b70f7e476c43b8835014e195632a85a4907700c4247837106de187c41d887b0f4e1f2402080972a660b6c67b4d938736394426f8031091e02441b8836f1a46010c3d392fd250647943e7818d033e4d8c05181ad1ae635dc6cf92171b2535de90b8d909ae735cc6bb85d5019e12041124d9f8baa057c06782209aeb16e4a724cfb8f4e1f3c8fd4cf79aee478c6ba47ad85b6581a3d2c19927491a66b0d8db2873702441cd86990f4a130c70f47a5a5064bf424787a523ca01046cf8d8519f6387caaf84b10c2a069c29980e500720da40b083bf07ee06223d2c18d033e1e9402b8d852c3636f23d2c36919ee35fc6cc8db32c3600e407291fd02c24cda34cc39b25fa00c4247809106e20dbc02784d90f4e47943e7818d033e51ec0d68d851b7a17540af8629819608821cdc6450062123c048837106de374c02784d90f4647943df8097073612e4691439b86de123c1b887a510ca1e8c42b87ad0d2a0e6c34c84990936129c2be860b10f6230c31786289ba7387c6e992830062123c048837106de533c90a8d231b3e38fc02184dd0f461e9c3df87cf012e582c8fb54cf99f64a0c97e848f06d2006c00a804123ca06340cf94cf280e367c8fe8dbca99f36146edc165299d374e2608e1e9b4f35d46e996192c3650fc6d395d91bb5478e01d91e2ac3f068c0e495cf089a088ab0ec30306c5586e06592e8ac170b4cb0552838332530494193a4ac3313146e9546d860654e29d2c37106da4e928f2c37106de00c4a3694be81fb4794335401386e20dbc1b5802d0342004c07e55a9807656a2b0bc8570935585601c80e52c2755940105611805a0252b07c5e723a158361b8836b005a068407e5257a4ae533ab05c2e92a715826262922ca5fb00c41b8836b298a143c97e5551807a55429f8c03127e25312b03c36f06d600bc12b52fd83424bf43e148f5891e23d2009c7dd002558162879448ac070dc41b5850f01f958061b8836b028e03da958c36f06d64ac2affc36f06d600bc128542385ae508a8fec1a523f957f617183f505fe0b22a74c0c129d157ee2dd856529d957e644e87c92989478e06691e2a5d300e497455f78076478aad5c6872b554d6630393590b5d57d693f934aabe75084044526b80a202f493555f191fe210aaf7d1dd29f557b69938070abd7040c01055e98086500aaf3c5650b1957963da89090e4d578e0c79404abc34f743db55df80d6002c12a55dd8922159426a8834abb715942c755d989ba510aaebd1ff0935537625c94dcaabb06dc26e85bb0aca5572aeac4c12ba714bc2ae55d189ba028aa27d44f10c156ae2ea84f4a83f1594a0f5385a70a0962aacc2d5013553a602892fb29d2556292ad5ab24aa44a2ae7c0e503054d4e0309352ab9b14c42d755cb86064d1aae4c7110e4d571e3678380ab8b06540cb8f7ea22f1b1c88b55c38b2e5482ae0c0f50b06543aadfc2810c9a49eaadec3d10df5445e31c9116ab770f4437f55b9a44a2422adbc13b03dd56d64038098ab6720fc91447af8e221ebc1bf55b18d7e1beaad7c6cb06fd56b63658380ab571b141bf55a9856a09c2948c7112521569e22e8754ab4b1d84ad1c70b0e790e161c2928ca91310fca4455a1914e23f232fc4df0cbd520e018948324fe5122a44c6bf2911567e22e9486aa9715acaa5928301315676282849cab371c4c39e468f8d1e1492a0cc02500865064037559987aa1b8c1328392ab2f565c0bb53dd89b24f72acbc4cb0145202e48a880aab2b1eec0355593898213d2a74c45b29d1564619c920b013549e601c9278ab1f1b5438348db8cc2236c2d0555daaba168a454c7d5115156360cf8098ab1700ec1c382b704d9562619b83c906714fb601793ec8a7312d429c84b2ab0f01a40fd8c78ab0b01a4103558385ca09baac0c3bf262e0fd4164557f853e0b5419e557d87f2060a8f0c5bf23c155ee0d6938ca973069ca5c4047808a011aabcc8fd0df955de022806aaaeb14cc30a83beaae74d8c179881ca9f71374a7d481d903a0cda8f0c19d23c155c61f082baaadf0ee415d556da2e240e49c9908a8cbf197c8fb556b81924da2ab4c3d3266d06ce02581b30145559e0b1808aa8e751cc0365305802a4c1232fc7d311be197aab2c01d0c0a12caab1c03b26815586261955f80ae12caaaec8a90faa028aaadc1410b6e089a909c43b2425556602880b6aaaf062c00f82c8aaab483404c55538ad623c2aa8c38d04d948861729220aa9f069c973554d855e08cc136554b833205daaa4c2b501920d9aaa3c2970bda09ba9a4c0b5016e06b417493488c1b09f43065545807a0e34139801f06ee550e119838a8c1b177430641b5836a4a02aa0c05d0c2212caa9fc18d27ed54e61fc82cca65f1364a9c44a58f861eec3df88630092135c036932f09494c2606585d5261154f630f8627275d4f7602791db10c64f748fb553b8ad6064c0bb535f8bba188c9af927aa887159443b91db0b76500c0db8041288554e643191db009e53740518523136154de11a83f9059d) (ReplayFast.packedGroup 6 0x51542608fe6ad6300c43df809b031a4a72b57c8dd1f915ab62f694a28aff023c42f885710c2235441a87c90c8215fc04d56ab819e5aa62ec84f482ab05549b256a785ce0d9ab52c57b10694d469a8923c86cb089c1b2938d835a0ba49c64831824a111c17ac2f5106155ee174957b044d5a8e17496a1835a0282b4fc1650a3e158ab4ec19f261d51460c881b12c4d4df626887c5240a1f0c42d937ca61f1c849875415a82a06c4a2846598dd21bac32c4e9b9d36143c77954e9807253a2b0cc38d2c3159562f69654aa8b06a4aa255ed853e57b49f6569b8c1a366432d5699833e579e2dd95e6ad2f0a149515695852e0dec13745738ad615caa00c0e3280123de1b788f6ad27068439092b2ad2312e48f540ed81da01b2944c03d25111a661b9811a8c4f19f434c456f8c4e15bc41a541583225052323c1f90671168632385a0ad1f1b6c301568d89fa14da906d20d2a655a2e96e8ebea2330b5488c568987a60efab43c5ed0f515a162f6962ead0715ac97e526b807649aab40c4db2a2559feb3c94d5272559f629181ad06d159ee05a801b022a0f4c10f56798ad6143c0cb858aacef160424c56758dea1bc42d9567390722362b38c1c707f24bd2b37c15f03520e3408c553d88f2088a312c6252a7959b616882cb2cd7101420882288f0f1e1c9115669839a4c5ab33c435058e10bab32d3eb2cc71bbc2b0562b81c6008245ac61f283d1fc63f888b4a8ab187c26b8834a74b00ac90085f705ae0a7c43093a50f7a515238cc02b028e4ef4287819d0e31487e9de921f2c55598614b9634acbf114c3aa550382820a5ca8140e78a3a039ab2ec05903d1539ea73885cacb7439c9de9012a80303940f440e781ce5002b2cc70507cd533e0d681f9299d595ea2a8250a99f533c8e556558a0a540a295c52b2729594e14d93ceaca311a439b8782ac9f187c31f564d84e6007c08e40ed81da1e8a9e7c5dd279e182ab25c38d2a05592611a82e5070e09d2a28c20901a65142339c6f10de60c5c3394d738c3e19e46b9417d803e034c0be45a3812615c49eb85a2ac8f17dc85e4d73806e17dc16b8d72ac8b000ca9d564386e60ddc35286b70bfa09cab20c0d702e958fe1d981e8855f0adc15783beac7b034c972563b834e0622b1cc32d06462dcab1bc12f077d58d611a82e52aa158ce17292dcac63187c6b95355867206b49aa562f85ca528ab16c74525ed58ae0c9802b028e035c9df531d83ba4c740c552d9892e163a0bed2d902f958a62b59628abbf20243dd95deac53064c2c5562788d216f41065625846a58929b3c5650b7606742879366ac4b0fe417282c88b4706c42b885a2ac4721043ff5613833a584ab10c737193d586607281a7135d584e2878166a8a715942dd9452aa27024ca89560b87f210c2b03c5f705ae18f2832c4690679400e028803b25693fee3f18ffb033606848324ffb8fc63fec801527d802e49f2b01c03103325804903809aa6db01649b656018ad606642c655ff871a06a4afac48108694cfe02d933e86130c2405c55d78de61bd402e84b4ab83071c0c355b1813649fc24c55a58ad6159475347e5a77a1f949c9559ba242143c8105587abea4ef2ab4c05903c214c40718153027d557e87381a12025553637984b4aa97485477a5537833e059aa61c4d72985544e2b88834a6530e34994826f02820a5c038435984de529c1ac8347016d4fd60a393f5001203daa4ac2b3292905e62b881b102f154461b98375086553961bc83750311418e85d819920c553762e385b0a99f0ba419d52e981ca069c01e838d023902f605e92e8a96f007c0c154a3807a0e34a8954a183a602e2a4ac38704dd51ee072818aa7574a9c9d553eb8dea04ec1df53e3885a060421a53c5832a05d299dc4db26754ee60cf93f6a74f0e3413753a5806e575a9c4c1f92b0d480e26e9202a6f700ac9d3533383264e2297ec03526f54b3604992cc8027023c00952d58da25702965c1992a954ac602b94b6a50715c49f547e9832a1fa292ac4c5292918c62688630921719e44854e3f806a580a70fc0272c01387601492b09bdb1364a6e4dd3878e4952127c6c7049d36e63b795b09b67171ca884161807205826d5c3e32959369e24793c481c30dc407045e5892a17923ecc36f0fb108c61b782308ffb0dbc3fe47d786de1f5a27dc49309f5367e01a92d491d30dac474460f8502183a6cec03b2a99366621f95a4936b13644da4d93888a566a6c8c2e52a6d362e1e394a29b071114a504d77832e4b2a6b9d333093533ee1eb93b899f3283c4e98773142133de02b84c323c520ee09781ec8d3311a419c462987a612321cdc6790cb90da62b285a2811b0e6c72884df091e02441b4856519ee20ec6c98163098e00e4941839b1ca200c4247808d010a586c0668d911b56039431496130d3118a6048837106de33ea046c39b1ca2137c018848f01220dc41b7801d00821e8c3d387bf0f9e025c04691f686d318a441d8d9302c6131c01c928306d233e46ce80e51ae636e406585d52c36068cb0f82292ad204526b9d2830c52367441d8d9302c6131c01c92fd091e0244a77819f0f8e1efc8f288090082013c91680851c3a0a5c06693e31bda369c16a95fe8c5320ec6c99283091e0244a1f8629033e479402794b91b3118a66c9943f0b8e20ec0b184c70736394426f8031091e)) (q (ReplayFast.packedGroup 6 0x175427a867502aa073c2c4927ea6d312e48cf53518b12073c8d9527fa6d244c62fb9130a25f4d2c93f8d9ea243072c9344589a2421c8404684b70b12032406785d509ea1a1c33a8155006244bc77f861f0a6a5a4c9598ef503325162897d1210e42033c04684b70baa13d433a815525ae1f1c46a8643092e44843908589019e023425b85d509ea1a1c33a81550062023cb5b863f099a134496b94bd268e4df482c834b031a4a72890c08d096e162406480cf0baa13d4343815523623fb477792d709be1efc8ed93508b13033c04684b70baa13d4343867502aa44bc04684b702aa033c2ea84f50d0e19d4018858902d255ac1ab8229031a026c3e388d52362448430f85f70c79162604684b702aa033c2ea84f50d0e19d477791b10b124482a2cce9728de3aa2897c72128b2187c8979467a8ce190aa2cc7212d754da630f94670c7944be2fb912e8b134b5c30f85889b4736846d183bea65b137441a453589b614d297ec7212d6d17ae30885ea9aef0b8c9964a01869e280238bc85d0fba03fa2c4c5f725490d9e00e858882ab0b6c1b381548b1300640424367ab9601ca0aac2d3011a12dc1b380cf1cba16242ea84f5090208d4b0e8d91268e57f4b5e81551d520d1c1ba8e971a52055c38b8227081a3bbc0d6826f0ad617b497e4589839e02341b38e5d05a612e46bb808d096e023c6c89369208246748c6909109be16229b4c0cf0baa08d4b5e837509ea4d1c1a395fd1b221204b0e9369081a09bc13693b128b14da638b9617044a397e96981ee9aef3e8c7fb82351b223fb4b5e8fb10a1e1c840d083e90ad635dca6a858e9cbb0b6c0394e5989a6217e902858e8e2f58740ab82288c5f0ba4b1245898ad652f229ac7210c3e023c24785b90aca507c2c488cf092e4fe2264c6b10e650d9e16d82d3039e01ccaff81a909020e3438b842a843f0ad4ab1408d8c5e0b9c240808d2b3600c411a95fd06ce033cb0e8155043e06341c3809b0f7e476c17384812d6650644cd8141052e4da41ae84ed2af5087e31782e7046a00c40468367019e57f4240961d02aa566c10f83879d2e561c777421fa5ae1efc3e191db0f76087a1b3c08d2b360d8a0aac03b056a56a41368373071e11ec1b3408d89021324169959b0c5e08fc0e78031046a572cafe808d09362164067961d02aa472472f8e5b1cb2397426f836729a23c021b3c03b056a0d9a0aac62f2b361324046953f0c5e0b4c240959b0992033cb0e8031011a126c43087bd10ae476c42f88d5046a57f4ae5821f02aa4fe482c91b11dfe14d433a954882ab1c7439095112bea3bbc719838700760ad40aa408d846a0b4c2f695a901194dde9bb93bc811b572c11f831f2d0e023482c8da72361023601884df2d82023401880951b4e1f0474b8d8929a15b067778e311c5a5abe4188094ad0f5a1c6d381991b224012b43d049032a364484d463b9a5234941df45358e420684b6044b5a80e14d425a44c98c5e073c0188ff72b963fd430f86770992126c42f88d50c761c847f644c98c5e572c7fa84c91fd9587615682fd06b9566e317959b2d0e0b9ca51529d8baa4a72acdc1cf0c5e120416981a9071a10acafa87178e2e51ce933962ea7f3187c33b863a8c5f18bc81087a90bee566c6b7421f80864fe49618141052e087c9c6835ca0430b6c8108da722414f6e02194728c5f073cb57862f20df1ea44ebc5f700e518be067862f0352120416d860113ae272c94e906f0aa6280c3be9130a0df18044eb84ed140118be24082db05a618bc06794b920de4f6c26f912f0d0e58729edc2db011e123c89094c10ad64f6ab60c6310c755afe00f8019023953463dc87cd29a10e2e072838aad7b0b8416748b3806222cab5dc031256d5ae62f692baad6f19dcb2756318cee58c2459c4d911655ace96b932727f15a9e41892d6a74f0b9c9d3536989025a9a064c0c9056a4da2245c6ef0de21e7a0e7c1cf098e5aaa23dc6a90bf90d9eac5815486c73e8cac38fec839f11ec0e796b30916033c34485d906c60d9cb50c2db1d890d9e777958700623b1474b920110c21f2404d819906cb52e4754436386ca0b4c1b38363052e0ba4b5041cf8d12073ab5ac1cb034a0fe40c356b1ac6a4162418c4df00861efc3e191db0f76028c8fb883100d9073e0e7847aa8cf00c4a3355758f421e743828747280e12c4aba84b2ac2f585c11441cfad66073a7e4d4072429073e7e482d3091600c4047848f019e17641b38363052e0acc15682e92d4234a469295cb05fe3bbc77f83bf0c3e073c77a941f10ae126c9de85ed2c5e3a5ab50c04328324b0c0c687b7044a476cb504fc9ad663f2424580312b0e033c2ec83651d2e572c77f861f09be057c1148227031a068c0d6809b1d524b343df4fc9ad66122c06785d91dde0d9601892d700861efc3e191db0f7601b40378141052e0d9223dd6b3006211eca78849b10c21f247f68fc905b6026c9a581991f4652e47d85617825e089223dd6b32d620b4c2458031011e123c6b48d6d019e1a242ec82352b9611ecafe83671fea0ab430f83bf039e3fbc7f684c9283e585a0e7c1cf044e04cc2d744c98c3e0b4c047848f0bda18e4a518fa3277a06842648857106a15ac6c88fb0ad6712dcb55c6892d555ac6ae5848b1fea033c34485d92d563fb430f808f091e561c7d196b1283e3fbca378fb10ad6) (q (ReplayFast.packedGroup 6 0x5ac614f920ead5f011c42556ad85d20e2ab53c37706ea4f62b4ac82b1235285e1bb8375059d07ce50b81fb03e62b7a50bca5503ee285ab44d1dd297d20c61bb837510615176a2e87be9b2f0dd41bc81ad035e062c6cb5687890610b2b2dc2e905a120e615a8838a6e70ebc1d683a3076218ea91cc37706f24dca42ac3c12472215234cc03902c61a62b20c6cb2b910e561ca83eeac771efca77562b8fe608221fec0e507fa58eab0ed41f0f7d0d7e169835e90df21bc438561784120da443b87f2ac1306747b255ff83224212aadd55b0f8557d60ee85aeabab1ed445c85faaba723fca5955ab8f8251da97cd2f9017551a625c9468ab530394b1d45e58ad6064c987422f845e1792acdd2fd22f94fe639093f8aaf744bc777556b85c654e2762c02d1d89443e7b482db221d554e7b4903722de554c8444b6597962d941268c0aaacf558c78a80331e91558e017802d203920e601d8838aab7216c24e5411833e5042aa4c19f20c537166e28dc7077d54fe0d58950aa2304bc0f453c581ae4f1274fce9f033e064475254d192ce25643b5896ca797015cb045365abb23bda91ac4c10f5648540ef940685ff108c08d4243819e090a159c1a925390ab617f82b3055a0efa3eed3bd10ba48143ee850f0fca035cb3c81ad2ab603e2896c057098612c24a0c4c709e9038607080c920ae1f866d391ae8fbf52a414783be8be71b3428386248b1b0fe40c540f181e212622b9c0570986586a1f5c5d5098e54a21c3c199122d0d3e2b4858c869b0f3c021923d014609ec91a424383524d920ddc1a9090208a2091c5cb2ba503861c380c90062038401c812302c60334263830b010a00740208057233613640dd90f3012e25044cd87bf069a476c4e381f9014506ee2ea9529036b0d3c1a382ca824703247f940e1870e0324018831f01c208fc7248e4d1fe63bf4b5395cb238903861c380eb019200c4247808f1c9239347f9912d1dfa5acc96b804302821efc3e18d6f23b647643dd885b0a0a31bc24d83cf0532090c36685f30f4613e409180e1029a500c0da91bb09b2171caea919a81c313e43ef87e1106603843da9261037615cc1f593cb0a2d1eae2e39268836b50940da87aaa46b04942239234a74f08e416850bd995a1ddc63c4387a17a03247258e4f019a131c185927905720e1a85ed0bd01923bf47f993a7052e5344a0c53a781925444a0c93f7049617b49d3912caa230324a68c19f235d50460c8909ca17b032485e90f3035203349b2c481253942f69b2818d03523ae47dd941927ee0a5c2f6824b274e42f29b2c0c921e61204067929ca0d343a40cc9068a6a306bca9d532981a6378a810c1991d513a7e74f8eb4911b00e4043941101150c1e4da94fd288e477c140927b111a570a17ac30705e91a661bc86989d8b066c04d412d834e485a064c0c9019a04b417184c7133520e61b9837704d915f60ee80b4871f1a24a964387803a57f499b430b898e559a096c2d3019203341858387056a00ec10f82352bfa562c1368373071e17f435486b526ca4cdc0108d9102590e1e810830b8192073e0e78e5c85eb0c2c1df41cf856a58d2064c839019220e417a808d0062073c75c8e850f52025c6b785ed0f7e14141c38eef033e0b9c1c692e9294e3aa49ff89171dd21304aa544b5833e066c74941cf90720bd4046803105a6073c6928d291d723a1411a82c92c4a0fa4754819127fe06bc04a8ee90f7e15f48ec96411d2d073e99482e910720bd4ae582fd05fe3a1477f8ec50c3e137c17a8d291a4a20e4018809527ee1f1c3df85ed0c6a237c8ed81cf0cba477c053863b0c0e3ba40db84b51de94ca617a88b3811a3ae241cc83905ea00c4b5088b3240221843e4809b1d8b067c77748b385ea3b1241cc2f526a115f611a95fd2c6a0ab411a803d2c6a0acc1df94072c550d8e2e384f485eb0bd4064883885eb00c42be80970f861eec3df91db11ba0c7c99494d106c6544402196b3265605146c48d8520820bd445955119f4651a47f343638062025c3df91db1ade14141b180432d66500c995814120a2171caea42f58086137c0da82f523ed53463e1885b011a596a994c57d107200c404b87c30f7635bc28287a90bda4ca2a51c19f0336407a9fac4cb2d394df61b9968890630c0c168457d90720324ae5857d05a60c7c018937d012a4fdc3e185ed0f761f6c9fa94a3283220c414b96b0a947528c7d1537d8afa0b4c0cf819b1fda4124021803126fa0a5c03787b910b25ab424d537d846a554241cc8dd00e520c630f804311ba00c4047848f23ca02549fb8635106115f69be80c926fa2374046831f0062023c2478dc11b7a3eecae590f50c3e137cb5794d110b220e424c857d21cd20c63e388df1062137c32c532985ce4ca29fac14727e9535614b826ea92b0a5c9d354598b924e5211bc03d071a4e9caa8801f046e121c08e53f580e25a549fa537d91ba023485e5351811a2374756533d86f64cf293fc75b1ba5496e39a93110ece1db44fd438b86ea0ddc16840c383460e2a046c08d01860c0618080b7003a162617182ca839f0b9ca4a415587a2496a064c301268d023604684b7019e56ac04684b724fe03249a880cf0baa13d433a858902aa073c047848f1e0247247fb92d70c3e137c3e387bf106a2354173863f0af2268293fc589039e4724067808d096e) (ReplayFast.packedGroup 6 0x48dc22f81e703da04d40c442598052207c41088050f76595a129c02900d5001612c800504a55c2e039914b053e3bbab84c5f722dd5c1e0d88978ac8f591c8794b598d3e1abc3014b3d96ae2cf43278b58ae0b06dc0d790a2ae070934039570187660e9415d539b804a4e6c4da56ff8cde19ac148861aadfb18044fb56fb8a46510e26e819f2885534e06294d2adf357643df9476adef064448b87bf2a1949460d8819124a254328ebc83f2ac522f645e91d729f544862e59120a97b023c2b284dd29795bd616d8fd8abf7143cafd40558116021c02a9420ade706b49c956f1826e0664a8c46e1a46e0b42243c6e10a421ad424356efa38e44c48c147298e521a3439656ed86e60f541df53b588a208640f6525d88ba4ed290dc76b19d9304e362926f22513026236925d225130063b3876b175d2cb65968c01165e167c6094b2d98122cb42ca8b369813165c2cd8c08867f0d1c90d833f193d5b4614f8072a7a3175c9e843478e6a0d1a15bc767056d5a7e381969e9217137c48556bd87be5b42a17c0e5285d0e0e3688382aac71114b5e535f8062558a6dcc3d11b71029626c80a4a693136c9a4424580660912120c03304814bae2fa935e806f00dc97552c781264b1a46dc4db11b55bae05492e2a17b42f465856c3ab26198e33185acad070a7c01293ed073e1f0c0059594a903493ca5f5443a88655743df9480accb077496f411f809e1d14337866b05d2181c08f561b89ba02448ed8835001a500aab3c319294a4eaa9e8c48927a1556e30f84db073551562489454a9bf130418652cd8332137c0d792cd0f7e51d40008003266551ee0ef83ff28f520de30f883723d1377e30f8ddea8db0b6c33b861f2d85510626f9440a6f312dc900511985c651b23eec0350fb93366821867d204d335616c91189917005c9bc4c87990e3354645877719b133563ae876b1911321e6698c870ec23352983c2e5260d3e567c98f610cf23e52a44c50f034253ac9a553a3892e26729a2d17f227a19f48c152db805e025a935d32f0f7d199e333921188ba1d428ffd4df232941b636d924b0c053d8e00b801b010d397e00e8019010d22b645688ce97d30b5416c9122942f0cfc90d84fd867e13f21a3ca1724360cfc1a34a178ec61dac3ae8ca089fb1ddc67a433f8efa1d9c19f43478ec61d6c64e433f8ee633ca15bc75b0eca324a05ec7630ed62fa2054c0cb02d2131c2ea808b09ea285c1d483e30ac6158427e80a925b6014405e85370966148435094b08153175426380cb02d2022c50b83e30ac20ea42b184fd0a0a0f6c114818d242206b415b84f5068e19d4142829706ce4d14174831d0cce1994ab0853703964e8c16981a90152002c000833f1ec6397c8bf4f639fb212748ff926a9cbf00040058e5f01361f1c46a88090c7a0954268901d11e241b272fcf63009e3c1a19fc0a901960ba426385d502d20d9c27a808b052e0d1c50b82b707b60f8c90881ad0452158c2b083a909fa0a149a2831d0cce1994ab0853703964e8ca78804f067e466a054c0cb02d21754263808b142e0f6c11482b709ea0d1c1f185610752158c27e82e906ce0a5c90881ad050a4d1418e86670cca558429b81cb274606a4169818d0cea397caaa915705d205a406584c701160a5c2ea84f5142e0f6c114818d07c615841d4856309fa0d9c1a382b7242206b42828285268a0c7433386652ac214dc0e593a305a606a472f80a9067f275c19f40a98cea3f64054917e9fb300c4a4440a9aace026c3e387bf11aa476c8ec863d099a02a47cf8fd927263eb29d1d3a3059d5226aad809aa74718040c6867503e206a420a8e5f00e64e8ca44920f22ad52264eb82db17ca306c60b948918314e8e89e917f05b25552984c03127461272935cf251e225a0c7a64e5f9ed23e2c7be8f311e3a275cb414a1782d2032c263808b0baa13d41428367268a4c24a56803b24d6021402982e51b220b3c50b8407077e397c110530982d2032c263808b0baa13d41a382852612021401d82bca613032c0b485d52612131c04584f5050a4d1402994ad2aa659941df555385ca285a9a2c44f08b64c2219fc0cb01160cfc89e85d509ea19d4174829705a6554cb0d9345008201448b28fdd09b2207640e91f6aaa7032c04585d5050a0cfc16982e5057a11f49088229035a0694aa954ad868e52b2b74c19d28115b9e2619278adcb11f411456e3aa6e067ca14889d00025b863e4947481db009c07656df8062123c047856b106a1efc09b56dd83ba16c2b6dc15f02455a7616c958d0f8e1f1446a920526e21344b4e56d9834e04629d7c5df0c5a1c349d756d792261c92252c50509495b56012809a8bd30a342f4861aada706bca23533981321f1c3e288d5240a4ce432056d18f2649b2b67c7731ba551e61bf947905510e0e1e280f307055b361d38618ad972c54588876516015b26b6496cb19221dac67556cb8ed21e0465156c98efa1dec3b18c94ad8f00f41c68274826304bc09880b4ad8b1d6c4e85399a4b627fa8f8c54d23e105fe09a817f020a4e6213bc50704ed5b0e39092b6ad8302dc22d80b4aabf5b04aaf8f3ead835b047be819b20915b060ce819f1e39503601d940d01115af638983ee826f066404a40e98a0204dc07455d1808657424c2c98f130e0cac4c256bb85d20b8c16456b780ba12ca0bbc7e702ed))))) (q (q (q (ReplayFast.packedGroup 6 0x38d4281459b8832100c6018639030e1064201909d0b360644ba5838d21d21dc45f48481090a457a601ca03138225e43b886bf0a871c441f88ddd2b9109661eb854304b205bc43fc4852489166e82595c52139146e8b882d92271096620d841900f6155c12c89810a8a1bbc20b840301d60e342cd899b133e268c4d48997133a268437684f70d8e0db438884970a36442c8b8887f0be21ed22cdc38d082e100c5f4975d2e464df422884710b66166c8a442598dde105c201825917af11c428142598a860f5c10d816f0a8a105c20180d104b2114422792f884b3040c36c86ef0806106c1eb8373091a4df43c5805b04b1150e36c807b07ae058c1c9803b00fe01f495d407f87ae1b640b183930dde105c1b99755248a11d4157407b8ab2106420d855500fe260403d40b397ae02ca03dc07b00fe150c2aa84c70f1a105c238840308365d74b91937d180638d416d8d4497af4cfc38d478d89020f5c0b7824b871a105c23884031bb2140a03fc07b0aaa01fc1258417080611c47198502849712041aa84710906106c20c89ed082e2a444ba824b07ae05bc1c6840308c605040408503aeba4df2040cda91bd23424b8f8d3a80f7155420b84190806106c1eb8c1100f6086c03f816f071a0204548975d057625d4190832f0a06123422784f1188e2b1c2c28c508a075c8c20d8502810301ec10d83d700fe05bc1c680eb1822150c2aa84b7082e100c20d808107661234605878d17d22f5c15f970b16d22db431991ae98170f5c10d83b3165b1234281c4f10f310966281823b2bd5020620b841b08c60decb91825908a211d45f485b3165a46a48d68eed223e19f414f808084b35c8c231837b26fa123468c8e351bb21e6416b829f0cea020612c833c80f7150c2aa84190836260403d97230102085c23985b30b3638ac9be40818836100c20b85550a8610644c0807b2e46300c60883d717d20e340b7808124fa302c9be845108ea16cc2cd81832ea64262605ce3505b23512601c99f1352265c4d0975f2eb226ac484859519a101ee20d84190aaa2604608841708060f5c1d98c03091a1d6403d8be913461be64d489a72eb21b1c119c90f11fe1be203dc07b082e0f5c1c68233010205ba601c41b083215544c08c110a86105c2018217180646bc16c8f7c9807267c4d48997134e25444ce89a112e21c443b8949f2b72570a5ebcc1917f22f5c60b8c0b18061c44361950f0ee21c9c4428910983b2f1cb908c1c9823106c2aa84170832100c1eb974100e65d84031914b152227b41258c1112e95d06ba0807b07ae0e340b7808125755d862aa97612ec501ee1eb810d00f605babb1c5551d9644e403f8980aec312dcbad89ed229a23747ab575b8bee455aba0c5550832106c10d898122955cceba082db1c6a5ccaba0cdd92e655c3620c841b130127b64f6974098235d7415d4a91ae1a2a44bad8c109523161c2c28bf692eb5d844ba85850b022a42bb0cb951746160c54e575f8ee21d7c6144be997d23dfc16b8f4caebb08e4167497592ea2a52badc58317f95d664d48997134e1afcae4571b93d2281424b89dca76b11449da80bf09195c06b80848ca433486439e5249a4925c6c798819f20cd5d5e0de967eae375c6c924575580764c140435751aea25d2a99fc3bb267d57feaff90ceae37064c0cc8f3e93032604b8d5753ae965d447c1895d12c225ac2c091b29f073e0c0cc81971e413e0e7c18195209d5d46ba6974f02e625843b8896aae9f27143b889beae9b25dc3b8897eae9725a44e1817312f95d264b097478ee225a2ba1c3b307765d0aba2cf3b033a3c52ba1d4a9016d4fbe0d094c527de03fa3cbc21d0f2e1232ba0cb0b15de160457f43f188860fc2b9fc90f11fe1bea587c64f0c9a2c3ab9ec8ff2b755cee4ae86c312d12bb6576877115e95ce64b5896d0eb625a2b8cc6c30d922c5a668c9151b2505561908154998f0f44a7b4afb8ee21d7c58c4887962e2a1454e8afb110e2bda57ec01f05a127d62c0849722dd27b64f685830b0a33424f6ccc70b0e33724c0c18d15fa5c624bacb910b0e2e8a2cdc9ed0b3626042ca89748b37165c2cd89f4ae6f085c22881e8851f113c147937cae675ccc9be471b842e1c6ab9ac76516352c165818b050eb62c1ab99c2fd274d5cc6b93876f0eb62c52b97c77116255c963b79724846708cc138415584f605522cfc59f2a415cb67a88f68ae575cac5598aa7155e18cca84572b84962a6454886352a112236158888c93db27fc4f6859f12ed5ca637786f10f315c9e5898b170ec62c6ab65d6cb2e4a1dd43ae8b06ae4b2c5c3bd8b04ae3f16fc980471b88a25c7a281c5030e361aeab91c6f108a64df2b90c44f0de60a449be571f83120792b8ec75b17490a3614682932bd55ace01296b295fb161c2c289e0860b166c2cb8afc8167016c18280b2ae375c644b0858112b95c664b589e90b0627f2443c12b07a2221a9e7c64d279d5c365558ab30b022a9aaf5c10d2bd50a1e143970ca4532104914556f87c2546c03e956eac5706bc48b962aadc35b8444e47fb913a1fec1045717833a50a2b8ac72125d926c68ed89b101455c4e8ee9402a7bf00c49ef9402a7c300ac9f092d6a60351dc0cf9300ae2306dca20570f86060b32b86c28300415bd62fb96f4acaf143ca7648058b7253b2372c6e504e91f760cb87dc826b) (ReplayFast.packedGroup 6 0x3e2c0398f6905ae01dc5fc85871559146e02a838d00f25cb21abc497199902ce02a841900fe0e3403c841b06ae02cc28d821d1301146e7a08f3b0bee3cda059c41900fe106c4c085d307ae106c2018419082e01ec03c8055071a01fc1ab851b130216dc1b981032b5205042cd847126fa02cc2e38f511e523c1c7b381932c55166e2cd8f491e523dac7b78f5503260b5c3908ab28b3753e40c98f330bee3c9228dcd4f1a7617dc6a0435780aa106403f807b00f2100c20d89ed043a171c2e983570a3656a4b9b451bab9e146c7998f291e6a1c84b8d451b83262c2c54081b11f0e1c847c443579e823d14ad487212e6e3c8c5a98b0b02e631ca03fc07b00aa043408180790832100c1eb83730a360d5c0af8f3d2b5235147b28f2d00fe5cdc38d941b00b65d0a03fc07f13aa171cb838f7a86af01540b1851b00aa0e3403c84170b360d5c7a68e73018e3d5c5f4829f16cd166e10d8079082e100c6a28bd701a1146e02a838d00f2082a158d1712e12442a105cf7f1eca17dc7a6405580f201547be407f92f207dc4b1407797e22ff424b8c1880ab01dc20c84170836166c1eb87f702de082c03b807b0832106c03f845100aa0ac431c86370a3627b2158c07b00ee1fdc20c807908361e5a02ac41908060f5c02a80bf002e1c6a03fc07b07ae1fdc03b8419041601e420d970d00fe0c7c1588797ae365d144b542b18c7218dc39082b10a371e5c667858716110ac623a8f451e4206744b1407f87ae01ec03c807704161fdc0b7807f2e1a0ac431c86370e42146c23a899d88e2456a28dc07707ae1fdc0b7807900f62674241851b1aaa4df24cecf551e261e5c2878cce8a37105c201805500320bf416442b18832105c20d899d0a360e4c34e8471056126767aa8f391e26143c0ce8af685634df413c8419082e018c201841b06e6146c02a82b10726005c35e818310922c5c1558a9c909321249298f0e909306740c98f0c8fef01dc20c841b043a2604240807908061fdc7ab930717d11fde03b807900f6105c7b2899b2746268a105c07700f2082c10e8419083626047bf420b80ee01e403d84170832100c20d846307ae05041bd816f00fe3d047bf8f6b1e3e212401a850f033a2bbc07f8aed0fb616dc3fb8897041659e40d681871e6521267a08f7f1ed63c7c287819d154d01de1eb821b02de01dca8d841708064aec1c9869d0a070b3422785028fc733a42c18cd68df35684ae44259888a4862125d5c9293e1c2c5ef407980f6105c20c841b08c6050403c821b04960964aaf86f88f1b1e3481a819b219d1e360cf81a120151be65528aad15662a9c04c84970f8a434c8b787f90b02083a12cc24b00f201ec20b841908060e341ab825904361be4ad486c08df32a945569509154d1b06a08906886af01f41aa82be84b301ec1c6824b00f2086c20b8419083609641ad807329724924552972b1559096612580790436096420b84190806106c1eb8357080656a4924435795622ab45598aa3150e1b0431983d1155e1bf494a88fb23ae2ad2125c24b071a39741ab91570d2f0b540394357882e100c2388e4f0a05092e125807902820dec1ab9057005a4c649f7435784360f5c0b780772a360d5a1cac02d27dd092e03c821b07ae092ca8d816f00ee46bc1abc2db257601ca125c403071a2fa4125914d08e25cca125c41708060b6c34b8dd917ad01e603d84170832100c20d846307ae05041ca85b7043a092c2cd807902de1504081838d0f1a067c37c95cf08a21c6ca8587e305b20b6c85a90b71d5a0d5c85c47e3aeba37123c6c96b12c653e43c68639005e444203cc41b0832105c125859b072a087412c807b00f2058c3f1896b12c653e431c917e8fc7067c0d0900905b240523c6c96b12c653e404a86390f8a4bfc86a46f9833e552416d90688b3726a44a88587133901e610e8163082e146c238831f00c6106420183d70726015434e86bd002e01e49be818904f23fec4b482ab129d015620b837308e2146c1c9869d056201521abc4b90191092e1ca821d04b201ec20b84190806106c1eb86f906ae258c50189e31382281435f87110b360b6416d824b0a8205bc3f189ef07e6210c424950f0336430c10f90ba84970e3412586968b37106420190e9180606440cd8451213a573c825435787ae106c201841700f609641ca86f906ae276c4f38a0d092e18e48b8435787ae106c201841700f609641ca86f906ae1b043c694b286af1b041eb841b0806105c03d8259072a1be44cf82d905b618e431a971b13d2282489c859b06ae1bf41e88992933f01ec1ca83d70836100c20b82590df2267c8b8971b092e300c3ad845313d5267e20d89dd0c721d6c601845313bd1e3647e88a7137a1e344ee899f137526f64de89e9133f1c4431c872a8f1b125c8b882db0b351be610e89a71336268c4d4899d0d82125c37c875b0ede26ac4d28541252a267c1ab84f7130614541e892612af10e5612c84170832100c20d83951522269c4d189a913421dc43c69758872b106420d898107292bb657b8ad315ea2bb488b878dab4252ca34bcbe92201146e15a9754872b0e548b882db0a36442c10f878c8b37240c47e88bb24c217ec34b8514872b096403d84190806106c4ea94f92e36166c2288c030c72280c4f189c10ee21afc38895c9121e242447f883f072a53da601c4170806)) (q (ReplayFast.packedGroup 6 0x8742e983d70c1e23ec41f82a5063e123421b83ee854b152c20c8abf01662b2420d8acb0d7e183c481881111f60f44373840315721c441b685d300aa1b8c16e82a5047e150456084f70f6a176c30142dd88361064565827904fa5c8c5628acd0de61d6c4ce937c849304d42e9854b0166105c20c840308360f5c124428dae321afc57b42498492253c4b5973b12d20b744ab4249843a0924246845309e60a3216ec60f2be248aa146c28d16222a64b98832122b50a36192915b2e625c9c13dc75d1631092618f847106b6167c1248b1715b22bdc54e971904f60a3447d860e851b110441f881510fe558c17b8709051a2c6a124c6370a862bd4495892915ae2a6cb8c8711088248ac13d8845108e2064409891305ee0b7416f872b0ca21924124857b106a4e7a2a1c76f0a862a2c9158ddd133d150e2a18db88b3f2c445898a991376183c2a1c6bf11f6240c47e883f11ce229c9158ad50ede18dc4ba87250cfe1c24146c6450ea104d62e9821d0166105c20c840308360f5c09a8ab115662a8c54386e707a225441538aa10a860d6c5578979051a23ea2a1c21d150e2a8c5598ab1091a114c55a875b23ae1fda153c44f06921232146c91506da4a84220827b156a20cc2a08361155204ac53b424b889e0d2c24641358ba6152c05984170806106c1eb81350496308c5b68c2717fa2f744d486c3043a0d6c246929508a230ac59a87130df1092e09a80b3082e0a341258c21054e150460242a78166105c1eb85d308062f6c3888543043a167c22882a70919167e6148b3307e2210c445859e8a87087494a82a786b6269a125c28d026a087420b840307ae0a9c5ec8b5d04962f7c94a835b132d092e3ad870b04950a9e14686c90b0e04d420b840307ae1c441538b690df62dbc3ad8543293e242441f89150e351bee10e929506b6260a153c7110d920a9c37cc3f10c9f210c47f860f87a21bf2153c5d3082e0f5c32782a70c1d193e2e9821d082e0f5c2298361091a2cc41ad89708c1f08746128b3708a212341ad89aa854f1c443ad824b8496527a146c5d3043a152c059841708062d8c5fd8bd307a21c441538bff0eb60a343078d83032606647a2460fae7a210a153c54b0806105c5e9836d01662fec37385d307ae5c8c2a0836104f22fd4595844307e204acb11428d8a96100c20b8bd301661fb45fd424bae7a243a09ac5d30a9602cc20b841908060f5c146813504962d8c5fd8bd31b721afc3b786f884970f5c2018419082e02cc10e854b0ba60a3409a80550d92092c22997230a82123413c831f06c20a9c3b785431b720f4448188fd1022498445382a52b9208fc5ea922f01d6543a2a1cb5d0a862c72153c24b2e4609e436480b300aa105c20183d716d62f6c602836d0e221bb427b8b3307e2210c40788730bb6183c917816f047e018c153460f8dc60e34301436188a608742d493b50ea65cdc1fe816e84971b2405984170806092c5ed8c290eba1114955864f0c963072125c76f0496243c48488ff107e24546dc8b6f16ba1c2c38d83f116390a3633a854b0166105c201841b16da309c5fe8bdd07a21b0c1468c2b0ec6212447d86fa851b106c10e854b082e2ff40598c270d860f442e983d70de2114cb918541091a09e4603831f05561bf403188fb02de1554460810d02060a345f88305183e183c5e441358cea08742c38b6317f62f4c6dc876f0e2223ec41f891507e22cac228848d0e362ffc2d4900f026a031c1b04849907e245442449bb8d861afc669473b8e26111441f891510fe1cec565864b2e422c324cfc7110c6e1c94b8c86bf15e925e65588db9156525d65518ad515b22b6c5698ad70c6e1c2cb8c82330e4921fe22083ee9093106c222871307e2360c6c9873b02e2164cb9b8b3d16ae5c843258b548fef23ecadd47ed87a21e2e35f973f2b911c6e6c18d9302e2164cb9b424b8d92092a2cdd5ff1ec902ce059851b882e100c16640b38dde02cc081810d07ae0c16227828f295109665788581161902ce1eb887f00aa56642a885570a8a146c13586e32d7a106420d8417080602cc922875903821c6c12c83050b3509665798b01162a2c4c56a825915f11c6e5538aab15662aa45518ab504b31c2c8ea859504b1166e2cd8a95153e2a2c54e8a93088a1c4431b87290b2a48622cdc32f22950c16acc86e32d7a2a444ba8797065e44f2135c4530f161232059c0552b320f5c917826b10fe05bc95885590aa2155c2a280b30182146c37196bd082e106420d814106f60c1433797210cd50c162f68463060a557c3f687171eae166c38d4717806a367c28787168fdb3c4c78c8a9112ea0cbc3cbcaf316021604589471b9ee23c2448f8f808b3717b43e688591b3e3df2182c5ed2abe00c4a5f87bf0f861f148ed885b0ff21274182859b1b3e40247cc900d123e405a2cdcfb9218643ac48f90da860b083c10381ad060a16cc2cd850f1fd645248d5891f2315166e8158fa1207e247c82a451b890649120e0c78d1e76582478a418f9ff621247968f19031e3cf2059c26b2b321bbc20b8403010e0a3c978407f9e523d940cb8f1480f73d843908f5c80f304ac2cb81c10fde1fb444588410a4a1a4c1f8405580aa33ec201930680ef1dc44d04055816601fc03d8055071a01e420b84190836146c03b8f8b043652e47c792490e422c2a03bc4831eb6) (q (ReplayFast.packedGroup 6 0x4f7c1a48e4086a74f743df41ed83da37c4059834b819a0d26263836283db02cc6f883eb1be20d240f6834b1be1040e6f882b5020507b61a98df11c1e0ec405f83ad03da0dd41bc818b106235c4b7b8da086a737c44188dc8869720c46a843499062391a1a0d1dd2ba10c162a685470f410b7e1d783a30586590a087c347142e3292059c10f1be202cc72582d91a910b066a482db1c95043e34486b30d4a1ccc087428d8d6e1a941b985fd04dd043e05982d306ee0dd41b9842d06960b22059ce4b021e02cc17083a3075e0ec41d6810f05be02fc059863b1a9200941a98341293a38843448e5b051a043470784b92c6102ce35b86a50bfa0e8c352810f0d1249b416f80bf075e0dcc1ac82c1060a02cc72d4305982e2dacb818bce8167043c16f80bf075e0e8c1b9835905820eb435980b30d121d441828c1b17a25c0c5b74305821e0b7c05f83af07460dcc1ac82c1018e0a3430f86750e6e1d6c3b2937306ea0dcc0398d491c8200a45b292b3263a173c92442df851a043c05986b70d661a941d683a305be1a24356875124da0c1441c85ff1c96396c0868c151836305c32b876717860d2c5f2430585c6043a086c10d00e50bf648292d685bf0ebc08783a3075a0a341bb83b106ea35a431d8d4909be010c96b87bf23b65aec8fb42dd8af25152152c08d1a910a360598e52821f392c08780b305ba02cc729828d021e0a946a48dbf2dd617646f883af075a0e8c1d88e210c76383c93884e304b90b76356821c854b35247178df1016656343e388d506ee0dd41678e5323d2383c17289d6851b02cc34542658b760da212ec025097212946b7421d89825ada09ac025026a025a087cdf1043a043a12cd2d7100e47a210ec0b30d59043e05983af075a0e8c1d8810f1ca635a431d93630f9a1f0496b8d48821f558408780b31ca635a471082f300e6392c70788ad2845043e081867501660a5c1d183af05861ab4ab08df11ca635a40878e2082b70bcc26f881c826b4c9cb48410f809e1364179881c821b17dc70740b38d0e37c434380b307460ebcaa982bc816702cc1bb8373021a00ec172826c821b19d434280b31c9604341bb83751a9204d43e388231cb636fcb2d8626821b392c08682970206396c6a481350f8e23540874135aa664b6c0188dd0821f38bc03994391c1d0436725810d1a92043c3e3953328c600c46bd410f86ee0dd4411965b066d04361b983790072056c0d48114820700ecb2140b38d0a5a9c0598e4b1ad24dcc1bb83751a9249c43e387bf11aa476c08184cd2cb648f2081ce5b26e238ba059c6871be10206b68937280f316ac22f813b0ea61ac429b4077888e0494419405587ae106c059810d026a015410d816f021e01dc03c821b0dea0edc3788b2d0ab501de09a83d700aa086c0b7810f021a106420d84630282120c1ad834900ee020403c86f30de2373c71e8d310ce2067c9808e650f2e09643258b0f1599020603b805506b6120c09a83d7043605bc1c68103021e043405984170832100c20d8463028201e437896cb010236dc0c881891b3502065488081033e0b6c6e3407780aa0d6c241813507ae086c0b7810f021a02cc20c841b00f21bc469c8d451aaa16fc10e80770fc6161c665421d843a1e5cb928b0280ef01dc676876319c901de3ad876f19cd015609a805507ae01dc0b7838d0c0101e620b84030a0501de10b810d016601541eb815f245e01e429e9599090a1064201841b04ba0994ba8841b082e100c20c8481090a566412e826500ee26041468d911e590a364c0828d1b2241e2146c2d9051a28344e2899313d225fc22183ed07a21b0caf886fc851b0a34ba787710d7e1c441f9864f13150a364e189e70e220fcc3648ddd0e5501de4d48077134d09964c08f831b22428212ec25d2e9225aa03cc05507ae057c917823f2b32121410b81f1021a02cc20b84190806106c03c41559d9e39bc0d08e8c80f301e44b5896912ae253c4af894d12a21afc37383d106da04ac22186fd02aa23ec4a988332e4209f44b2407980f226fc4e189c52e9e16147c18187214101e603c897712de25f44bf974d07a216143c5407982e6110c146807904ca27f2146c9f304cb1c440b983f1108623fc13289fb13fa262c1e886bf0df909962218079131227c44f983d10ee21bfa12ec98112ba253c4b5973b12d2255cae495a1198d04d6201841700aa04d412e82ce849700c4943849c8467087458197251601087610e8b170eea2c4210ec77b2e5d04d61eb805502c648ba086c055021a56640b183d7021a0154132821d0ba65c041a1851a821b0f5c20c8417043a174c0868055245e05bc09a818f080615540c48f63054e4bc2086c0550dc60e3408686a90bfd043608183d7021a0c1411942498eb62652119c135043a0154201955f0dc60e3439885fe826b092409a841901660f5c10e85d3054e25a209ac0b308320f5c10e85d30492092c09a854b0806106c14682a5153a2a2c54c876f0466267a152c41b083202cc10e854b051a0f5c2e98249049604d420182a515b22c4c16e9731163656f439d88fa85bb0874227848d0a820d848078593110d0a9620d8419016608742a583d70ba6113c246824b082e100c15282fd2e450a9614697312b7a25d447e88a7133e2c542229228849310641248a8908361064565840315721c440598ac90d7e) (ReplayFast.packedGroup 6 0x3d42ab8cb30aa215146538ca90da20e04417888525aa543c575858108423312079c0f300ee10da079c0f50f223314365875900ee091c65f8557196615142a88ca9194e13dc2c08517110a244439696410c6e03cc63640f58aa201dc07a83518f2210da07ac0eb07be331407a83c3171e277c03e83552a3d091e3c9870681eb329c07a8aeb01d60d8c4ef823f06a255bc5c7824708ad0d461aa8351171e091c5f9436380ee5af465f855719661dd465385810da20dfc3d989132c82101c636424f86fe0d8c8e7421b8436277a079c40517e501de36b8ca70da61c0412780f300ee3212079c6d918b6093c53083c50dae329c079870106d61b5465a86d3198a1104a4c8827105e1ecc912888508d614fc65985810ef20d6a127c7010db2316c36b8ca70aae15146598ca9049e2d2cae1889110a60e0c64283c1087a20e40fe846e87071b5c65386d918b6093c5a586d3198a1c042ab8cb30b02151465486bd07e2504c07a8aeb2b862224420838307d6310a22bc41d17e5093e38087030daa32d436c8c5b0dae329c3698cc50d7a115c28a8c8508a2085c246824f0786204a127c24f0dc62fcc20e8aea8a2b1b5c6538457025e1b4c66286d918b61b5465a86bd078256bcae386e3049a03ac5758b8f0422546c4ef4457825e151465484f70da6331438085571966160438186d5196a1b6462d86bd0d4a1bbc413882f10521ecc41f8885109a244c96a950f0a2a2bac075821102de018c22b942104f2149c621838307da32145c783c11021149e22b86d918b61b4c66283eb0a4e0f0464244578e021b6462d86d3198a114422b8c8518da20e4b204527825e1c0436a8cb50da6331435286ef07d6321441c846d0e5244c419382af171d0fae203883080ef0e0c62186d918b60dac36a8cb5198a1b242828a6101e60f141c08827105e1ecc91287b1110a244c03b846b0a7e32cc2c083eb0e5618e45f9841d02324122235ca610d92141449889331952157437684f7024e041c293950f0b6e177c26a856506c34f5c2d24077a44a1b6462d83c506d61a843fb8361197232cc29f8ca90dda233403b849f04f2186a220d24518b60fc40d6843d03f2110465386d70a9214ec3838cb3195216cc5c7859708d633143bc91be88d70f14a5580ef15d610a45f98247065a11ac427882b11161a3c1bf4441a48a316c1e286d10882522a1f8c125025629842a28ca88707491462d86ef089e0f7c21b92330d4a1b5c36a8ca707e22e3c1a18285091a0efc15e815703e2048411f838314c10fc665a8ca7198a316c14b824d00e609bc20e83f115d6161c07a904890730f942ab923319661de46624831a45631b2392c4830eb21e543c98791196632fc66286cb10622fcc31b88471072310c575840718da1c44392890f10560dfc11f82471b562e3a418c6cb083a10145758c6d0b0a5724487882b2b5a1b8c0778830908f1b2c31b883915d6101c636922b0e22211cb6b48398b0a441407780f5106329842a88ca688db10ec2364813971e0d544ef47e38fc6204a40ec6d7086d0e8637683a1111e14a240cd2270175204e1e295ac82e705cc0fb906690231b3c1269478901f2bf40c447f78dd60a0403b47ed843647ba3f1d5b3104d1f2e36280ef24de362a379c6f305220efa3cbc66b052219ba3c5c5e900411cee9b182f309be509a0b4d2a5290902a62ea84c7019605a41b380a92cd91c6e2ae92970ac11c5e37a966287db0a141f64713806254ca386cce319ca1dcc647435386a6420a385c9fd13f61dcc4e44709a3b6187c41a800d23f51bfe9d581572dc91bf637a86f3095d1beea9991dd23f506560d0819521351be616a96828dcf33ac676877319291b8e07a83808d8704bc22f91d28d7f0f841f1856085ff0bfc08b46a98c2a1ea234dc3c718251a4e2b2872127e519fe1d983a50585177e363870d0bbe1a6a338c56508e1194616c91e9119e235c8ed87c923f60004a99464f8aca4e82313c5a505d21cd4337457187fe062a0bbd4fb037a15c406b81770f99185616c90f28c1f58d407182ae87f70fec98346038c062b8c572876515bd180e3018b190eda2c0a301c7670efe2c1a2ffc6c7275d15e601885788ba35b040f4459f80c218542594579a7ba17422aac04318de1f2c8fd454b82820e522a1c37b0e2d146e29881e48a070b6c96b44a580925784037447181224cb2222c94f12ce0ccc4ac4441a47e49da21bc3df24d90fc61c6803d2c990fbe22d939087db116cb1b4383870648fca4543eb8d1a1a4c28b43d18db20f641c9413d827a503a1b4d4cb00a90d8e45d882c86c304940fd948a829f049c0a7435b8d920e0441787b3110a244c28b86930e4d0d660868e0e85c312e407042c1897254d2086c10d1c950a96aec87be821b0a9408681031be21adc352837506e617f46a48031019212dc6928dbf09723884717819f28ee1f0c3e2885b240a0b0472095e72e2a1c74b438e5a85830dcc90a8359294e275cace42a5854a37c2086cdf1054a0b4c6f882c1021a0b846a4802b0166032425b84b91b7e388404b824b1c5e1f14282819f240a0d6472096f92e2a35a472d80c72a590d6635283a326de14bc2e38db30d5a4e5493642e182064dca160c2e11be107b630f84df10f5040e70781ed0c8a37c408186ad2ac2033405f80b31ad238840398e4b009e3524160808d1b7e)))) (q (q (ReplayFast.packedGroup 6 0x7ae2d781eb0b59270647a941927ee27049cd49e7826a5acc4f387be954f142c28988b6954b11a42df820c954704dca3a9066953f11a42df8c8e953b1ac434f8520953703940104a93ada23d6a548c4b9151700aca27849a95034704a3790ae94ef0b647694a618bda5b1a3efc7df10310b9e0af9618846f0b9c11b4a19871a06a44d7460f833e066c825413f871a00f411a82e5260e0d0c9108d9d07ea50ec1f793370c1e532c09e813e942f03949444a059b2239a24f7c9ef1e6127ce00b950093e309d442396ec8ab714142ad49efa8de3c724f5c6ed095527a69ac866c93cf476c1a649e3a50a40da4b2c7bf298905d61fc81749243013c8ed886323ee2594a2345e38bc624824eac74d0cdd27167f680bf1ddd270e42b93bc86430c8461a49c18a1a594a4dfc3f9263926f61d387de93771d84505499f85c60fe4aab499d95fa062a4cac7e304ad2626a10836692ff11a4af244a38dd61bb4251497d802e516a4bcc5670a4925d61948bbc92e3024ca32417ba3b200240bd4965835a0ba49ad495f8cde02bc2d8495da56e0b743df49578332419a4a9d0131b4e439a4a6d5cb1d59162e287858a8a2b1d1428a4933a8362062498c02500563cea495c771171924a6334925c91b7181c39b867b0a46236a1b8c36f06e21e8a488c45d0cd2488a487c1bd09ba06649fe49098c2a52ea476c8ed16422ce41948b4491db23b458f832b164d23b61938333167507ce0f981fd03f207d450c48178ad623ca39dc02b093912be3b08767141903fe30f86790e7503ee07f800301f50bde02784d92666000c9ff40c9892e0322150c45d0fbd04be1e5812f11d90a660f4881884bb068474b424183224eecb6941bf837e064494941bfa536419a0dcc3f9034a05d6a5b82d081b70b9417182d32da23d6c0398df31bde0a64150825d0c8a036c7ea92d70f7e476c0ba914523be511c26c844705ee205c40081bf037206cc8a8907d2d6a431a0bac2e305ca5b447ad915705a6036c7ea92d70f86216c3ed87bf23b6010c12e8073227a123c9009449096e01a428284b1095e006c00a801d02ea0ba4334923d014213740d691510b8e16ca0bac2e500e6023c17182d108160fe4208811d20fa40b40ca80d70481036e17182e52da23d6c8ab8073004a0b4c04b87c310b6036c8a2950b26f244f206dc2d305c60b94b688f5b004a097404b87bf23b20c5c03982a10532127c48490c701b605d498981ad121e0b442f484eb0cd9243e17183e907f241f40c8934f229505d617296d105c63d6c0398299054209741698025012e1efc8ec8909218e036c18b801d01560b441f483f920fa06440bc91510b8e16ba06dc317013a19141718def1be64ab405c801d035a0b441f483f9080a104483e819102ea254c4ac80db2425242617182e52da20c5c6fa8df1018a52949568319003a0b4420885d50dfd097616982e305ca5b447ad8909228a243c8ac849122ae187c012808f012e1efc48882e305a6009404b85c704ba44f2488c905283e452a487d6d122ae12dc487807292130b94b6882e322ae3d6c0398909121f237489e490985ca5b4417191591eb6009416984b700ce542cab280971faa1efc26f91db23ee028c17481ad05a20fe483e81af29f6431c8a885cf0b5d2416b68915092071304a85440b85a2102c165454f823a153c08a44a5804a129247fc65723011b8e0cf86e287e31bd41f847278e4e3784ad64345868a5a5a47ec2850cd9239e8a586792361234e8a591b10cf246ba3e5c3c50f9523368ca91bd237645447f78f8505b222b617988a780624fa2443c04f05b24f7a03ec07d2ae111b6195846c910b51244699606910307f4a46487f897243721e6c3cd181121268ab85f722791b16018941c878f1b141e34847875254721e3c3c72a0a44a228cc1910a3120e601595168d870f8436144fd8ed613f2418c031093509ae1ef826a86a31b4c1a8478788a61e1a417c1912829029601280a49027122caba411f89b2047a408c5bb2c2d05760ae967a8fef187c97547b1805a5a4a3cac48f23c913f633a84fc8adf136c2b747938312063a3c8c1bd20cd1cb613186008b4f169c0f4472b88520b3a394c6d30e2a1cca03fc51700fd1c9636e85208e070f04ad746e3836e4ff236cc2972aa103d61ed80f48daf59e4af181fb27251af602793de8d1f009494f45df85b2477496b45c5819e06ea2cbc6db0bf91466007800b23b2476c28c459587524a2a293cf5b26c63e3228cc1af2b2d145e0ca9275206914563cb923b0cd511ae28794e71b3d115eafc858e889f53646cf4441976616545cc44078b724e821f8c6ef0ab50fb67ea80e11fb90fae8d7916f284646c21e1c3171031056e33c82d902b60bcc000920c87070c541fa82d087035c4c954436387c20fb21aac4630cea0ccc4c24343846a0b94ac542479e2606747ab421b81de0e0441788290f6221341cc814c829f114422780b8825f049421e883280ef13dc0a788810a31015603b8055086d03d6227834309190156097879519661e4c65f8791198a1d6402a8c5b0832105c5758bf30b0a18dc39489111162171202ac05501ea2982097c79519660154530820115d6106462d80f5878a1c92079c281279d015610d8557196603cc62d841900aa2bac0978133169616cc654859703ee1544653858321c903ce0798b8f0786) (ReplayFast.packedGroup 6 0x477a653c1b7035e3cba442c67911092f8e32f87cf0e6a219ca7f85ac8b43123c04794ef0b421efa190c32117c532560d793fc846f069c11b4a019402268a1f7c03b046a0c3c1a183ee992750fc8294c9185c60fd4b874bfb89020b8c5fd4c73ad8e583caa84c6d80ba552a25ec8b710d612f21e2d1db07892f8e5f18bc098b701a449b4c51809649c25f1d1f517c5263e18f96d1131d30d6b58807297ab54340d78bd482bb02d400a815c807f00fc57a4c2ba6aa081a613d6d1066d198637486eb0cc1168643b85650b42507a215d2150a5e10aa611d40b04ad307e73a808d1ded30760468efc983706b49e44c19837e52fa60bc9d70c85305614b933c85431bc41504c1393ae126a608c52f1361302e0c6819325ce3caa604d5cb13ad301e0d69268980b00f454d40298052009c80e4c03877258fa156d341055a4d1a600c7912ba12ffe0348b9e97fb1a8492547e78f821f9cb229474885701044d84401834a120417183f917f610ac36f84010e6508f611e82ca97f70694b054bf992e221925fac73526c12f967c78be51f092fce02e85330a5e17425f8c5652c3505de0cb817697cf017c0614be58a5e51625efc83b0259000e0de800287ff012c5db40e992020ffc0744bdd8ad60664a7594c08aff15fca244bdb83960652200d4c708012f6616c824a97af0b64025809697ab4774a20404b8f8e012c3df455f8d3a1aac290855e97a750ec910485faa5e367a3d8c1a10e424d2c3d887c509a2217a1fec3fd0e651b7639286dd09912ace23e8473077d000e0cc92cb00062aca57ac4b12aca2bd25e8c60500412ab60d2822492431364490439187222ab25e7c02f2ab12f26a2e8098978b224ca9b4b3585b62cd49654bc382be06a4114459d9b2216725ded5ef24e1012e41188df23b6012a5dbc2d928c528361578a0c83df4e1c0f7459da9721672051c791014516761e8859c907750bc41d9618910b187c4424b99826a0ca44534b31891e2cc49b14b8f891e2cc4b884b6f8f9a029a2cec3f9085d0f162ce83c496db137455c4b6b83460882238c7bf0f8a11c49028b658c5a576a55cc02515711c9e36587268b3b242c2ce9440931f0afc4c74b63aa1659f48e54b5dada239da5abc7a112521e7a5aac72f10252d4ea8595410a5a1cba4d6cbc5064e2f9a0e4c1c907ee26b25a5c61f2c392d162b2819f0b76548a59ec2e9167706b40dc4b39804a54aa59bc1470df12cd6007839e827b007c09e4b338e3a121440946e588fe11d44dd444ba7061b94290404b85b219e430f82f309be19440ad91fb1216247ca2095890cba09f4306804b08964eb2598c7d503d92bc6578921b19252cb626f942496575144927950c964f1f04a774b21abae389a1a0c34125ad2c7e52d806917092c6e58d89ce963b2e046008bb29637498c47e4b1998421d9c5f3433fad920cfc58c877f0eda33c258cc33f2d92327c3b28c9a935b06940c34985995a31e43b58cb286ab261458c835513592c664e68327136d275665d8cbf0eb632f23a7cc7f0ef232f22e4c7550e9e0e9434f926c8a571724295431b8636275258bc77d195d086e0ff821a962b024c58b413d802e04f2579c77515e52bc63bb8af0868f1bc41a343c3ad4e0f0a3cac3af16291c2604787948daf00d436b43c581221c2210dc3c50435093e367824e962f123c9bb47f78dd61fda1e1c673078507b604881ec962b0ee499f4b138dee5cc2587d64721a526b619489ac961b4e3c0f74b0b87560eec16149f38ef63202190d63906422dfa280c9f3135d04f6280813c96130f4c13749db93b6277209ec13d0a6d2bde57b8fdb21a206bc8434af78f223edc0d88fac941b015c37a84c50b3e57ca4e7caf7139e1ddc3be8a0c939f273c3b789d095c31dd457049bb8b3e1bf44dd4b07a6361d7c3b88bb6941f4c4492d93990efe283a582c96b12c21de44ac4afdae8e25aa503ca0714161d6c5044afb99ce33943b08c8e9377501ca2283be8cff27344dd8a0889fb19fc1ed84fc95f325644b4876712d923f647e8af90efa1dac5074af9940e1d9c5054af79412281c3b989cc95eb03a40104ae18ef61e046504abb99821dec65e4a8995122b8454c8327158d2a26544832b06522a32544ca8906662aea386c70d15ea33a43be8c9295eb1ddc3ba876f19212bce3c0876919492bc63ae8775192912be67c84af2d8a273a124c99304922642577d31b2e3a2e82576c0312b612bae5828afb2e6a2c5a4edc9db0eb6277a556c51f02311b9e00f9542818700f4072935301850ade37382b719d21d8464846f58dea553247ec9cd139e1d8c4e94847a2963d6c89e8aad1fa913f642384fd0585116e22f845b0cdd13f68e988fc868f1b74918433fad9248746718767191d043e1a3810f067e13f43b78ca295c732c43b78cae9133067444c4adb828e010cb7445b383aa1d342d94ad795ae2dfa126c95512c609344a7412f83f204ba56cc45f290d2b5e5d1876117492b560d4925695a751bc7474acb854a51d2562d1ed2b8d2b060cc856b258d2afe14b806a9573010c37145d18ba202d255ac0d3004124363fa87f30fce476c4864ab380124ff2558c0572dcd095e0178fd904ae141498548999b3e22642c5444f8a1e113a556d07d22a22aae0cc88efaa3253020a8c03d071a06a40a888ee850f0a1c15e4aa98a3a158a3c8c1b70f21)) (q (ReplayFast.packedGroup 6 0xb643df91db0e9a340c33a90f721ce143c3d8417585ea02a4664871305b2229c3df82e923b6511c0d68d47031a05d40c74d4781523324389848f21ce43b4238c50f08e24fc2664c48f218643140d0850f27e25314238c56508e11ade026887d05ea351c8cd84c71ba2171c66486852a5a1d1429592d31a8a16c43cb866f2dfe19ac2d6813b0d6e1a8437994210a42343a664d2a90f8a48140cd8cc9231a3756b4e919e9993450c664915a9ba34aa43e29205231a584c8ca4d4f8a1e5b8a6a3c87d1a8e4aa43df91db288e06b48ef82e900624ffc4ce90a89a8f4aa43df91db288e06b48ef82e900624ffc6a385c72cea1d340598dd127e217b44eb803b2b9a353a6e8c99d21351d362e3874c9a8f00c49ff804f0702428c8d393f11a8736444eb4d3f815243ca17ac09d01c21a1c06684b705e93326287943c90fb013443e49218152439a43ecf1d1f1602a479f86711efa33242e38d3f0cea1a147b9819d0a1e3d6c7c785bf08d21c84a1e889b112621f449087350f0534fe7b98f7d1992131c1a48d450b8e4b4c0ce850f0e9a224ca1e8d491f1e51643a285310f2e5bfc1df94211a33549c687c7050ac533267b9850f009e5c5c7c249e999921b74672474d809e13648ed8863288e477c0d682e913d119c634380cd098e0bd61a4838f01d30c0c90493610bd21b82026c04d1dba013477e8671009a03a43a68e9713ae0bd416d957a85eb3afc17a8ec08e9b03a4338804d098202343a68e8b1d123a4c68c94830f7e1414aec8e950a5e171c90a8db30aba017c648c3e502dd1d36026831f1a1e19c40748c9105b617dc89794830a0a1a1c26086fd26c234fc776852f0b8e48546d9874d0aba0f94a034d3fa50644647524c919d82275c9f8404d8ce201348968523098650fc0548989a1a645dca21916e8f5b4434a21910a809b44b429184c30ce20134a1f80a90deb0a7487942b9ac8e44ba14ed1bb288646ba026c0e90ce20ae48968523098650fc054804d20264144a219048809b02a4a1f89d700e60b6c89790e7290a1f1c40487ad0f7e476c46e82db225e127c37a91a7097e38c426e838128be21a40d9800b009a0bbc1cf829d10651bd616d912f2295150688196f720d50bd62878bd88573015c37a912d09860c7c0668687020613d4a1f8533071e49542a0801901160ae417a86e10cdd19c673b8f691e3a130ca1f80a91f0a3cfc6e08f7c862b35dc648898881d3572c18a80e91dba3bf42608ed30e261efc8ed8671242a01046818eef1d2e2d9616c850f1e02283633e87b08ce33a5c77a8ed30e261f1490287bf091e3bbc0d0850f27e22d9433840e9a25a14cc02b86f5007603a491c8a0c9a6b40aca2190089a67454486396f720f90d0eb61936e862b39dc01d8057225a1bd46a183430a6634fc18a434380ae1bd489684c3015214cc69a8d471b8234cc1a14d478a6650fc02b86f50076351c18a4d358a66015c37a803b1a6a0c526a1c0570dea44b401d85331a860c526e0d5d926cd0c5650680e9862a03a495f4dbda29e19f48dc4db987ce0efa6dbcf8f2306369c82d4ad58ec63202351c01500362b54a0344c98d4613226d5d2052e29368682d935d21593676281807295a70264a628ad3204132ce65982289b374e341624d938db6491a6a7d64917a50d0e1a18bd2933b0fe44ce4a7b9d623adc2479202942707cc5098d4f14f5362e3ed95e29b070c9c4c54d7d9f0235c484f8241232135ee857909505b22f226bcc4c3272d2b7e8da8f810e2645ca561ca8909e62b7c5618327152935c68da82d91f01353e0a0820513c935163a684eb09d2116c2d84d3b93ae45da698ce691cf634960d788949a0b13b44c54b43a14a0bdc8cb4af7a60e0dd409f48958326179444a8aa4944b426cb7b91a692f7027457b8bc9210525ce1be96950e7d25be4bd896f066625ca143d337050e02224f2ca25168607fc53f411f8d0a047a4f0c9e109ce2792681c5cd0e8a0b14b5185b0971f0c0c2c485e9241126f67578d031a0a3aec758804b1211238626180572c2923660cf82468c0b18146394825ae7213cc575431d81ca51ec18e83b9137919862b28b8e87ff066c01682f309be19e416c8bb70df620943e180090cc21f6c07b836b07fd008e6bc90391afa19445eb815b0bda008c9af82972575209646c88e111be1f0441294cd28c20262687c10d1a1d3466a7794c51d1d345e20a818a9a2b067c2cd4cf985d255aa678d08927fe4592676c9710f9a51aa675ce011c0a2f5c89c490b9c12381c5eb913a8c7f0bcc30f8679121618fcac4833929224a3c6cc439b8c3e0e6a5aac48b16a916862dd85a0878b137c1e24b53abae2d4a41dc83b03cd263e031898e97bf069c5ef412f824a04ba674c1512a89335e017946c8147137405145bd8b7a335a673c23927cd00a601580288f2b0e9c3ca4cd78cf6594236bc50f0dad334e6fe8df907fe40ca668d07f026e4532094c1290f45333e9ae8e988aff123c017861f05b617dc2bf41698c3e0b6c33b816898a35c2c32288d318a200bc666914b05aa55ca666cecf1de2345c68a8bd698a3448c8808dd71baa31447604ccbab3645e2663d18b0ae63bb2329d39b0f7e476c41a8653247932e66e08dbd21e62f5c8634cb59b6236b486a8bd7218132ce0a081ad004a4f6a654c10d1a7d2dc661e8b71066630ca5f1c04f17c6) (q (ReplayFast.packedGroup 6 0x434c8b7930f230506960099037002645dc139804d004e004c22788bd034a22f426e913d22de422416c81a105fa2cf41c241a58baa1374009804d019e1a1cac99529096e1204266818d034a0d4c04a44cd99660892243d16522de4f744b2444f80263da2139c01304e645dc026801300860e048694273809a004c139435fa2da57a486742739ece3cec56d8f648027004c82b8273002601341af844f0fc23e2a227c5cf091e010c04884b702ea167c7278e4b0a5e448490a8f8b0b6646bc0ca90a91376055c28794c527e2035c35f85610f7e1f0c2f683d90fb6541c122807286bf09cc009804d06be010c2278da7265643a2227c17521e646bc29792a90f8a1eaca2c87f9035a47848e3435f80263e2a139c01320ae004c02682731f1646ec45e84dd215246bca6281a10f7e0e148ed81c9835a07249ea42739f1646ec021838121e505d625c919a8027004c13985cf03e205d4026802b00863c74046835f2082130429791210dfa167c2d99049205a54cc6c390050f7e1f140ab856b0332476c90281231a0614149a6905a86bf00ac26c84b9205a54cc16c8d851b12279a139c17500260134031809d0b8e09cc1af80d1089e0d0c820444f813a113c08f902d2092404cb4e8db6889f018c06884b709ea404c81690490d0a5a7482d435f813a0384295955f209212e4a5f90410f8a14bc90287ab28b206b482d93f5070909ce78e8175889e0d7c04680130b8e0134021806302ea143ca6293f11b4e16943df85ed13ae12dc8ed8d03090e14bc90a859f0dfa16cc00a801d00be0b7c1df81570d7e15841ec8272890f45143f2919e82eb113c1af808d0026171c026802b00861334260852f242a167c37e85b31c5e452ca0381572a661afc09185610f8e1f0c24383d910121eeca838174899b02348c680ed22950d7e026844f0026171c0218063013a0d7c28794c527e2369c0d087bf0f8a275c25b84b923b6481468184cd0a5e4dbcae580d10cc613d2266d0dd287a467a1afc5c700c602741af80d1099a0d0e260852f0685133602184cd2656439a266c4b923190d7e2e3802b013a0c7c0708687021a12dc25c92d305ea4634aaf936f242a13d46a28147255214bca0387ab28b216b43e286bf035a46cc33487f9070a082410387810ef21334231835f2565113e009804d0b8e1fec7be897b098214bc90a859f22421bf42d98f311a9215ac0cb940702ae1afc2ae8561090e1c141ec8f8f2a0e1c847a8844e92f7171c2d28f72929b1a1ca9447fb8026171c0268f7d0a1e25342c98f3f2abe051c3d58be5035a16fc3fd943c929b22cca1885a521b922ce25c8f7283b30764ae645a589724ef499788568027004c2d2905090fb12e42bc45a580260134015804309ba3c7482486e3121e14ac809902d05b240141a08b3d05f914ae046901282ef2fd42d24013891e01340218063013a05dc29591a70a1e53149f88da70342004c3e285f50bde12dc25c9205232a390c720887d22a21f948df86850ba654b406881f1166616442c785c30ad2159ca19487da34e30249f847e585b22832295cf8502ef0134015804302ee22f41c094bd05ea452ca99909b0f8e1f0c40487bb1b2205d217ac08d21cd05de0268f7d05ea1a140bb42f590fa143c26e80431f1e16e4349975711263cc48ed9281167a47da0e4c2e9037105de0268f7d10fa175417a850f00c63d6c2958d4b1a923dcc26087e5090a204c0e481771e610726242859f0392364409c815713760afc21296588fcb1f947c742f590fa033c34384dd0baa54a4ac984b7277a0bd442b88632412181ca9a91191e5521f656d8f3e8fcb19f439085b913d114ae25c93dd138511c625c8f7085eb06f43f2417585b200ac4eb96d100e64e145ec40ed805654cc3e187bb0f7e218c8ed82d90086024426c88a7288e37b417782eb025600ac247837110c60b6425c93c7026a4f846b784a301da0a8c9bf404d82ea3b740ba8efd02ea013423882f50a563ba416c88a705d23a5c77782c516c914ae0ba804d1dd20bd423881751d2e14ac4598ed28a574aa43df8ed30d0e1d3217ac47102ea14ac74b80312a66123c77a82f51ddd1e66b4e8efa8a5711c40ba804d0a563a447668ee7011a3acc6a78ee48a573b4c02784d90062023429584b59d2a3a240db84b527f914ae046804f0a563ad428781a12dea2532295c3811de911c673b817582ea45fc026817508e214ac05490d28a573da426386b71bf637fc89b903322c25314b4e87bf22d6476c43b85d30d0a54b4313852b22c51ade0f8878d009e1adc89e82d9048202645e487bf035a476c8ef8d0305d245bcb4e899d211d1ade02781f10f1a1adc16c824101322f244bd87bf035a476c8ef82e913391ade8128381227519c6aae9409266250a2238c04d0ce105d6026887d02ea11c435b47258d26125c9c0447188e23324820452b9a8a1d1429592df28b21e5c9f594210e0a1e6439285628c4f13740db85bb0aca189ca2f4cc9a0ae013c664902d0e261efc8ed8d0320b65a748244cc980621ec416c86bd20a11ec602784d920521b8c815447188e21ade054901288e3027407084b70d0e03342389043207a53bc0cf838f06921f148238dab207d11c601884d9009e0334343834920921b8c828417590fa013435b81750152437217ac1a108e105d669f82f502ea02a402790c70e26) (ReplayFast.packedGroup 6 0x6f60de8ee9231a451493882d90f8e1efc3e288d523b648140e4946f212215ac0cc851b1ade41bc28ec5052cdd146e0218d0326d21c84288d2d9270107268a28ee924e21efc8ed82d9232a14440e483408a2302747749145232a47fc16c8340837b140416c87130f7e476c3a694470af206b425c8ef5037a4d747544501a29637cc6f78ed30972237403980a50f825304173907c846f03a40098237233603a40098501009e13640188310850f454c8a68ed51572432211bc23721ba3ba48a2851b008649c416c87bf27be476c8ca8d9b25bd08de14384d909fa08dc16c87130f7e1f0c8ed87bb288e144443e8eb88a23013c26c8031013a1b8cb828ef517be2414b484237a2a2431c55c8ed2830702a400980e9171e060c8cd8183013a14441a48d45046e146e86e918d1baa451211bd4b9046d144604e81610a21145643b91db0c4d144686e91952dee4242188d1af23761b8c879418383060c44280c74d0f7e52fca5c86c08623060c02784d9006202740b083110d821e449fe418383060a1e3a687bf29720dba0c1c04f09b200c404e816124924ff4b82879121d905862638163007203945ef81a702c2060c66d828689fb452c8d3888721cd133639085bf267112ce2cd8d1512ad11ee860907505ee44e2227c19f12ad111e16c82db21fd10d60188cd129764fb45f494c120e100dea4188dd053e00da1fbc0310e2652148359101121e440a1e7c09d2d5a1ce21b7c0312a663062188d0ef168646a2160d099214e5a7483d427fa1aa45e48b88ab91dbd084e88a84b91d81060e1fb845b0305048e0c6811f8a0a4c22074c01301d2047c09181ef8982485400a801b02be1754297856106861eaca2c8213248a0452091c01301d2057c2ea85c5024602a473b8f69015211ec7388f510621048e08f80e90baa004c0af81ef0d0a09fc260852f02464dbc90a85610e36147c92392452a0d09fe0f786850166004c07480a902be06a41c8838d02a2113c13f8d41086909fe0af8a1901a659bc2828e71047e02440158f7309b212e49bd849910ae218443187bd058209fc26c88630946476c1b791df288e01b46378447024a0f3c2f1444f802605441c681a919fa10d61fd8bd305ca1ccc23e843483df572c009803d023e03a42ea80a925a607bc260852f0b3e48542d982df0d4507beae58013007a03a408f80a905be02a40af81a907220e34b1a962f24420fec27e85150e66599a08fcf6901d2004c0d4811f0baa02a40f78601057e3d447be844f09821bf423d8a97173616142c18ba9172614747c285b91a923e3c2f5872e88f72d747ad444f9ea239c473b8a9306232a447b941ef81d2004c0d4811f0baa02a40af809d2c32054450c801f06f24884b1a81ef06222c2c55982228377057c50c8379003605441c6961903520e442ea80a909821bf4259859f248e2acc280822325320b0a08fc0e90baa004c067815f037503a67b4811f01d2004c04e844f00c6034423d809d00c603441a184cd1ee50d0e2e38342899b010c25c8487ac5e58d42f68297151511ee0318f510c020afc549898c889f3e2c074811f06c2113c3428f3f1efa3d6c79881af08f5113e73b809d0692351411b8f3f287e3d6c2278f2b1ee234947bc444f8e9a113a11bd4590a364b7a08fc0e9090e08dc79f809d0d0e0794343811f1ee507962e384c12b2648546a2805f03ca1eaa08fc4b90e9a047c227c893089e3df211bc0e9090e3e2c009831f021a171c96984cb046e3dca265c5c701ce1304265423780260c7c08685c70d0e4b4c266802b00861d343db885700de480414b823700e513362e380e7096e12e47b984cb8a5e48d49b785ad2d3e18443a5448781d21a1c1a58e76827f180415f89d7120a2a5a074cf3f1f0a0d84653809d03ce03a403195e90f9a4b8409f80d11efa16ec4bb85d3089f3cc47c585e51f1d05de2479356827f1a1caf487d1114a13747be85650b7605da074c013013a03a409f8e7901a239d47358e6f1ce606dc2dd94b903ce34c42e98976827f3cfc2638361194e04fc7bf8f5d1e663e1c6a685bb0aca064c26e8917121a224c552820d2bce3e4c231871d0d0a174c4098671009e3dd209fcf8506c2329c04e81e700263df42dd813f089e3d443008b4d0ba63cc423dc8951f1d113e57b962f0d3a11ea09fc5bb0026043469e8f27032604fc7a389170bee224c2f2915b0ba618045a64361a972004a074c48f0026024404e868701d239e473a8e6b1ce613740db85bb0aca113c44994b903ce39a40c985e52bce39ec38e85d309062d3c3ce862b0e6a0d82227c4dd10ee05da074c6870026131c01c8163019a54b46bc80e884e717fcaf341a5813a0b82026c1af1549004e009917f002640dc139804d089e009c0d280130086172c24384cb0f7e476c2669165098214bc37e859f1a0616cc89e8e0f22de460c0ab87e50a0a048a266c02709961efc43191db0f8e23542c980430c8a0244248874d23be511c1b8868509b244f4708916f23060b6417587e526e24e0428485110c42188c43a8871111e231ca90927b0955132ea6295332271121e2e580cf0d0e13d4ac984b7090d0d4e0d684ce84e706940268063013a171c13980d10686004c13990d3089e004c35b916484e7113c0268027002606943c680950f8a48143df91db00861a1c3a691651a061eac0d683850996)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x476c16c849f1d4a331c9e093e500160ba4910970b13ae0e7c76040c39da23a845558ece80ef17540af961f0982068ca7286fd13760ea4061894d0b3e15cc351847d0712046415f91f107cd0136052809d02c201dc02680d1068501360528077009a004c04e84c10d0e1bf40f28e0f099501de0748161009a01dc8bc84dd04fd01de074804d00ee02940b0809d01a2060c26081c9098a06f4868913b2d3a45f20dec0e9009a01dc0528161013a03440c184c1037a072689c835f0bbe45c20c1cecb1d6213042628ed91dbe5a747714077809a45dc0748183014a013403b84c1037b5be4869418381d2013403b90cf22da06dc26e91191a2a0e1203bc0e902c20134052801301d63ac476d84c1036e3b640cf85bb2dc6510caec87f31126083410495e707961b2403b404d82c202940748013013a130416081830392034426282a5050e06f436094bf0f7e1f148ed87f9180246a402690ee850f0a9418391bb01ca0a9426e96f9050e18541a081ad034e55f2183c043006246a426e8310854b3b547788ebb1dee0a9411b41c9813a004c07480a50582060c0188361039213dc55187bf23b630048dd41c98026029404e82c10306058477b80e902c2027400980a505821a1c1b082f503922aac83342f58a023ad2160c4c10dfa0d0c2bb831f0d0e043426581e48307029426080e902c2027417a80d1098a0c1c1b787bf0f8a476c90284a3180243b41b787bf23b630043e287f9058206446998183234d128e74f84a320ce3ad41c38eb689471404aec84d0860f02942608161013a03a417a80d1098a144418390c705b21c4c3e390f72926235433e8d91182d0c1e02184c1098a1454a7787bf23b6128c1834515808614549ef91a68a2b0b6416d8d912201144605284c102c2027407482f501a213142888eaf1d6a3af416c867d0e42350ca334511814a13040748eef29de1efcaec87991da11316342952c85eb03a40188161014a004c1b084c520ce3ae402182f5121e43b2262c31f021a1a1c260859f0dfa1314021924909ee5c14a5f96f90f7e1f1485191db240a179405091bf05d2174c337866d0e8e1d0430889bb28165a7c3828aa90d7513163438e9f297e1efc26285019dda5bdc75244d19df6569498744c58a2a3bd20b0c0a501d205848968523098a50fc4c4447b8dca2d52026d0a5009a470a0c1d705154a46fa0b0c0a501d205848968523098a50fc37a4161814a004c074818308f6058438987bf287e13dc2689067070e43b2268c7130f7e47643e3880905b21314a1f95d921464d4428c80d309a113de51290e682c32ac4275805700724ad40b044d182c600e40cf890113ae095c039447b8026029455884eb0306004c052809d287e211c6f88161813a50fc0b04307a18e57648a84183814a004c0668ab0814b02948b280e9014a060c8bf847b0152004c0af85d509ee45bc16c84d90d0a19d43228edd2306009493882fd0e424adc3e387bf0f8a0ba426888d523b6218c9029381288e06b40dc9089033258042c78505060e12dc2b192450352046227bc687227911ee0c186850d0e02948bf80e9227a45bc869969d230502960c180e90026029434386852336451401895330f8e235416c919f231a4e042f6962f13ad04be0969092814b060c052801301d204bca37868701521a1432284f722ae146c8d78efd08f642a227bc01328de19d40748645006214041bc82d92a6612e43e387c51e023bbc754902111aa4814390856b0a2104be34380a90d0a19140979157009e00c48d791bb1dfa243c9e390a905ce01ca097c0a90cea00c4280837905b254cc25c87c70f8a3c0477a8eef11aa481439240a583061a1434380e90cea004c322812f014a13da28dc4b91df9029628d837911ba431c6f78df31da6452c59380a48a3712e475c8f011da65a7477744fd806243cc9ff90a8837b41fc86496f722a504be0c180e9002606f400980e9025e13de01890f327fe52e4854412f802603a433a8687098e171c27b81630e2e013c26c8031091e02cc075809105b254cc45387c70f7e0bac41191db10c60dc4a2381ad09d616bc97995cd0616148c14b82af09560cf430089d70dd604bc4a144f78062431c9ff84a5a97241f20dec6750d0e1a140b1804f09b200c418881bd05b254cc27e87c70f7e23548ed9447094643b4a4987912c32305a251d69d280646fa23dd3c7033227021bcc04f09b200c4247809105b254cc6b787a9114e1efc36685ef05d6218c1b884a329fa26d427b927b0fee230c95b88350e1e22da11bd4ef1211072628a963a837b013c26c90c722961b8c8a841838306383c1bc818301d2004c086831f046e06f40e48e2286f303a40c1837306f2004c01c8163020604540c6847b1c2a37ec05482d91792365c6d7447b820652fc3df80a923b60f3c16c8e211b7e1d3435e8e408307060c8b2818322fe146c23d80e90306129416c852b0e9a1efc9388ad31db114ae074851b08f6060c252804f002645bc76e9177004a49c448787bf2112476ca2381ad26b9146e5c7818322791296054847b830603a4009847b21aa459c8b882f72972422a23dc18322ca11ec0c180e905b203a4869916f033e56345e487bf036e1d348bb447b81d22e3c0c18013297211ea0c1cb8f01d2004c0c18237037a466c0e4d1571dfa12e49e3857900e6129416982350db1) (ReplayFast.packedGroup 6 0x51c0358c15072906ce2478eeb1a2607b40a4c3070bde17d42b3856910dd03a606695f7056a541c045837b0a95034e00181cb0292034c28791b481a7052413f81cb25521efc8ed8003005a4684a2381ad27fe000c95487c3005a066c98487db0f7e218c8ed848f0122136402781b306a642ac07480d3048903a617782eb1ca2024407480d381a61632074c7a30bc203a20a4c27f05de0bac00181cb1ca24aa43e287f90f861efc43191db091e066c016809105b20bf426c804f0d7a06cc1a09309290617bc2fa835301d203641af84ab0a4a2224448888b116e20f445786230292119c41a820f0e1e15a42e0867d25710d7e17582e91ca2024493d8315118620d445b85691afa589489243538dd627aa1a0c50f0006072c8d843158c42188ca3e4307897e126217ec0030396467213fc1cb25521efc8ed800323be46720e5d2a90f7e476c48f8bd503960b6466a8d912125072e95487bf23b6510448f87c71046466c17986790c8e0ffa0dcc67726750656a5f87bf23b604e69ba956a81e3187c16d94830bee480425f850f0a2618f4320886b0cee1c3c47c40e98fb61e9c07c82310292200a052c61f05b6520c2fb850f0a16144c31e864127f619dc387822f2bc902862dd8565036e2fc432a945e813f028409c827f013e03a405088bd027249c43df91db2ba206b426e82d905fa0ba400181b92155027e00180a10272027c8de40a1813e000c05091bd01e20654b5580a1000600b48d891c9014a47120cac287014302840ca809f22a202840ca80e9117a41f405080e909be53143df91db247a0ba40d08b3b0709065607484df298a1efc8ed923d05d206841c281ad0baa018c067934709020b8c113835d19ce5382050c4df01d2028491e914b235e0ba40ca934700e5065630f85d501e254a433a809f01d200b416d91a7256e22f438e8bfb2135028607887cd0f82452c01696ab012a10040ca409f8142137c04f85d501e203a4021802d060e54a48bf86750c3e072c91e865f0f9a1cd43e085b117b602520e5c2e901e20c1c04f96ab000600b420082e30b1206541669565012a072c3df4307813e0c52076c00323610286183809f8baa000c07880e906be0d04a94809f229e53142d287bf228e476489092692de6420204fc35f0baa000c0748043013e46d456f80ed0f7e46448ed91d9224249a40ca8353213d027e1af800301d2010ca628da70f7e12e48ed809f014206b43d5919c813f03a41b094c50f7e47648ed804303420d7c001809f099e0dbc89090aa86df5ad46bd436181d253143df91db1b4e12e428781a106be000c1c2923d035a0ba43d591a12906488488d435f81d2010c016835f0df60d821afc4df06be0dbc09c914c86df03a402194c50f7e476c8fd836189be0d7c2ea80e90086452ca6285a50f7e30448a2435f81d2027404680e102ea1eac8d781ad03420e121a0c003068245641a1c08d23890d061a0800305d246c49f891c52442275a1a0c675000603a401691b1034253142878da70f8612e43ed91c5233a0b648909555215601a4a02431580060c548c080e909be48f43e687c1298a04e489c4315860e0bcc89e43078006460216fcceb22e5072e8ec91db0baa000c1f484590b6206b40e59447278a420a152c8831f910a1e001915884ff000c8e2413981d204e402191fb0f9a1f040ca9610827303a402191fb0f9a1f0496b82d3027103c600180f1096e03a42ea84c122ca46048b7827f24d65312078c0e9096e02740708da7000646c426f80f105e6452a13fc4df012245948b7917709220684a6285650ca503c6016923d0d1e1f343e0885901e252fa074c0a901d23b72136c1a108ad06f666680031de503a604e8003015206f418f808d06b2038469684b70baa5aac28d8eeb1de203a477b87ab0a5e48549b781d50b5a220ca0340e98a1e03ac2c9856501d106f60548ed3037a07c4016826d2a660b643e387bf11aa208c46f83c50c7d09b60548efc83df5a2448f41c98bda150c13641bd815206ee0018efe834719e419c8d992669060e208931d0355058614f82d52afe192419a40e99d323c0c4028ef68187259c2148a08814b15940d08721080d01de0a08abe809b35dc11c83148027051c23493008007004c052804d03de030c02680a501d2004c0018043004a05848bc9171121e01dc8454161818645dc1b080e900060094021804d0baa0294260894d01860584487908882c344e45de90848007004c02685d5014a13044a680e90ae6030c76d8edf1d963b6426e82d900ee000c75140c38026013405281ef018504fea1f803d05be1a8c90a40c381d201340528013018601dc09f91af008600c4854890f237504fe07480c302c2004c052804d013a01dc0c190a3033213042ea894d0ae606a40dd813e830703a406181830e261efc8ed87c711aa0b640b08013014a013404e80430062243cae881ad098217544a6815f01d606ec2cc89d7270236820c1c013014a013404e84c10baa253403b884682c3004c07480a5009a030c03b81610e261efc8ed91a729f6426a0b0c01301d20294026809d098217544a680c300ee010c83c914929f61f343e081bb07ed030e009804d014a15cc074807701863bdc7788eab204223ba061c01301d2029402685731dea01dc2b984c10baa25340b080c30e261efc1c38ea882c315cc06187130f7e)) (q (ReplayFast.packedGroup 6 0x298439d42dfa6c653ec8a441bd814e010c1fb84348377029c0128137013e06eca868ceb22e106ee867890921850526016902c81e315946ba40a782923bdc0a48edd0062027c05380a11de1029e05381491d75029e0788ee90376057c2ea81491dba027c05385c51da9029e2ea815f09821c5c01884df005a0bcc0de8ec727da1efc8ed93e5014e3aac0d68cce837b34ac0af8235037a3aacb788ef0837b00f4b0f8be7153506ee0a4802d1d31052676e8031013e00b40a48cff1a023a545eb8e8d011a3a240508e928293027c30f8edd0062052468d8d1f17ae3b4460f8eb71dda4b34a5c8ea68293027c76e81490c3e00c426f8091037626f40de81772de21f2438994851d520b9c75f41bb8062023475a96f1045d052601896f7014252e475240f19dba013c04f84df005a00c407884b51dea027c0a4861f01e2013c0dd8a7b045f52e483341bb829203c4018804f013e137c04e93ff036e1af437193fd05b60634754921710763b020a4c0f10062013c04f84df1dee3aec3718ef081e3027c0188c1d014b3bf46918ed31a4e2f5a04fc0032362000c01690590006027ca5c90aa806f0b6401b409f8376000c0128043121e46f2044c025026e1f0c3dd87bf23b600b426c883905ee0d34b484057a0b200b6117800300ae0224770800305be027c05284c1242a01042e3819b005a137c60393fc813f0224117800305be015c016809f1db23b6c050d47501421efa04fc22f014a130400182df00ae0d02044c22f014a130400182df00ae4aa43df8307013e022477995d91df1027e9b28ef081130294183800305be4aa43e1885b0f7e476c3e388d50f92123c1178057093e027c0f680f102923bb417a80891d81052600182df25521f0c42d87db0f7e08bc05284c10336015c24f95d91c7e347c0a44341805a3bcc5658ef8860f0294260800300ae027c075852f0b8e485402f82ef0d6a1a842908db319221572117c003014a03ac117852f0b8e1eac2d682eb88be0aae260936f0a5e1bf435682ef1f92549c9648db2854b13049b786fd01661a24152422f80060bac00191bd000608ba0a4c02d0a1e05249f8422f80860e0416f40f7a64e51d202bc003045e45bc02b8073045e46c416f92a90f8e23543e4822f235e38c471680f6845f0294a1f82df225a148c2619443237a0b7c01694750f8e235405284c3225a148ca21943f00ae0aac11787ac85574fc44eb91ba845f0294a1f802d22f20b6c48580d3199503de24780a52ac2181c031849f0c3e07b416d94830bee2374320822f097e1c3c553886a80af000c052943f00ae03da14ed44322e503de8e29181237a52f48d84057814a50fc02b40898c5e517a02bc645014a0b7c95487c30fb600ec02b84c301ee050404480a519ee130c04e956504eb0b9422a40f78076029414e95610bce015c260956505be066c01682ab05a609d41bd8ab501ed0aae01680a505be066c2608cf72aca026c3df91db05560c1caec890b22fd0c1e8b6971122710aae01d80a500ae0aac55a82448557066c016809b0f7e476c1559711234d0aae0528cf7229503ee2878d9f258a03ea14ec2df014a130417782ab0a460a7217ecb23170e07f45be429d853a0292155c0a5060e558430c8279295e474402b82fd09820bbc17582df03360d0418f80cd23c6022c4eb86010a8a4c244c68a030a260aaa1a0c0a500ae03ac1a0803b2c4a2bd21a0c9d70ca24fc48a5430785fa0bac05284c105be3bd46e08eee85fb0b7c95487bf014a13048b795d922ed0bbea1684b085d70b7c175804309be066c954838507021efcb8291db26c606548a842eb80860e048bb42df814a130404f90f521e6137c86982df21da14bc2e39215008226c43df94c521cd0b7e04f94bd21cd09fe0348bb2848b00b40d093be836733e491e40e980064382052c003013e029407490f482b3000c86b40e981d2029404f809d21ba434c17081b281d3027c0528eb9014a03a404f800321e903a607480a5013e05640d9d0c721ba072c869415981a60334052809f02b20ad486990f700e643ccb23867705b628020acc09f014a131c066808b02da056472f831f06b2370c17195fd19ce0efa074c0a501d2000c2f6809f005a06cc9f88cb521ad06ce04f802d197206ca0e5c615115906ce001809f21d503a600180a5013e43d4052809f21e6027c06985ed005a03ac074878d21b2433c04a880727f103a62f693f121cd034e26380d2814321dc8ed84df0141034e066838e814b034c05280e9005a4aa43df91db23be0ba4ab58cf081d302948b240d3814a03ac07481b301a644da0d9c0e90006029401681b305be45c20d9c04f005a51d43df91db23f644f2074c003014a4602069ccd322cd02960d980d301d24aa43df91db23be218c26c804f06a6066c38487c711aa1f24001809100e6072c8d891af014a51520e5c07325521efc8ed91df05d2027c28794832ad613f2074c1b301a64aa43df91db23be0ba401693ff01d255ac84d40e9813a034c07084b703664aa43df91db288e06b48ef82e9005a4ffca34850f27e217b4074899f1d51034e069914b25521efc8ed81b3005a4ffc06993f10396275c8ab41cba3be0ba4b12907c8367034c8a2918d27e206cc4eb919a8367000c8ce809d01c212dc8c6850f27e217b407492a90f861f6cb06885b0f761f2401681b30086) (q (ReplayFast.packedGroup 6 0x14ca1f8ab1225a4154b7d901680a70284001802d20b2028c0508023019a02a42638003063e040c93c804100a646048ce90f51cae00c426c82f7111a1b8c855947b2379028e07680a18046033401680a1014646345589048814702840168921209245bc01893ff2972426a050c023019a131c050834b0146058c18583670369028e01180a1287e02a40168123014640da091c02d2081028e26f802d009e404caaf82f7032a4012050c02d01424144050812322ee131c01180cd24f2014c02081631916067c26f803101464ff40d6831f0206428c72285711119048e05490ec8143056c01180d3019a02a401681230396028400081488397404c55890dc82b7008c06980a9013a013c091814921a6038429a90f28293137c0db9403115203c2091d18321ee00c40504117a86a03c2051c0311929027e08a81230235008e001809d013e045c16980232c6a08d422a4023813e045c0a494b905b6028c0548023006241ac85a93ff0a8250fc2234149a2ae028e08b80a90146027c011800305aa0b6430a8bd5297241c4b1786c1029207bc8494117898e02a4051809f02c600e40118003013a045c17988ad29761f1c3df882323b647eca208041245a0a5c0ad8335066e19ec0e590df079e38948d18bd52e2207e40fe85d32126465c18e8a468397131c916829702b6000ca1f88e10f2242945ea90ee822f455c05480a3004600c465c8117287e02a404f8023000623846994117813e028c01184df0c3e52e4018811727fe41f208bd1432dbe41da051c0a9013e008c00180a3014e0a1c018800305aa0b648998d912c5e42bc0a493ff2341029e30a90ca8147000c87a80a70046028c0188003233a01cc9ff8d912155029e0118003013e50fc4708003237a5bdc85540a38046000c05185f72389028e04f81630072008c00180a7014652ec125839f0f8e1efc2828519101200141bd811b01ca42aa051c0a70046000c728809f02c600e486590f91b964fb45ec84c7073e1f1c3df8505001608b440491db10c600141bd86d10236039483380a321e250fc2e380e90aba43ac26c85232dbe141c18a84aa814f000c14b90f5013e4f2c0b180390046000ca5d824b0f8e1efc3e185051012476c42d8831096e48b44be801d022e046c0c682570a32029c8ef82e905fe103416440a7a972425204fc003005a131c054809f225a50fc29180a7202e4154a21904c814f008c054809f2ac2181c8968523287e131c01680a71a6a40a2053c4df006200b417980a719264054050904a814f1c4ca71839a813f008c001802d013e4164018802d014e410c6bf8d8117ad029e018804f03de072c37d860e813f00c4001848f005a02448189029201240bc81384df033e4ffc30f804f0f6252fc7fe85c70f7e476c43189b1106a477c29182e909561934b12901b290617dc16d857b28cd008e0169037227a131c053922d0082027c011806323f61f343e987c111a2208c46f815922fd06ee86984692305056617984df02b60b6433c94851bbe0e6c13e95890552202c0d140a7a2fe0a5c04f815b2279027e0548003004600b48bd9141230a435c81d943f05b205648b440238152027c2c98023227d027e2c980a9004643542c980a900460c1c00191852e221f340db94b921161f9c8b8402389ba01dc031809f05b2029c0db94cd11aa208c46f802303760bcc33c815b0ca2377c1e2839b2b121b1c3df827d0bba5214154880d0bf506ee2638003037645a48968523053906ee0018159848252e48464149a796583cab04023800600b4011903a814f00b4805803902b236b46d8804b02b61944a4282970bda4aec85b409fa182000c053809f2282187c9669138814f00b4812409f800644e483a914101425b8c017850525d243f203bc14900ee088c04f94b92131027e0dd80a7013e137c188879124920e12111c1bb014e052403b822316da08ba111c0770622428a0ddc1bb04460b9c046916e85cf0bd403b907d0292088c04f82e718a1088e111834104860522111c14903760bd4053809f0486057c2ea913d0352159430f84df0122123c0bb84d30faa21e494081ad0b32088c8ad84630e6e19dc39085b90f0506ee0a482f500ee06eca5c907e8377052412181ba862352e40a441bb814e010c012809f09be0c420a4c02d20ae06ec016834d029106ee03b802d200a0d4c01681bb1b22401a0ddc02d06a6029c0dd8b6d1b22407a1a9c02d20a2029c0a48353008600b41ae80a702920d4c016901516da412a1aec5030f7e476ca01901286a700b482b834d811a40da1a0c2f522a1052617a8148860f00b481c42f5814e027c17a94b9013e029c03b8043004a1bec85442f58086009416fc6fb037b00b482b41bb805a414203bc0a7004a010c04f84df005a06ec3df87c323b61eec91e94fb25022cb417481ad037a0b7c80882e30baa033c240835d00ee089a16fc1bd014e027c0dd87bf23b62cb4a7d87c904864344872848f0ad607b487741bd814e027c0dd87bf23b653ec9b187c905be15ac89d848f03da454a0ddc1bb014e009409b809f037a0bd4a8694bf04864394121848f02e2010c901861f0d810bd60538025026e45ba0dec0a7004a04dc0de41bb814e009409b802d037641220dec02d209106ee04f80a7004a04dc16f87cd10b206ec0b8916f02be029c96b81bd05a659bc50c8505003e) (ReplayFast.packedGroup 6 0x6d60008d5c836700046b441af87124c5c20541a585b256d4321419586560ccc516415b93220cb44d3415989ae20da0a6c6732d4e15d41e1414982d611f411341398036005408a412787e6265a013c01d27b10046013801081f729b43ad8a6a81f300047fb402385b2008a076c0011e1503a60008fba814b00047f9409d80023fba04cc0011fa90246048914b00022712048ceef235e024403b92e325f6400c71983ee81231914039916f07d6235c3e487131ef901de0008fec80c305d48bf4003877a0eac0b787168003000c0008f7c809f22cc7b4404b89821bf2021ced3227a1c648164011828e03e2001c04b0086027403080430022000c0008f8b1eb63e346a58d491f0a187c179867909be171ca1f80a51ee63cc4027891f0cbe1f340ec873511a221642d8942303be01cc157803b29723c74b5c8d9e80c3000c0008f8d09be000418f8ca9002203340698043091e02a426380911f16352c7c78f850c3e19dc39085c7027e3cc40ec80611e3a557c287885f287a3d4444b803b23c60ad43ed885b003a03ec0454061a8f62232021c48f0022000c000809109ba159402181b700c2034c7c68f8b1f1e187c9eb80f080c3000c0008f8d00023e2c02180010cc23d6a021c0110152049a008c001012205240308077008603a426f861f00223da47c2848f02ee480c3ea81391e610046001800100c20c7c654801100a63da404c8f7280a7171c260852f24d20bbc2d681df00a5026603b80ed10ae02640008f3f00561edc03084b9268603fc6378f1d0bda52547a84011813203a40a480011e7e004479840ed80ee03a426f91db250206b42e380010f563da47b984b9265d02760008f3f01323e12030c0011cee01840a4804b000600047c285651f1a00045988f5a80c3018426080030b8e14bc9b782ef0d5a1abc93485ad01da0baa030c0011ee6052403b800100063da47c684b909b2000c0008091013a187c0308f5b0faa0bcc33c8177119a171c5f1414980023e2a09fc56b2856179209bc67b2c41049e0008f3e8247187c0dc410d896e4ef2008c10d001a137c008810d8ad6187c26f8ced03da00243f5935081f7050407d40a5814a0034008c0112665040e11e86ba81ff12e424d40a5835e25c45b7409981d202940258099005607c4001859300023d6c03087cd0f9e21643dd886701fe3dcc45994fd1072155424c93bd024e0a8c0839241029903fe052809901d200047ad84c126de181c07f8f8a81d300040018f8c814b000c0008f8d00023e2c26f800301460264025848f0002187c07484b9014a219442c8971277a27ba074c0011ee5029630f84df009602642e58001097237b429194db1e622c541218f1c8147033c2e5852f2b2649a42d681d5054902660548077800239da030c0010a4d014e35780ed0555012e0008f68805b13049b740238132201c6ef400180a60004021802500961bec8d7802d004601dc02980010096009402186fb26c61f343e09477026e43cca3790a88097018489e805300c200b402591570c3e008c62884df2dbe1292025c235005a01840298645013a09d4b1a402d80c200b48168001004a014c02182de8003014c01180770b26028c0528001006247ec6888d0d1dbe1f343e9804b11a2208c46f8158814b018402980230149028e0118ed300c3028c8d780a322de008c0518eef013a038425b80230146014c03b831f01d2171c32282e1231a38cc90a936f027e0054030805f27621efc1568d9c81d3043470140a38146014c074861f0046040c09192cd1d5104fe02984df004610ac03b412381d2008c091808d1db9048e02980e90c3e040c26f802320ce5b7c7584103804600b4a5c8e9681d3008c77e40a381d2090c07480a3004a014ca5c8aa30f7e476c8548b2d21e503a60de80a3805a028c04690370486028e051802529722a8c3df802300ee171c029861f0086137c04e80e92dbe0b844d8852f212103a602984df089e0e140d6802515461efc8ed80e900a60244a2a856b211103a601180770b8e014c0748b2d24d24332074c5c724d2420a051c02505c6028c07487cd0f8202540c694c881d3014c26f81b28147008c03b85c700a6187c012804309be00b404e8aa30f7e028c9668fff05c226c429790008147014c30f84df005a419cb6f900a80a7000c0294089a8ee015e9278aa480a7014c8ce808903e20274011805701a201dc2e3802d098214bc9b786fd2b2602cc3d585ad08be3f24964856102ca416202bc02300ee0c7c02b80a301d2130429782ef0d5e03b6260921500c21bf429785c70f5616b422f87511f92502c95e40e980a64672051c10d1c31014e051809d00a60b848c04053814603b40748053230103a601180770b8e02240519141097203a48a740eda30a008c03b85c72362022405184b9004601dc074d26b29dd022604480a380463bfa044d18121ea0d0c04490f5005a4164011807709824854030936f0b8e14bc0af856127625b6c28286fd0d5a4a8c05091c5290601ca050c52f02be1584b6d921500be018409f950703aa044ca9e92448113027404481a501d202340ba80e0811300b40449031208a014c82e4089a33a0224865805321f10226728802300ee164ca3780a100a646d45408e6101110286728914f1bee0224840405389720de416c8b988047008c06680a9098e000c01680a10146)))) (q (q (ReplayFast.packedGroup 6 0xa4c77e8a770905062e0c5801b259d120e1498ed3090608b40168eb91dfa3bbcb4e84bf1e01043e342810f0989120e1498ed31dfe00b475c8efd045a120c46b87c909422edc754954f1d2d120e77e861f0cf218f42f684831d2e58bc4eb8edc8907120c25b8edd2b0e112a241cefd0cf2187c31e85ed1a5208b40168eb90526112cb4e8f010b9a120c75481dd2dba1d2476e89d707f2589411a82e503160c3c00b84d0890700b475c958d0f7e08b477e808f0b2615aca2a8c6d1dd1101e397841508524ea21c7c47508fe0efc98b92d1080a4e9a087c5cd021d0c062418812852708b411ec0c7060104fe049813e83a716ec9d041c38b8e2e7a078c4db01e1035e0cf819d18163c5a016c50303a600b4076946f09ee02a48908125070e035c1b0412585b2088c09288610f9249c411e4125880e08b425c824081af070c050c4a5071d00b601681d3062900b625881d30446074c06b80ed0a0249c43e1885b004a018c27b8199005a09049e3936b0a3a01ca016c1d30616057c05980ed09fe173c297802d09825b6c90a85610a0a147c14992a32dea491c050807281af074c05284f70ad6074c0f885930962142c06b80ed24e20b643f488f10f86110c3ed82230a1e595c12287e5024a1fc42e1450b83a60b8a258c1d30961140e0e984ff013114060e980a489ff074c07681d30486088a0e1c0a90789049609281c289fb00c40128edc89ef074c03b44df89ae137a0e9c5cf03a603149b694a1016659d40a4931689bf00ac25c939c89bb123c3e1885b0f7e009404784d72d4a4daa26cc2972b05134e369873289a327c413844cf834e256a215c42b0ef21db45dc413b80ba241ca8596c10276169a265cef5168a3bba261c47d018a0aca25fc6852c590b7604782dc88af0ba446d444185b2023c2dd958d124e2d2a1d8d31d08b25b72184c1e306110ebe3a881e308ad0dde4ff89df09da282a1bad58d240e579a146d327046d02ce1ac81b3075e0e8c059831f058602041d683b129be352431d8e0f1c5e38849e384a500e6361c01e9642821f1d144af40b38102171c05984ab03650206040837706ea4f640d9408186b2394c1d783a3063e02cc08781b309560b0c35c83b10d5a087429b83ad0d661d5c720828d097e020422044bf8cf2392a146c31f075e0e8c059810f036612ac161828c895703044a0428d81661ab408783ad0d661d5c255808181020b9414644ab973e2e743258ba4821f0eb435987571c82043c25544b5811e067ca5f87c902ed12ae2e98e5a821f174c2ea80b30d661a941d783ad07460ec408783591b6a372439b867b0e6637143908cf2821f0d642e985d50b6e02cc1d783ad07460ec41b9831f08d2123409b8e191c6e043c255850f1b1a1a646978d5116564c046d181412db112ae05986b30d4a1ccc643410f81661acc2a494f5021d07560a393008147028c11180a901320b64ac3822d05c64f846b7851d13ad028e18f80a309565aaa051c31f0b6e028c255894c814703b40ea85b9096a028c121c08d0149028e13a80a3048512d6054822305c230720eac1d5011a0aaa11ed34b047912c6054822c895703b4000c4b70001128e16c86790c3e023c01284a285bb0b7401144a58972369a251c95d24e11206a3f875708af117405c40fb81f629ba22acbb3175e1d6c5d8444b81223bca223c5bf01f110d65298c7903f62d0218ec4b9063910ae5c2875f1705103623485bf2da22dfa203c2e3277a088a0bdc56b09362a2c0bd8856839300740e49304806700cc14f8147289a00421a0c67701f10c760248a8a85ef21dc48e42ef8e4216fc33e8a9f160210846724287850e143c17b834c850f0a1c17782f786a65a741b742ef8fca0bccb09825683cf088ca5f81e704360b8a0f3c09903ce0272143c2ef02ce0a1a0f3c2d901a200e411194bf0f8a1fe43df91d909d203a42dd8b450a0a52e418a81e7036220bc597842314fd086e3e2920501d2584c04e40cfa972364411180cb297e1f0c42d80732c0a0b8a065c19f0342032c1a994b9089d032e0cc81a1019e032c17b821b063a52e411e42f785b20d34a5c83408437033c1118199062a4b5c3e38809104623540d0818d07f23644a5c880f069a0bdc174829f290617dc00283350a1a4e0410d86f888035b84a9b43ff896e561a01ac0350ad652fc47994ed0f8607ec6c543f7804213fc22543ed8bae1662000c00107d90fce00094f087df00046ac43cf800235921e2c0011d0d0ef60008d66838b00040e242f980020be217dc00105f5070e00081c2871f00047f4438780023f7a1c2c0011f790e060008e8086f300046b1436f80023ea21b0c0011f490d7e0008fa086bb00047cb435380023e621a6c0011f390d0e0008d56868300047d5431d800239fa18ac0011f610c460008fae861700046b6430780023f0a17bc0011f350bd60008d5e85e700047e042ef80023ed2175c0011f6d0b9e0008f9e85c700047d142df80023e9a156c0011f7d0aae0008fe2855300047f042a580023f3a14ec0011fc90a1e0008fd284fb0004741427580023f6a12bc0011fe1092e0008fd0848700047eb424180023f9a11ec0011cf908be0008ff4845b0004742422380023f720f7c0011f9907b60008fca83bf00047d941d980023f120eac0011ff1072e0008fc6837b00046b541b98002356a0dbc0011ac1) (ReplayFast.packedGroup 6 0x68e2b38493004a023c03587a3040a13e4a92406789260b6433c92710f8e208c1b2861f11aa18f446f8025256e1c8c3df808f066e0e0c45c85fb0a0e23d403383cf0346230c46587d7078a20f21e7c4931232246c3eb8801078b03743d14383918224540d1412781da023c052809724e21efc11781290ace515416c86790f8e208c30f88d50c7a237c093843b087e0cdc32d860d1186232442088b105950d96176829b066d049e0948383108205f41b288511162049a188c02d1b220c421b2c17d045e029430f867901da025c93887bf011e159ca2a82d90f861eec01292b70e421f24237839907960a8c0358009059622bc4458364870705f411780a50c3e19e4076809724e21efc047856728aa0b643e388d50c7a1f0c3dd88df1046009495b87210f922464461884d1112068c2378399064e0f2c035800906cb14a427d850704450d76b12962f06b904a6117817d063e03b404b80a505b2187c33c92710f8e1efc8ec81b511aa18f43e287f90f861eec46f8823004a4adc38f87230f6a21cc43888b7115622e448d8843118e068c17882ed11ee0b2c012808f033e0c6419e85fb0546123c3ff8145008a04a41034319864e0a4a165c17d024f049c0e5c1cb005a077a149c4670ffe09d60a29576834719e430f81a306720cdc26b969a824f0294117867901da0b6430f809724e21f1c46a863d0bda1f149028025256e1c8438f831f02fa0b94b17812703e200b42e1835f1b2209d4b3c8310824f03b406881270356113c4a8412782e20fe409341b581da0db43d283cf036a0fbc01682e507f203444cb417d845e029430f80ed012e0094047856509b605f493882d90cf24adc3e387bf0f921c8c38f88d511be5154a0f81770c7a196424a800d0926065c0db95d4832f49c43e3880905b238740cb93d2845b009470e957f053e1ed4035833710960f2c178846e82fb025c11780ed014a05f411141978f6a21a425d417d8c3e136c04781770f9251dc04c808d01d1055616582d108160fd4208815482f317dca334097812e08b20acc1c715590556a058118829b031494e80b7016a11f4b3440979cee3bbc04b819f20420554b388eb8812f3bf40ac96a11dba123c27e808f0906026c3df814d1d86342468388b5012e3b24745815d2bf6031475c414d82f23bf427e81592d42026c3e292050ff21f0c42d87bf23b21f1c40488d51dba120c2fb94232dea58149009381012e3a5425b8e9d1d361a1426285d3062e4c540628eb90b76579c0cb871d1d520fe4a9c880f274e1074957814c82f33bf427e81592d42026c3e1885b0f7e3b74247808f09060a4c7688ebf116a5814746809782b23b7477e84830526025c68e8d211da23be4761838105b20c5c2fb8bcf1d721f1cb4e88091df61a1498a8179261a4f642028411057e2a220bcc01f0456006411c8c22812f13f476e8097052615940be8d0b1be23b5c1c083c51d72026c2dd87bf23b205e41b2417d8aca13f476e8efd012e0b6404d87bf23b20c64b5383170ce60e0475c85bb02f23aa41fc81a701ca4f6497a93a70032515c0ed814c82f30c5c0d8817924a205f41f4814127b20b3400c82fe87030314261956686333bf427e82d901361f1490297151dba1fe43df91d90f8e20240ac8ec91e0a17dc18c8eb9018a13fa18cc5d301d613f476e85bb06ea065c75481a70c022bfa0cbc1b1279205e4928820d001e10e44ca41599dba3bf404b84832c6608d4172844b032e4ba4639962f2b4a08742f68ea91dfe123c047848305260c647688ee705b2056218cc61f09b65b7a0cbd63302aa112c76e848f09fa3bf4047848305260c640cb850f1d1a3a5416c88b5276d065e2418196863358cc77f41558896067c0aa902082bb0c5c95683190172007402c930d27b20e0c1fc83bf03d205ac2ea966a82ab05740aa427da61a104c9ec425d89b608745b1860705d20e6a0aac25d0895025e76e80971dfe3bf404b844b0a0a120c0aa8e77032f12c477a41558a0a055444280970896120c0cb84cb1cea0e0413e4197812e112c2808e6d1cce065c5024501889606848108d911d15132e1168097089614140aa88850996031475c819f0326281473644cb89b6025c22581550c3e141444284cb1cda140475c81931409140604b844b091e14149e68e692a26224c3498e7b09ff176427bc4851785132e04b844b0703067c810815da79a3ae20aac0970a0a120c1498ed10702342c7378df11daa3b5c26d844b09963b742bf84b11d7e06340cf8155007a3ae407280c5038e47f40a8815d0fbd132e24182931da23b5473790211dba12c62b284db0c3e023c247803102ee22d472c87c910ae026c31c849c812f08b42828e77012e3b741e284830962132c75c44d187525a3435f44b18d0a02cc06283192a5a529466d84b727562bb40c693d0878b0a4c16984b1078a3b5496e82d51d8d12c6169829305b20b6cb458380812f025c11642138cfa419204bc317016639dc28284831dba13f4b1984b1003a4c4c95680c51d72134497b845b0ea648dc27286b10d3e0b3429095a905a63a7c0f48ea9012e35bc1d487c51376481427b96f51d8654dc10944f789060a4c76a8ef716563c0a268c01d09d64ab2258c3170ce602cc1c1930d27b248dc1fc841125ee139c2758319255a02e437f965c8907120c73b44a192c2272421089fc8907)) (q (ReplayFast.packedGroup 6 0x32ca5f87c710120264022815f005a01dc0058685012e02cc0d483ed006e116c039803d2c3205443738b0c80eb014c03b800b0d0a01142e981a9090a0c14b37860107e627b2029c04502be01dc00586850ba602cc0d4839107da1214a6b848b00a61c143c2845b0cde1e5c335834527d6491c67483f3010212dc111807511ba0b6418340818ba601dc111855d0196047a03ac71d008a057c03b84b70446028c3d4960307e6586418a4053808a057c0d494d700ee002c27284850ba61a143cf8747008a057c1f6802d0ac252e4adb404d942607cc4f2820104062882023c5ed013d011603b804d005a03a402380970142011402682e30692088c076850f014a00d40678314808f011402682e301da088c28785c7028e0c2c0d9806300a600b46d3946927e20e5425b82410bda0fcc1bd81e5242a14bc91a86bf2a0d0116171804700a61a1c04c8045008e014c34280ed0192143c05287e501f10116022804c808f0b8c02680dd0d121a14111802d287e03b406c80a50d0a08bc040875900ea011c12094bf05ba1efa03ac03b0a1e01342e6875905ca08d402382d927e22fdc4d085ed07ee01d495d40dd85c60134094802d01d203742f683f301f2037c1c380ed2d3a087c15240df8b7e02042878591113a1f24a6280ec81bb111c040846b044502860cf80ec81030684076404d844601dc070808101da06dc05080970152037402681bd01da01dc04080e1028606dc050809701ba01340d0850f098e13140548565011e049406f82870b721f944499489049618c4aee41258342131c2b2808f0d0e13d42db858b2912224c31895dd0481013626384c501520d0c1a9836106de5a74026834c81bb028404b80a900ee06e41b080770142025c05480ed019a06e41a9819f03cd028603b814301da0374171824300c6026409280a0836f03b40a1807706be0a740db84a5012d06de054835f037201da0a1c0ed098201dc07080810446037404e82e30a1e17542b294ed0b7209b407c871d0d0a1b9440940e180ee02740db82e3044603b40d0800b019a159407084b70152034c0a1803b056a478c045814103920b4ca4485b90b760bca0a1c00b01520684287848f0aca050cb7a83850b760fcc44c41b7801602740db82e705be0d8426d80a90c3e0d4c25a80ec836f002c03185650152131c0e28379036e0aa415282eb070e16ec0ce80ed011e032416c83751d8a174c5a287230e3e1efc28488b528aa125425e892e838b002c05480ed0a1e06840de84b12bf60ab20ded5fb070906e607681a1043652fa0dac2d923d105f618186e126c1050e04781d903de07b40ef88b5178904a607c87210149049e054809681bf0bcc12b836f2bf60aaa06ec0e9013a57ec17140d987e6023c074819f0446090404c8073045e0294247803105aa4c2426b861f0cf24adc2bd883681930aacb4e838680cf0c9c5c4405f84820b84111405380ee002e0058099012e03b40be800b00ce027407c85cd044606cc01682e10002090402992150a5e017c0f5406782fa027411780a5012e03b4012800b008a51d40cf87c70f8a235490293f9287a0264064822280cb218ca2a89792a29011e07c86890131011601680e8801705f411780a50c3e03b404b8025011e49c416c8679256e1f1c3df87c30e461c7c39088d5104620243dd87db0c7a0d9402294231c3a55fc14f85f1066e0bc40de804704a2002c961806b0796019c13a8293106622dc434856700c9019e93887c7104619e4abf829f0f861eec012806b07964b0c16c833705e2187c46a863d0be22024a1192b70e421c7c39187bf011e11bc116884f0ace21b4032d4550975011e01283c1008e067c13a88330526209c45b95c70a1203640084047878211bc427884b1056571c02383bd005a06e2023c801008e050a022c0a5045e19e407682d90c3e025c93887c711aa18f42f687bf23b2237c4118025256e1c8418f817d036a037403285dd0bde01cc11a804505ca58bc03382e92c4a0b241f480df0ad606649608353005a0d7a06fc31120cd019e33c861f2b120ce41c1865b1096523a022c0ed012e49c43e382d90cf2208c1b2861f11aa18f42f687c30f76237c01292b70e421c7c18f81f1033e034403382e92b120ce432e83830cb6119426b88690e7a246c4008145008a12ec03640dd81da0c7c37486eb077a0bd432d802d05d203440dc819f00cf5894172962f2a7d0196117817d063e03b404b80a505b2187c33c92710f8e1efc8ec81b510460d9446a863d0bda1f143fc87c3004a4adc3e4808f0252124c2b3945500ce0cf419c82a305d20bc403281cb01ba037c3d18045008e1ffc45588410595037e04b80ed014a05f41178679004a0b6430f92b724e21f0c3e487c50ff21f1c46a863d10460d9418f87bf23b206d4094808f0ace5154033833d05460ce417880650ffa08c445888450595037606f80d906b9019642d8723004a023c0cf8065024e037c27c80dd0ffe200444f87ef0bf60714ac28498824f159c24987a704621f6440188bf028a17ec1038507025613ea032c5670012011403283a12602160427d406781da029404b92710f7e08bc30f8129011e159ca2a817d063e0b6433c87c723b206d4411836511aa18f43e187bb004a4adc39187c9024e067c232846700ce0c9c18c889f0fae09d40d180090ace0e8427d85070bf5) (q (ReplayFast.packedGroup 6 0x21a2d50b00010d0e956800086834eac000431faad2000218cd1cb00010c5eae08000862b4b3c0004313a5c60002188d49d00010c3eac0800086174d240004309aa820002183d4a500010c16483800086074c540004301a5ee000217cd31f00010bd697a800085e74a9c00041db83b60002178c11f22b902ee05d8000815b02b4000405b80b6000202cc05900010bae08f902e85cf047c8a642e3823e455a170c11f21910b7e08f915285bb047c8a842cb823e4522164c11f21890b1608f91588587047c6ca42c1823e37aa15fc11f229d0af608f8f568577047c81442b7823e430a15ac11f22a90ac608f902c855f047c80442ad823e40aa155c11f20610aa608f90ca854b047c83f429d823e420214cc11f20d50a4e08f8f26850f0c3c00040b18162000213dc317000109d608f848c84db047c89e4259823e452a12bc3130001092e08f90268487047c8a24241823e0af211ec11f058508c608f82ba81830304000405180a20002117c11f057d08b608f91068447047c881421f823e440210dc11f2035082608f910883e7047c85a40c5818a000205cc0b9000102d605a8000816f02dc00041dd83ba00020f1c1e30001071e0e38000839b073400041d783ae0002055c0ab000107460e88000815f02bc00041ef823e3d620f6c11f1ebd07ae08f8f1283cf047c79c405d80ba00020f2c7c72bbe1f0a0f0c11f22123d7c8a782db033e13320b4c11f1eae45340b4910083bf24fc4e38069130d076608f868a839f047c8634195946e28e45178a3314621b3c0ca885483970b4c9f140818102072c539877914b5072e3af876d14b1072698b8000838b43d433c90f2837b2ee45d6865716ed06e6000805b050a02da0dbc11f1eb506d608f83a7076612320d9c11f00020b4c8ad82d505b24b7489a4197a61a00020c5d0f3235e3e2c5a291ba82fb0adc0be87710eca1dfc652417d82fa1db43bc8cf482fb32843af8ca282a3047c21886290865050e08f82471e7104fe08f8f948253047c86086151e75049600082d9297e1f143fc87c7104623543df848f011e136c8f48679004615bc41a85ef0bea30ac2b6897e801b000426d8565033e023c16c861f00461104ac687230e3e03043df87c9012e22d4a2a8177001612540068493032e575208fc23d000102964b080a5126d045e86a84b921bd03e68dd85bb235d03b6339800081d32c4cb93827b162103860008bf31205037e14c800081bb0ea4a0b40d98002077422c818b2445034e4ea80d3198a1d8c66040d38eba1dbc66140d18e1a2b8406887790ee2326a068cae1193a1dfc67740cf804a1002066caf115f5032e34088e311d6205442982f9072e11b2064d4810411031e0008575103102fe4ad8c5b129d02a603989d72e5a34ec58780a105b60dd2052c20512b1028e00085c707610286869819f1ed1027e000805903ae02d204ccf8521da45dc8ca946920a1023626d811725d901de7c790f723664ee48c1407589ae04fa001c001005a063c0d586010006258c06080c7012e0afc54b970b29be0262001d6ef000600a615889d7235d000e00080b30b9a00b45878601031e06ac04e800326da258401480bf0f2a0c2403a83bf08ee25641028073126e53841eb824c805300044b0936d29be02cc0168b0f0052025c97184ab05d24b4c33a972d26be51d43e380731046212416a8339040a50dc49b402980c602349c540038002537c0168b0f0182031c04b82bf011a02841698003096e13c454c972d00e601dc04f95ed274a19e40a3903a800700b404b82bf0b9a000c000802d161e537c04685cd152a00a4059972d00ee51dc3e387bf0f86208c8ec87bb01462a3419a847508fe0ba440c81e1071d028e0fe820500d60024024953b2121028600080c701820afc04b94df005a2c3c543972d00e60b5403b409f9f1645fc8549057263200d204ec4bf00010266b6890c7011b5b4403bd02d227a41f403b9144810329a4533876114a901de25c921e80eb0eac0b7855e80bf251449f83331271014e4df8000808f2ca45f081f9147d011609a95031071002e16c8258800303b40528045044600c400080f900ee1c84023800b045e02a430f834101d2067cb4e92b3039e0262023c077000203e439080450446011c04c82d90cfa519c2f6962f07e5011e023809700ee000407c8721008a088c018805f011a0b04074809d033e16fc327404780ee000407c80450152058c26380e92d3a026434380cd06960d9c0be4001814a174c03b80450166011c18f80d30d1203b404b800b0446090c074800100be067ca3b82c10f8a027490295e70e3a0c02023c0ed044600c402984c7008a058c01c80a900ee03a404c94750f8e23540238d79098a08bc06c96850369011e03b803100a602a407494750f86216c3e388d501320b640cf804502c6174c26387170166011c1f991e9093a08bc28280810ac6079c298870528760b12023c0770062014c05480e928ea1f1c46a809905b2067c02281630ba6131c38b8039016601d402380a123d2027c11780e3055e35140f340a1ad0a0112023c03912fa011ca064075871a0112029c5d300ee011404b800b09fa1a1402980d1098a564c25b822311ba03a404c824100e6067ca3a82d927ee23d43e181350bda14143dd829710720504b25405380ee002c34285d300a65ca403a96a90446) (ReplayFast.packedGroup 6 0x21341fa927b0c1217ec621839d026a523c39f85bb1f0112ae1af804306622efc61b8781187e12ac04b447389ca13a40658c370f02030424e8c3f08e6025c1c18331177e12ae11f825f1ba630b2239c0cb09ca030424e8c3f051213a461b878109d61e843cf847306622efc2128c2d095610a455e44ab9ba61f2c11f807d148911ce1ac82af0086081418c86c31489032e27484e509d60304195843b00860d141af8319093a0ca41ab83830f3e1c542d5947f0c8a032a1abc781162d0ca606887a10705019e5b8832900ce31fa194c32906562df2040c4e909ca13ac06080af015611cc0688357093a12ac04084b18e9e1e043ba8c8289570f942a2926d068a1a7c350861b0c2e0ecc3a98796893b0a24215c3e30461020605580c109d6139427480af08e60d5c068808108be1d4c34f86af248e49b41d3861b08561e043ba849594b201a45c1442b89d613a406880c109ca020422f87530d3e02ac8f880c524da037491b842b08f72e043bc8bb0885713ac27280c1015e0314ad4842a86af0344066845f0ea61a7c35792470e0e49b41d383e50c3647c485e835708f32ffc531435786de11e43bb835719b911e652a806916fd10ae215878106de1dd46448c99092e320a215c74f05fe01a4524832714ad0206066808108562bcc034874e88e72b64337833f09a648cc35796cc856f13c4277833e85530c44332821c8287050c15482b68897290451e83331455111e02880c1016d0dde25c837686c7014401c80b5016e08f60438363010905be172860480c7018c0b7423180c608f2117c0630461025e031822e810b021404b4087810e025a041c083012d022e04580968717131c04b416382c6025a0b6c16d012d00e601c80968183030404b403b8076025a028c051012d09ce0cf827284bb130412e4155871605520aec0b302b90fae26d85a086130c2423d414d8166053201ac19300690dce1f58258835f0dcc0d740e9904a03a21bac19f06e906ee0dd826c887f35c415f4407931e00fa071c0e501c50fd63c2872881b30364931428f80b20a3a1ebc0c52d510a5602d8294810b0144042408780a2021a041c05101050eee14393a6859b09ec16642f1832e101420542e183ce3d0416b8f368587114c15dc3db04e90abe24a803e848f4ba429e9618845b091c225819b057504ee09d84f484130824136403f8086111c0218311043a0a441ac805d06ba012c1f78533077e08b41c08043045a01741c384c10586018c01f42a983420aba116c04301c20d94a5c82fe8413275c1eb822c83c309b415482f1041217dc0f0407b87060234078872100f62284ad582e08617559416742c38086111c16142ff84da073c158825905ba57ec0db42c380860d940218311050e01741ae830500960d641f7821d098214b429993eb0c321abca3f8d91087e175427a81d908f24f4438282c1880e120a13ec2570171092ea058db8844315342ac82fe81c7006c07183f6808706dc1dd82b10496010c01682dc8087092c02182430baa057c14e827d044207440d482c10baa0d641cb805b029908860af85d50352088214ec1c716d509f6171856502be17541ac83f5031a066494e94d7058611cc1c1827d072e16e414e805b0c3e19dc39b830a87eb09b425c802b093a4dac282966f07e912762ea885d240a5c5427b8382808703140db80430497090c12c81cf04da51dc3e187bb10725a4425c819f27ee23d42828141052e17b4a3b87c310b609b425c964b07e9010e06283bb00c609b412582af057612e40214273a8ee1f1490287bf011e09ccaee4495818a073a1ddc3bb04b1124ea7995a701710fd6136807324020b8a1ddc26d048612940db4349835a0c12189c1ad076106fe0f881bf057a064c149402f805e3dca0f2c09704f60c4a017c02f012e014401c92b5018208fc263834907760fd2017d165053e0b54249918d28ee00bcaf681e50bee05d2249d18d053e1be49f695ed0f7e1f0c8ec87bb04a601040048493219a000401680c52106458c05a81991835124e25b85f70926031486e4493853e02dc174920f0cea13d42ea90de891b01745e8805d0a71054e0b281530391120e2e9879a885710ac56b44818156040223fc1ad0631084e938920b042500069e6800082b3056400040d781ae000209dc13b000111de2408000875f0ebc000415d82ba000212ec25d000111d6a678000843b08740004381898600020a6c14d000109f61c08000804f009c000410f821e000208fc27d0001029e08f80a6835f06bc0004043823e010a236c11f1525060e0c1800088d7047c932445b823e36f2225c11f11b1111e8e68000888330ac000443f97e6000221ccb53000110ce5b1800088632c84000440ba7b2000218dc31b00011006ab3800087ef174400043f5823e47ca1f9d63300010fbe481800087db24cc00041bf823e06fa1ebc11f2eb501f608f807c879f047c47343cb823e234a1e2d6dd00010f0e9268000877b0f0c00043b1a6260002123c11f048d0e8608f8594872f1bfc0004391903200020a7c14f00010e3e08f87ec84d7047c135407b823e01ea1c3d4d300010e16a9880008707047c8ad4379823e33621b7c11f26890d9eafa800086cb537c0004361acca0002098c13100010d7eb5b800086bb5b04000430d861a00021a9d36d00010d362be80008697506c0004349a9d2))))) (q (q (q (ReplayFast.packedGroup 6 0xabc07784eb008e019c05780f305460ccc14f8be11906042c56e8585219e43a479e863327c1042e5a082c718ce110c2118c530d961eba079c4e5018a2e3408a90e91e82093c86a40cb89ca13ac02380c100ee0abc03380af09d203146568c7f17122d241e4832d053e2fbc0658cbd02f603cc5748881109e20ac381842318b103ce2c290e681972fbc5a48429058e2ba40c3817318d501de02384e909ca13ac0608077195a31fc0fe820504062d2452f8ae9015e019c61e804308760d142a28cbb06521dfc21383cd18b101de02384e909ca13ac060807701e6032c033810b015e05ec17e812105460ccc14d829f065e31e45a08be1190607dc1448add0f420b1c211854518ce314c63b836d08861b2c1bf86ed0256479a079c077008e13a427284eb01e61e74171810b80ce02bc17e8333065e31e45a08be103ee10a456e40f389d6139427480770266011c0608383230e46dc7c9810b00ce00aca3b91a3015e1f0c02480f3278504ce4c2813f0b7e0b9a085c04b00ee011c27484e509d603041c19187236e398c0338719015e417c0a9812080ef011c27484e509d60304062807700860d14065810b024215143cf82810705042e06280c109d61394274804700ee032c057866f079613940608043068a148c13682c5036e0fac18682dc819713940608043068a13a427580cb0b56042c09985ab0a4609b416281b705ba0fac12c413382f60e0c1ac881282170304136802b0e3a06dc16e82590aca067c0e940cb89ca0304021835f068a012c1ac84e909d60c64090829108ba04cc1df83e5065249a449440778cfa019c05782fd02420a8c199829f065e31e45a08be103ee2b742148c83058e319c21187110886314c365837f104e1ecc41f8913252247540b8810b18e9011e0608077050a10ac02380c5018213ac27284e900ee02bc06582970f3e096c157825f21e63cfc0e290d30c6a19a409a835f21b9097e1578f3f0d52434a12dc07709d202bc27280c102420a141f08230824303cc21a8a2303fa2972079c141086a08140fc8b46808f03cc06280c109d613942748077015e032c14b812104b6097c023814100e21ee43e08281230e46dc7c9802b28e90a061ab89f318f1097e09080c521e5096e07980c100ee0a141f184d307f608ba09fc469130a1da4642412181e6031406084eb09ca13a403b80af01960a5c026813f093a0fd41af866b008619f4090413f852e031406084eb09ca13a403b80af01960134079804707c204fc021838306be244419f413f8182050403887b910b21f0402684e909ca19f493881211ede35546a9943b00561264099855a809b030406282af0cfa43da023c04d086a10a41ab804706620e0a079c0c5018213ac27284e900ee02bc065829701e605ec12d83e307c20ca43d0804d086a0634198813f230e3e4c9918aec84b701dc1428231018105ee25890bc827f09ec090c3830cf2030409f845b23120b6496b93e1026a1f1431991a5240a0d94b4c91be81e7031406084eb09ca13a403b80af01960a14174829701e60484658878104620f8c3d090f682530f5412f822e8243031406084e5052e01dc17484eb09d202bc06580f3055e03bc3bb811521f63d0486a87a1026a12741af90de822b031431981150f52434a08ac0c51e7d03ce15780ef12620cd4641881f0f82216496b8f411e7618cc24d40ef866243cc31b8c8281970ba414b8cad18fe2d2421e81fd055e24c40658cbd01de1854879812905c23cf46c88639260e161483383e902f503be49882af066e207c3e0885925ae3cecb3b8f3c819724c415782e9052e03bc0658bef066e0b1c212881f104231ac62c87c10f760db41e092d700de11bc69b96ae81970abc03ec6151e7d01de27484e509d603040628077195a31fc61e80cb01de01f41918359055e010c1c1820506be0c6452f849d0d861e7a03ecbef00fa08fc079820308522ba2079cbef084a316407780f31ba632ea079cc3d052e12741fa866d06be32dc65f865721c23d0c09a90d681df1dfc3b68cbb07ea32fa03ec425082610a41dd82d1101e2ba403e801f003204540c740cb98fe30f421d8cad197a032c65d83e3093a19b41af8cb700861bac140832317de03bc11783bb08222ba4101858521d6433c8748d73217503be65e84b118fe08fc12f825b18b20dac1e08703104e20a4419884d02420e640a288810406297c5a48ae90902546a065ccbd187a31fc37b832906462fbc04b823f04be5b3c62c407789d2139427580c1018a032c63c8c3301e632043bd80ef06521e846418325051218cc03b4289a30e46dc7c9824f8b0235ba077c4e909ca032c63c80c101e632043bd8c33049e31f46c98c7b01de2f8419286350d06574c47240ef8196139406084e918f203cc6408c330ef6093c63e8289084a314c2148dd30d362b7411f80ef00fa294a127c6070c9a0a041af8043064a2f842128c53225223ec46095bf0c1631ec2ed82632d1d03ce619849d06be31f4021864d05020c945f080f319060fd4642824f2b7e1cb463d424f8892232c40d82fa81e712741af8043064a2f8463e8097047e097c1318c5318f61b3c31980f2819713a427284eb0182032c61b84730cda0d7c61d80430956025c1988bbf0f020a5c11f825f04c630b461c83c10d9e1774127837f0c6619e4413882d1052310446089151176) (ReplayFast.packedGroup 6 0x283c12084d30d5e04f409883e500c504f605f855d02c6006c09e80b72962087200bc0b300a2111c1c580b506ba08f400b816303122be4a888241011505262e38b0480f30c5c00085d5005a056c3ac815900fe01e41a48429029225b43b68960829302cc2ea8229044a074430186ef02ae016c05b82e90ab213d433a816b000209b40938ae5064a0b0a03cc3170baa00b40598759070a05f4068849306da138c154816b029201e42b04385862e175401687590dde0d141c0c15d09250c5e00085d5005a056c0598759070211f420f8405062e01fc1b68aeb0dde0a06200828086db00b4378836c81db00b40768492870310740ad436d8802124a1acc67f13260ccc4e843578cfe1ddc3ae89d2854300fc33e82a108d2061486a42a18cea273c1a980b313a21d743ba89d3139216a427080b50172006c00a82a107ca0f8c0ef42f388261c5417943518d3a1a9c3994027892648dc0134349ab3e2b6405c4345868a274c4e8875f13910d161a28a110ef227fa1a2c7610eda27f2183c96d12b21d844b5420b8b7e082a179c027075d058e0c687928073058c01c80848587000401680b31a823d9c20087371ed902f605e8b18848306e405986ef07c60484077824082b70b0c4d5815b13321dac3b0876d0ece26944d489a1134e497c2ab84ed05e5056e16189ab02b61d640d281a107ba0f7c17989a70ec61d944d284ed13410b0e0ad8759060e2694271834513320b0c0d283dd05e50d1618389a509ce26843bf877906890c1e18389990efa1ddc1a2c9a707ea26a2183c15b0eb209ac16181a507ba269c179877b09c22682179c93b1306266c034808a82b702cc3ac802d000209b417989ab0de248dc24983070802521c4d4847d085a26641ea83d90ee6056a179c7350baa0bca19fc053035625640d281a107a60f7c4a7895524b225a2194c197003a0d0a009c5bf0025009e0138342830700b40c140c3939a030c3bc89f8864b0094ac8430da48602ea17ec3ab076e09d217dc2fb019a1de43b68cf285f7033464f875f19390bce4d089ab0eca1db43af89a713320d444d442c784da443c7b582d522210b0630f8124857700fc0d081a507be105c20f8939128e24f44a4829f24fd0a8e01f832d127e0f7c1e9894724b224f2100c94313ee268c100820512c610744e541f385b607ca144c61505c10a1e0d08b1a850b00047094281818a25b48c191770e6e460213ed51101ba0214045803b2959097e52a8a63066628d2127c76f14c9071e1428230834b053c13a41a1829e0aea0bac0c502420f84990400182ea00048d741758baa0314059817500ba012c18884c1043a0fbcac9853306ba0a4437982a902ae0e040ccd4b11a3207620bac175005a03b20bac5d5018a06640d08175034a057c14e4175824e00040ba8da6834b000482b4199800247140f88127055e00040168e4d1c9242a48dd919b02ea136c0d08199278e5b7c9fb85f311e900060d081c7005a06940768000834b049c0f882af24e21f1c46a87bf05b2175404780c5005a123c30f86792c9e22d497e84dd237e12140ac8bc321464654828856b069223c2000c1c7000206840d290590a3a1754062815f053a00f409381f1055e49c43e1885b0f7e4764018849926d612dc06284f5086202cc0ec919d21560e1402e9565035a4ca401041a5824e07c415782d9018a00b425291bd233a15941828d91035a23c48554001800206860f8812b024d000612781a113ae0e1c02892710f86216c02e82d90062071c89780ff000241020d0c9d7038e093c16c825f03421b147ec84b7018a175427a8675034a1604b7e41a1838e06640d0900484bf093c12f89d7038e0b6406285d5024e4f845ec84b70b0e13d433a946684bf071c12782d90062026c3e1885b024e275c39d93e1096e175428280c509ea19d40d2871d03522602127c0c5007e049a0e3c12703e204ac09381f1055e49c43e388df018a00b48d381c7097246342ea8311043a564c17486070cca556c8d841c783e2049c15782d90f52275c2f6848f018a096c0b98e33005a469c0f882af24e21f0c3dd87c710461efc16c80b30baa03b40ab83cf236204fc30f9681052e426c0628387038e541c05c828f044d04fe19b92c305d2010405b412b855e061479f824f027e013c7c58d7300e60314059825b02e6352c1a083a91b220e04559812a84b7095c0e880b8827f093c32280c501660174025830506220d740e685d5043a0fbc2969593295e1bcc14881d90d5e1c149e8813f08ee0b02127cf8d01db03b411cc0c502b907de7c88f750622087422b83ee83a74f1c03941c5852e0504b2a4185805a3cfc01682af12121f0c42d802b06ca437487984b901fe275c0c28952830f12e408b90db21c24bf48714185805a0abc30a93e10bda35bc28289090f861eec02290dc82e7016c14380b682e30bcc13e8340827f053c2448340826708e414a412b9e3a3df43ee8f30824306e41184045871a011208ac3a3075a09d2085c031097247acaa380fe81e71b9421c881281df01440608447071600ec11e80b48197345c0c2407798aa23a464d404789d2139427580c1018a011c03b82af00ce02bc06580f301de042c5be8b41065e2f8421482c715ba319c0c3817282170ccc1988b61164610a41638a8f030e05cc5bd40f3970e0ccc63c40ef818a139406580c100ee)) (q (ReplayFast.packedGroup 6 0x1d6411a80a3004e01e401d8267007e05f42738344814f1bbc1ec834080f3005c1698079004e1d6411a80a3296a057203cc0270eb2005c1698235014601d4ac784ae804f05cc00b80b30eb2053c03c802703420f6c000834104da350416c8e16804f1d6400b82d3046a028c97783d306d20694aa884191b22009a03cc759002e0b4c11a80a30076099c03c40a3865211641674079802e0b4c0b98015007a01e41ef803f065201d43ac8249065e0764503408d816a01d400083870432085403f8aea80f302d40a780b30eb2069410c82170abe0d0203ac079017e3cfc00b82d3065201e4071808d002e0b4c1948075017e1d641fd805309a61ccc36d86df04de0764143408d802e0b4c3ac846900ea02fc1fd808d0356063c4ac81a10836499c137408d80ea0fec3ac947280f3005c16980bf0e3a1d6403c803f05b2185404680a300ae16fc59c81ad0aca15ac05a80b900360ca412b92230196537485240a3817e005c03c803f05b201d40518d910d81028e03c803f011a02fca5f87c71046005c16983290c2a11a403a875907f6028c978843f0e660ba433d86db0dbe535419d408d802e01e401f82d9011a45c2051c41508122562046c01700f200fc05f861508d20b6403a871d0eb216fc0cf947716721f142b2856b0ff248145528591035a141405a80b900b202348bc80b303920cfc50b908a811b16d4705407980ea1d64059835101dd015e0cf8057297d01d603c803f00ea1a5c00b407980ea005c1698329017e1d64028838b007202d403c81ad01da03c406e808d014607cc87940a3802e16fc05182db043659fc14c40a385d6205c152408d802e0b4c19480bf00ea00e43ac838b00f2014405a81ad01da03c406e871d0146029c116808d04460b6c16f408d811a0b12053c0a70592050c04640f1802e1d6416a8615294611a4a5f89590f8a06ac3fc80a32c4e2a9488f40ed858e005a03acf691efa005c16983291f1a005c169832901c602fc33d80ed1e7e16fc03a8407012e5b446824075817e03b479f85bf002e0b4c19480e30cf61d6403a94b901e101d600b80bf1e7e11a424780e102320b5c30f8f2500ea3d2a08ccf331eea064c25c89c70842256a078c6dd13c2143c78882d71e3d03b605f801701da16fc17040ed8eb202fc1c58079002e0b4c19480e30e3a0b8402880b5035a00e4234932501da067478d85bd05ee03c2076c051016a06b40468f8481c702fc38e826d007e07b40f382bd00a200e42df80b5045a07ac0d6808d2cfe07bc029829281bb024415f40bf8baa005c00080b3050a02fc1d383a5072e105498382c6817f0a14059817302e1009e05980010baa00b403f855f0501005e3ac815b004e02fc076841f017e056c20b80270baa005c0af829d035204e406e86ef029903762ea800124e62baa061cb0715dd02fe00b82b3004f046c05f801702b602cc3ac8027083a053c0da82fd080a107c0a4940b0232151cad484e3249208ca013c11b017e005c0ad8759004e05ac21483510186153c07185c7141e15342ac8118818700e401f80b3002a00f413480b7012e5b444c681531272261c4a781ff161d009e05f875901ba154c1a28027017e005c01c80dd0aa6138c2a6811b0ab204640c6815b0542030a08dc0bf02b61d649228417084a037627189ce817f005c0ad8759027a05240c181af01c602fc09885570aa20d143698429084a0ff408e801507ed02fe00b8039007e04f43ac8149030606bc071815b017e13d42a481290232046c00a803d016a10a4b6c817302fa03741174129802e00e401f815b084a05f40dc8128817f005c01c803f027a1d640a48183035e038c0ad86750482077c2348f3f017e0d142a49245002e038c01c803f0232046c0c68015007a5b5405b87c705d2208c61340bf8cea1c743698429084a0ff405f89af0d8212cc0bc9062835f005c0ad85c7068a10a421285ad0a76151408c41838eb204f40a480170072056c0b580270b8e09040c181af0a8a078c2d741af8dde02cc0b9940a830700fc0ef8469030a525c4ee894900d2264a09ec759027a009c09e86f1002e056c05987590b8e060c20e814f036a105ca0581390ac216ac05a41838eb2056c00b813d02d6171c01c803f0e1613d433a83530de202cc0b982e5030615842d580b50172006c00a801d05d2117433381c9035e092c5ac8ddb052e0634aaa8f3f041608020c1c16502a60d2c05c416b85e60d2209ec15b027a107c0aeca0f09ce23f209ec0170072056c059875913b612bc0a781b505fa0684a05816b049100e61c5803880f306940d083dd0115005e09e8759004e057400b815b00f21d6425781a503420f740c482e5030506261c5808a8307005c0ae80790eb212bc0d082492da200fa0b5c0690576252a0aec01702b601e43ac86ef029205740c1816b060e10440d5818903b6095c23041898356027c0598173077d060e3ac80790292005c0c7818d07f24914217415d87ca0f8c3ac8079029204f400b816b068a154c045803f02fa1d64377815d03b105f61ab835882d71d64377813d070105261ef81a4827b005c0ad80790eb2171c0c182f9031e05244b081a507be2bf200bc15b00f2107c21480170b8e0be40c7895912c21db43bf896d07ea25a200bc15b082610a420f80790eb20d2400b955f29a1005e3ac834906a2005c36e84e709c6) (q (ReplayFast.packedGroup 6 0x5c0608043018a1d6479f8615022e4b5c02687c72aaa2354174866d030e433c97e90d680a70ecc1d28230804f005c0628053004e02fc06580d080a7015c03d805329b9015e06580c3004e005c3ac8453071e015c2748075019a029c069806915c5034e0138ba30ede2e82053c24f14cd01d601380a700ea1dec3ba8bb500d229c203ac027014e01d43b88baf00d229aa066c479195901ee029807b07620074178408da8ee1f0c42d80cf004a141c9e3827301fd01ee231805301861d64013965f011a09b402182af06320ba4066818d00f6034c0f682bf056a57ec15540d384da123c15780d70b7e037406982e281bb0abc0f781d50559035e13682bd05ce0b2ca5f94e3024501ee013875900a6597c04680c3055e010c18c80cd031a0ba41369635034e078403d821f05ce17dc0b4407b84da123c3ac807b01a607bc66b822281a71c8430f873709b6048c2b289352ce501ee15782a505be06c403d40cd81d208b490b81be811b1d64b2f8027019a19f433d91c121f246147c891b51656067c04690af034e03a2066c75903b2014c06180270eb2597c22a801709ca034c03480fb07ba0e3c153844d0619030e060801680a7005c0578053088d022602c8055014501667b584b91ee901560cf808880a702fc3ac846b07ba009c029805500d201640658057014f2aec3ba8771197501663ac846b07ba015400b805900d2139465840598eb211ac1ee805500d2005c02c84e5195d01663b7875908d60f7402a8069002e032c2728cac80ab005c02a8a6714ca1dbc2758a6280ab005c02a8a710ef613ac5364055802e1dd43b884eb14d5014e01380c300a6015402bc4e5002d01560138b8b12562e1a029c75908a211ac1ee83a1096e014c0ee92370ea656a454e856280a712dc2b085ab03d1009e05f8017018a1d64029836500ae06d41ef826b004e11ac153844d01760bd402a4057802e13ac02b80a7076200740cb805905ea09ec00b80c100a60d9402180c501661bbc18d83c307ca0f641fc8411151204e40c74057802e13943ac80bf0196033422c805306ca05ec9838056814f014c00b80af06ca02fc065922109ca011c02bc0170182010c3ac96d1014e0dbc33e8056819713ac00b4053802e03143ac8053004e032c13d80d7246e13ac17a80810cd9035e00b84eb0601032e3ac80bf002e031402980270eaa07640664053802e13ac0294079846a0b941874053817e1d6406e830101ae13042ac80cb00f2014a06ed23708be0bd42e440d7874a1d6493686a1076602fc180861906be032c066c07905f5032e12b83a5076602fc00b80c50eb211ac02a80ba817f13a400b40b9802e030415785bf04b1029e23d8b9e80a7005c17d84ef0182014c03a8761197e09fc53740a3a31e12e48b84057802e0304062811708d212e48c78f750b7e015c980938916fd023682e90f923824614afd8f9080ab005c06080430eb210dc922861d103a1b54a8396d10106023427880a300aa2e545d481bd171a125c8c040a3973a2e945c88b9b170e2dcc24b88fe80ab1d6421b86d5103a1d7c02a8b9713ea2eaa046cbb317621d7c5cf4083802e0304021867b00e646047c693c7233901e633a8af3019901d65368cbd00d22ec2029c01709e613bc060805300ea2c7c3ae849480eb320c3ae8c8480a74c0c52b80691701009e1ef8274802f029c01c8075031a005c0138053011a0b4c19480790eb200fc1448be908d216fc04180a30b8e272425081a10e42262c14f8f528147005c1698329011a014c0418353004e01e401f828917d216fc23480a701660b5402b82d9260206b46f29071028202d405c81c917ba006c00a838925c9020e00b802700f200fc144808305aa0b648958b2b20e1020e0138017007e2fa403c8289017e15ac04182d7112a06c47a740838eb2124c00b802700f200fc1448be90b7e3e447c381f70cf61cdc1bb4075814e014c00b82d30652009c03c875900ea124c01c803f0512020c5f4819f019501d60538053011a01d400b8027014602d40d68039002e009c01f818517d2015c065c193017f3ccc16b8f2481470174028803f030a2fa40cf80d703263ccc8fc8f2480eb005c169875900ea0074051808280eb005c01382d3065201d403c87590195020e00b8075004e01e43ac8082814f005c0138053011a0b4c194807500f21d640d5818f014e02fc02880cb86ba054422c8082817f005c01380790eb200fc0c28469067d029e00b82d3065201d401380790eb2124c041d73902920c1a029c08d02e6005c169832900ea009c03c87592a720fe40298257092605440d382cf002e009c03a80790eb2007400c80b5035a029c05f81a502920f74041803f05122fa402b824905460a7c0a38f10817f005c03a802703960f440ae40a7813e06840e583d52dda1a741c9408d802e009c163407980020b1a013c079004e005c16980b302e6096c04686ef014e0d041f1826e811b1d6400b82d3046a028c03a84af004e005c169808d294e100c978801705a6009c04694a70eb208d40518079000201d41478d412d8e10646c885172e7102363ac801705a608d40518079004e58bc0464079804e005c16980750eb201e405f8019014612bc0d281a1161102fe03c8027002e0b4c03a8759046a028c13881a1095d01e6013801705a61d64120924504dd009e00b82d300ea) (ReplayFast.packedGroup 6 0x46fc02b94ef0f8a48143e187db0f7e47643e388d500c2004402880c1069a00c482f805920c2508c811403180260e0c05986d72166369485880ef284641ca008c01300c2006c00b838300aa46fc02b94ef0f861f6c3dd819f0062119423380630a1e051c0198011065a5132031c013237e0e0c82f906106ca008c30f84dd208d0186009801b002e0e0c02a91bf00ae119423381b303ca416c019c013070653bc3e187db0f76067c0188e1f0a1e44bc0a39469006600441ca800901aa1b3c035837f0536209c41983651c51016600980b31b1e03ba02bc0130166413c71e8365232651a402880c101de0d3400140558026006c00b838300ae46dc8278e391c76066c02a91b90122187c0a39469024a464a02ac013209e066c13d83f300aa111a02bc0132bf6416a02ac013070652fc3e187db0f76413c893814700662cdc24b95ec8037005c0f881ba802f005c00d804d802600048c1401b802e049c00b846300360134062929c809b005c0d4801b802e1764062846302b2005c2ec801b00020314231807f251a1efc8ec804d044e06b4ab680170002006c23185d9018a01fc0268227035a00b413682d922ee278c844404d802e000400d928d0f861eec3df8025011e03140168141009a084418280b5008201b425b83d722fe45dc8b791650d0a1594a2a9180809b005c06285d9009a05d44a7404d8036005c000826d018a248c012808f005a118c14b832d088a026c342917f0f7e46048bb88b522dd01160099182803b031418281cd00ba0d7418885d9016600b4260821d07de564c26282910de614b40ab870527a206642568111020a123200dc01700023da200bcf3f21a6005c00d84b70982073c30a93e10bda35bc2828953003a4f1c86e401da9761f0c3dd90dd008a01ca00dc017039e1854a5d87bf030a123c047801b039e005c00e8463002602cc87b90f50d0a174c079887f008d0076009801d21ea131487b401d8c2a52ec3df8185091e023c00dd0f321ce22d48764017a1a60e2c00b81cf0c2a030402880b5088e02cc00d8dc721d208f41b1803b0572405200dc017039e18540608051016a111c059801b003a00ec6e1823c803b030405990bb1b520d8c15c90068037005c018848f039e185404784470182014405985f704f6006c897801d23d2233c46b88b50f92026c227834d1b760d8c808401d818202cc6e68363202d006e04890ea802f030402880b5088e02cc0e78d391e7a3cec1c5823d06c63d0401d8f0f1e6e143c442827b1e85005687b8013802e031400a82e5002a004c3ac801b0dbe015a00dc061003a00540098759294e58bc1fd83f309a6018c00d8d9100b1006e03a801d002e004c3ac801507f6134c03094a707e6018c15b962f018209bc14b801b0b6e13cc02a807900860264026846900f9013600b80c10086007400a823f00ee04dc02683ca80f30fcc8e8835e80eb00740098759002a0fec2698061294e0fcc031962f0b8e0f1402c406380261d6493183152445018600a80130eb21b6c02bc3fb0e65007600d87590026005400b841b083e031400e8597294e09bc07a80ba803b005c0098409083e005405792f0802b005400e806104f6007400a80c30026025c0658057083e1024166406180261c7405c820900e60b8c12c81b705b64ce202bca8908521054166401f80ae01844d6401d8196004c00e8413084a063400b80c5016600543ac84c90036047c180801f00320d1c08e8162803b005c2758017018a02cc00a80130eb2132400d82cd07f20c04207834700390186199897480af2da45ad832b16bd015605e8beb18521df4612401d831a063cb5f811e802b005c060801709ca1d6400d8055002a005c062801d0166015c030835f0c3252bc1d383b3036a02041c840618eb20764009906d002e031438e804301065b445d38b89005202a40304059802e03140d5818f0c05015e3ac801320da015401681d906ca010c04196d1174e2c3c01485bf0385007600b87590dde012c17e80432da2020c58e8e331b8613cc206401b80261d645fe401580261d6438a845924221cc400b80130eb2498c0169223076a0eb41d2831500ba010c00a801b0e2a48443c380d900aa0074212842909920fd41a3811d00c6063c5618a890b6e13c42b1401d8eb2004c91183b324c60c5437883b5075a0e9400e830e80ab025c061404d8186004c38e804d21c23ddc59c80550aca06b4a6e9198809b005c15b80c3009a3cfc7b68469097231fc56a8c84809b030c009871d004e435c59c80550aca06b4a6e917a804f0a34b484013802e03143ac801305fa06d401383db074204540618079045d004e00b80c50182009c14b875909d213ac272804701a2563c24e835f0086004c026867d00ae01642348c9d192e18e4109804e80b3436c25c90ce80af005c06084e5004e13a427580d1093a0d7c02180c5008e004c026867d031a2a7c79f859d089d013608b8059033e028a009c0170182139401384e909d6034424e835f00861d64ac783e3008e0a5c026846900ae022402c81ad004a02543e187bb00ea19ec05185bf0026323403d918501fa0ef203dc4b9092e0de45ee812e80eb005c060804308d2323c54f81fb231e20e48b84057802e0304272802709d213ac068849d06be010c14b8047009a11a43ac958f05de19f464e8c970c72084c2388f64809b)))) (q (q (ReplayFast.packedGroup 6 0x7fc60684291601020600b808114c6080c50d40878a8a16b2040c10108522902019c017188e080c102803280f708fc00b846508ce03ac198832b010e080c102808900f602040808a3a80f70cac11f801708ca119c075842504c602541be807b0202290a04ac013104e20b448a88bb0e7e1cf433c864b0d221a342fc8c4c81132b340808a4c810f004c6258bc1188a10943258973185d01f6004802300be006401c800d0086174c075878500fa021c198832b011231245e0807f084a30ba044c009007203ac00b820508522f1c51d807f02122eea043c00901d600e403e80170106081421480870646313c524807f021230c2043c0eb1842290403f81091799020e6718c4700fe0c8c6308425181901f600b807d084a02040418203188e0c8c6064083958e0c8c5574081802e0cc41958aa104062f0203ec01700fa0cac03d807f1892080c564407b80f6005a03ec01700fa01fc630820315a101f603e801680ff004c1e3823f012d01f6588820319c501ee6178203156d017e0e38038804700640048039001a010c23185d3091602cc00b80230f3e007c22e8067040607f4102807b00fa02bc058807f00bd01f600b820303fa01ec00480b308c625bc03e80ad00ff0404145940a80f7118c22280af15060ccc53a401f802e002401c800d0086174c231801e8047006400b80090072003402185d308c601ec00fc06504062a24214801f065a008a03dc0090072003402180170ba6118c03f807b040a07e403a407f801200e400680430ba6118c245807f04ae019a03fc0af001200e4006804308c6174c24580b302a601f600b820503fa01fa00cc009007200340218019038e118c2e9879d08ba1e8424580090166005c2338067040607f4102807b015a02bc03e807f944e0ccc50e407d802603aca058551051657ac0808a7d14f22a142c0835a80f754b42ac805e8073030401c406780ce01d603a833300ef27e40578b4e80eb2c94057898a80cf0024059801708c607e40fa825f2816016c1458101152a0ccc58040198ba6118c3ce800d002e111c021801908be014c47681fd00cb0194199832b16e501966238327173d006600684470086005c2e9846309160024059839100320c8c1968331136e008c62380ab0462080c102828300672b1c0808a488033111c00c9221012d006601985d308c61e84380879d09160024059801901ce1d0c1f686bb04760a5200cc463006602cc2e9848b003204cc0634019802602cc23185d309160e4400b81f10012500400684470086007c01987a10e021e740758c032a224fac03280190442019c2ae85050cda4ecc3ab86af0bfa062c924804f1512009404d81130f8e1f0c3e288d510b64814b1a80db00e60654a248373040a58a48444065801a0192019c0b308c6174c2458391001a111c02180170f4200240f8849d0bd20d540558075280200cc3c581d7007a5b440118065003d01d6006844708c6174c3d0849d0bd21c043ce848b001202cc073874303ba040c032c4470086005c0f8846305a210449248a888067118c2e9848b0166005c00481f12972037a011c32306622dd2006c5d30166118c260821d07de0d94299852d001a1c14008956500461e749d982d108ba1bca011c4630166174c260821d06ca0fbc296800d0e0a004402e91f10a66122c01183b303921304ab281550011008e05983bf0c261cba008c303137500363cf87a116ae1c5418c830928fd002600b800904da00447b48e0d22de38442e9917f00464594260836500c645dc00691808047002400b80331ed240dc8bf916f298a1f0c3dd87c711be1efc0a380251c22383413681f103820124035829f2da20c9c01183f32301008e136808f0046002ca2a84d70e461c7c2b3839b0bba5752004c01703e2557c0198075297e1f0c42d87bb0f7e218c047802b0022002415890491b12361482b846708ca01dc02b9041107201240138145053620f44658891097203fc9b5810700ca17bc30584a880f31c7c1a740778ba636146c49049056213041b2806320a2003482c4009802e07c4aaf803300ea52fc3e187db0022051ca348e1f00121c6412c91af231a130403c400980ea00cc00b81f12abe52fc3e187db1c3e51a40a38011096e01dc00491af231a01e67188365234e018c16091b080c70fbc29685d30166018a004c017028e52fc3e187db0f7600ac122850f27e200241ca85ed00d60dec26c970280ef090c1b282fe80eb005c0f8955f006600440598f1d1efa06dc9a187190a1e3dcc25b83ef06ca174c2968f851f1616ec0b3889b1126237c43b825d1f1a018e342830880af57ec6c48d85011a4102019c0570066030402880b506ba111c00880b3002e07c42e9838b09ea131413e809f00c205b403186ef0391018e22380c10716004400b81f100a20d7405a80330ba613d413e809f0166015c262806102da018c1f881c880c7015c00880c1088e0e2c00b81f100a20d7405a80330ba613d413e84c500c205b4a56860100e6557c043801908c62a7467d947f049a120c0c0872a80c303041c584f5088e0624a5683e30332158c10e84d080af004402ac0b30ba60e2c077869d0d5614841f8403381820144008801703e2118c2e6834d0356063c05280c106a6173422380b302da4b4c0e44011802200c60098f8e8037004c82d40118026006c00b838300aa) (ReplayFast.packedGroup 6 0xe0c93887c710120b648b59193223a00bc2fb9483028207e40028b350a0a0decb6c9096801f004c1c1803907e658bc0b785ed043a002c8d2400d802600340038383001200e400c92710f8a48143e187bb0f7e476401280490972003c88980232cc201aa011c0130012005c1c6803d22ea050410281f92c32423c6f1963d28e1003e00980170032001c0048039001a12e48ba819f1c361244012838324e21efc047804906e21f1490287c30f7647643e3880905b2119c075829f04a608140fc80790046003c6f194b9211d008e01280170346095412886cf0be22b12006c013000e0e0c0048039003249c43e292050f861eec3df82d9004a023c00b846508ce0034248804923d60dc403693d3052e0a6c0a2820503fe58d488991271bce35bc9f085f50bde01e413b400d801a004c00c8009002e001c1c1803903fe067c0c895ed2326449c850824707dd00360098007007e003433a8383001200e400c92710f861eec3e3882305b2005c232846701d6008c1938071027e08140fc84f3170e2fb4573872d084610a42088cab18ae32c463495c70e22209c393883f15824a42011c0130cea0e0c01c92710f8e208c16c8337052e58d4019400d8026005c0048039000e0e0c011803f001a006493887c30f7601c40ff81f100a6133c09d919e80a7118c023400d800e008c006803f802613048cf403380265b441c140238026001c1c180090072006493887c30f761efc012808f002e124402491eb06e201b49e98297040a07e401185c7006646fc88991271bce0232019c013001200e400c8007070649c43e187bb2cc247aa011c07500c90036009800707060ccc00640198026001c7c7400d88c6011c4ec400780323e2c0068019235e45fc00b800900721a1400f800705d219d4a7787c30f76216c61a8039071a05bc172821d0216466a00cc00705d2005c0048039001a1a1400f867500320b6493887c710460cdcb3096d08033005c004800d0d0a13ac01c801f03e20064a5c80e080333da40278f73274a01242438072800f005c0048039001a1a1400f85d30032001c05b8311008200cc011803f1ed23df47c6804f091e00ac2dd85650c3e136c0368925289500fe1888017004a49c43e187bb00d60c9c4d985bb22de20e48c64007802e002401c800d0d0a007c00c8007006700e400f803306ca014c7be916f007e46ba029c039003e00cc1b2805322fe466c7c5802b01ee20e2029c3650072014c7b48f8d1ee6123c30f94b91072135c79889710f71014e01c802528ea1f0c3dd8053230220e48ce40538f861eec01c8025001617b4b1796d113ae01ac024916480673e148de91bb001617b4b178d3a800f005c0048039001a1a1400f80190ba600e400f80071caa39448c08f8d236202340cf85bb233a11fc064400789e200e400f8007004600cc7be916f007f46343899327107100ce30f84db0b7615940148f691ee6013c2478839125a512a014c5650c3e136c047802528ea1efc3e4945502ee4592011d17f1c9a46bc724919b011a3e2a003c4db0072007c1f795650632148c0d68007235e3e2c0cf8810800f0c640d684db03e2187c0118811000e0282011cf7d001617b4b178028800f00ac2478319035a01740f885bb1022514c2199249033e001c4518c0508da565200fc26d00860964162848f005606dc1718365011e51d45a582dc8033004c00f801703fe08140048039028a052c0a0800d0ba603ac05981f108c6119401984f100461c5c01f823100a6025c00c849d00b609e41418391047e00f43c78789004250042c9805f0646019c03b807b104e0df46318c651796195cad1872d12363174462927a80f7004c48a883306d61a5439e8c6480ef004c6708cdf18be56b4b4a95a280cf1ba43758ce080bf30bc622836b06fa1bac8f3403f88c600242e9800d002e08140ff801f007200cc01184f1007e2dcc0348c36807f004c006801708ca08140048039028a052c2e980eb064e2de401f869b174100fe009836b0f1e1e245d18ba52b5a1ba4413891510660bb4a4d4033936604846c1402380720e3404b832108462b0a00fc1410012118c382801f07120f9a00fc705074a0ea40068685001200e400b81f107aa025c01e8019007e010c278805d06ca559418c8a9b03d1006600680090072025c00b81f903fe08140a085d301d600cc2788563003201fc6248b0316a20c8c0bf80ab04c2303a00cc01703f207fc1028b3f159e30bc055817f064609845e5400d8ba6002401c80eb002e118c00680430032059438287a100460cac02f801f07aa019c1028c4900fe30ba033ca4b00fe290a02fc00900720034021802306660cc42e9846300321c143d08165002e122c075805f00ce080c0fe807b00ee2854214844a80ef0f5403f807680f728a4057894680ef287c057893c80cf017c0048165074a00e4075806714ca0f5403f8a4e80bf0e9400b8009007203ac10281f900ce0f5401980af16a201fc59f403393f601fc4dc4023801200640b280170ba6008c019820503f201da019c01714c625140fe80af144d008e2e9846300321c143d0800902ca005c01c800d008603ac00f808307aa0814528807f14d500660048039001a010c23185d3091602cc00b81f10032008c02f807d0f3e12740298231012e016c1dc8283180a037c2c9807b00660c8c0438081040a)) (q (ReplayFast.packedGroup 6 0x24002801d01020b5400a814101160a5c008808100be006a00ec005012201da00ac08105aa005400b801b033e493c038401ba976011200cc0050715005e0d6800c80230ba4005400f800e00241ae400d800e002405a400b800a111a004c0050181001e0288005800a011400880430032001c93887c310b61f1c40488d505b2002c0028009001a014c01985f7073e1be4a11960504560504035803f032e102c2088036801b001c008804303a6002e0088007001e002c002800d000a0024252801a801f0014022400b871a00440218019000e0b64002800d002e0112003c031000b00140038f68800b003c01680110086006493887c71046001c004916521a600748c086790016128c03e85ed000a01ccb179036803b0274007c0110086006493887c5240a1efc43187c710460b6404780070012459470991770922012426a88b52bba4604342823904f60284869866d2bce16ec303862b0106007425340078ba600840078011000e3dcc00c8011008647e41f98072800f00ac000801100860064004808f24e21efc3e187bb10b6007c9e384a5004e03fc9b580730536141c014800720a100a6247802b00920dc425c88630032002426a95dd0fee54d200fc0110086006493887c50ff2000400490dd232a067c02b85bb00da01e40a081b1212258640d3860113ae2bfa007c021000200440048019006a003c86e919500524672007c0110086006493887c310b600ac000801f01fe46f400790f4806b00440218019001200d402484b91f1a35cc039812b2686121c78e403580223dca010c0110086006401092710f86216c01a803d021e0044021801900020024b6889d7004e002c8ce403d8056006425b8c12806b027401080350022010c00c92710f86216c3dd80010012001c0088043003249c43e3882305b2467433c966100b500d600880430032008493887c71046061416c8009007a467482086790a1e00d4032862f212100f600484a5003e4162010c011009e061400880430ba6006400493a50e323c7418f804b008e00f41b0836703ba51ec0728d4b0a46021c11a8021142e01042828f7309be3e32025c01100860064b6889d7063a3d2a023c019008e148c1f9804b0c3e3e32025c48f002200247b98f8d1e62135c5fc94c2808f516401e80110056123c00c80091ee63e3479880490c3e135c049856b10f61ef4037838d052e036c977400f8022010c00c92710f7e0b64047800f0011007e0088043003249c43e388d50012187c26e8dde803b01a402d401189820044157808100c6007a008c011003a00560268014803b00641b284c10096002400e8f3f011e49c486990ed0f7e123c45a806321e9004600884c100321fd43e09271012a006400887f50f8249c402e40118022006416c80310982006416c806300b90046008804700bb00c400484c106ca3e142dd83ef0a4600642e98f8d1ed2187c26d848f0b463cc41fc830b05ca18047a896d1012e2e6a023c011008e002400c9271033e1f1c1b288d51046016c032808900d20ba418c81ad00f216ec8bb91bd1ade16046ef4011808e002400c809924e2067c3e383651046016c032808900d20ba418c81ad00f216ec8bb808d1ade141400840478012006433c8047033e02647c64047803219e4023804500fe4602023c00900320d9433c804700ba46f47c685bb225e01e482c81ad036204b4855405d86ca017403f808c80bb002402e85bb062601e204cc4c1012b018c0184047801200641b286790c66011c03f803106ea023203fc4c100c5011e8de83751f19002600c809522de09647be927105b2463400487c70f7e1f24260836511aa469c04c85f50bde018c7188e2d011e123c1e591b12c9e187c26d856f10f615b403f40118ba6130434284c5008e00441ee8d0e8133096400c8f7d001202548c684c10016018c8d84095a2de127c0218019097202549d28f7d00e60b64a349049071a005a04ac00121cd017e905805e802302cc0084013816608f2001c0130005001600281d4811b004c8df4089800a1102043c0b30785020e00293008103004c1c1407f8026579203ec0052afd01ee05981c880f300141064077802646e203ac013203101c6002820680db0014107406b80264692033c01320e50196002833880bf001419a405b800a0cf2029c013223900fe0099046805f004c85f40258026408a011c0131b9d00667c58019093e010c8bf84b900924f4c00090f300e646bca34823720ae1f0c3dd885b000f0e340034019a336004c00280b322fe00047c58019238e46bc879868509820d942e991bb01f2033c98080110a0a05046874019800a3e2c8bf8001091e023c01191c50032136c17191af1c9a392487982370aca067c06787c70f7e20d49fb850d0a0e208c0b0862480470d948dd4019800a0fbc29183651f1645fc00084db05c646bc87980f9046e4c041f587c70f7e01a4411887708ea099200bd4bb0f86216c3dd8025097220e409a936b038a4f82007c3750c5a5772006c013233d001e012802701fe20e40e2936a800b00140038013238d002600991b2800b004c003802306ca46fc1f78017001200e400c800d001e00cc1c192710f8e202416c846501d646cc0398601012e5bbc2dd8375033e2a5c5b38b9b0df200143f184110a7e1a6c63840238026005c0048039000e0064006800f0066) (q (ReplayFast.packedGroup 3 0x2001c00900320fc2000c00b0006000403d400580221482000c001000a05b2000c001000a0034003800900220182000c011000a015400040098ba60002001c0030012027a006c00303ba0032001c009001e0014005800d00020e2c01c81272a5a0154001827c8023001401c4007800e00241a14001800a00e40058017000e0024018801104f600740228001002600bc01295fb102e02341a680668027002c00b8005001200c413d801d008a0004040803b0026067c11b87c30f8a216c3fc8071028201640868084802700240058005001a00c413d801d008a000404080230c2a01d41ff80128023002c13d80190062) (ReplayFast.packedGroup 0 0x9000e0014001800080131aac00040078d3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35266 : (runProg 6 (evenMask 217) (s35266,get4 s35266 0) p35266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h85 h94 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u98 := (R u104 (R u102 (R u101 Z1932 101) 102) 104)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35266 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3485,Z7179,(R u1 Z3 1)⟩,⟨Z790,(R Z4890 u8 8),Z790,Z790⟩,⟨(R u85 Z1493 85),Z5481,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R (R (R Z2590 u98 98) u116 116) u118 118),(R (R Z6545 u98 98) u110 110),(R (R (R Z2590 u98 98) u116 116) u118 118),(R (R (R Z2590 u98 98) u116 116) u118 118)⟩⟩,⟨⟨Z187,Z3708,Z7341,Z187⟩,⟨(R u27 Z954 27),Z5067,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u94 Z1646 94),Z5714,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R (R Z2884 u40 40) u52 52),Z6736,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨Z486,Z3861,(R Z7506 u110 110),Z486⟩,⟨(R u85 Z1177 85),Z5174,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u121 Z2106 121),Z5963,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u108 Z3090 108),(R (R Z6880 u52 52) u116 116),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z647,(R Z4783 u8 8),(R (R (R Z7764 u52 52) u98 98) u116 116),Z647⟩,⟨(R Z1330 u30 30),Z5369,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2341,Z6199,Z2341,Z2341⟩,⟨Z3284,(R (R Z7025 u70 70) u110 110),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3547,(R (R Z7211 u52 52) u116 116),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z825,Z4926,Z825,Z825⟩,⟨(R u94 Z1542 94),Z5503,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u37 Z2706 37),(R (R Z6586 u52 52) u116 116),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z321 u8 8),Z3752,(R Z7387 u110 110),(R Z321 u8 8)⟩,⟨Z1003,Z5088,Z1003,Z1003⟩,⟨Z1773,Z5750,Z1773,Z1773⟩,⟨(R u121 Z2932 121),Z6767,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z512,Z3891,(R (R (R Z7553 u52 52) u110 110) u116 116),Z512⟩,⟨Z1202,Z5197,Z1202,Z1202⟩,⟨(R (R Z2168 u98 98) u110 110),Z6012,(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨Z3172,(R Z6916 u70 70),Z3172,Z3172⟩⟩,⟨⟨Z689,(R Z4806 u8 8),(R Z7794 u118 118),Z689⟩,⟨(R u27 Z1377 27),Z5400,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2403,Z6286,Z2403,Z2403⟩,⟨Z3316,Z7048,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z88,Z3591,(R (R Z7261 u52 52) u116 116),Z88⟩,⟨Z885,Z4962,Z885,Z885⟩,⟨(R u27 Z1564 27),Z5549,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2778 u38 38),(R (R Z6674 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u104 Z386 104),Z3784,(R Z7424 u98 98),(R u104 Z386 104)⟩,⟨(R Z1039 u116 116),Z5107,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5786,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u57 Z2948 57),(R Z6800 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z565,(R Z4741 u8 8),(R Z7650 u98 98),Z565⟩,⟨Z1231,Z5258,Z1231,Z1231⟩,⟨(R u108 Z2256 108),(R (R Z6064 u70 70) u98 98),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3239,(R (R Z6943 u70 70) u118 118),Z3239,Z3239⟩⟩,⟨⟨Z747,(R Z4843 u8 8),(R Z7846 u118 118),Z747⟩,⟨(R u27 Z1395 27),Z5424,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2456 u40 40) u44 44),(R (R Z6335 u52 52) u116 116),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3373,Z7081,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,Z7292,(R u65 Z130 65)⟩,⟨Z921,Z5020,Z921,Z921⟩,⟨Z1603,Z5634,Z1603,Z1603⟩,⟨Z2831,(R Z6703 u118 118),Z2831,Z2831⟩⟩,⟨⟨Z429,Z3825,Z7459,Z429⟩,⟨(R u85 Z1122 85),Z5144,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u104 (R u102 Z2048 102) 104),Z5846,(R u104 (R u102 Z2048 102) 104),(R u104 (R u102 Z2048 102) 104)⟩,⟨(R u121 Z2980 121),(R Z6846 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z605,(R Z4761 u8 8),(R (R Z7735 u98 98) u110 110),Z605⟩,⟨Z1250,Z5317,Z1250,Z1250⟩,⟨(R u108 Z2274 108),(R Z6129 u98 98),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3268,(R Z6981 u70 70),Z3268,Z3268⟩⟩,⟨⟨Z768,(R Z4869 u8 8),Z768,Z768⟩,⟨(R u91 Z1428 91),Z5454,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u57 Z2497 57),(R (R Z6387 u52 52) u116 116),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3433,(R Z7135 u98 98),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z7190,(R u1 Z9 1)⟩,⟨(R Z799 u8 8),(R Z4899 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u94 Z1530 94),Z5487,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2615 u52 52),(R Z6551 u98 98),(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨Z191,Z3718,(R (R (R Z7358 u52 52) u98 98) u116 116),Z191⟩,⟨(R u91 Z971 91),Z5074,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1651,Z5723,Z1651,Z1651⟩,⟨(R u104 Z2905 104),Z6749,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z497,Z3873,Z7510,Z497⟩,⟨Z1182,Z5179,Z1182,Z1182⟩,⟨Z2124,Z5976,Z2124,Z2124⟩,⟨Z3105,(R (R Z6895 u70 70) u110 110),Z3105,Z3105⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z4791 u8 8),(R Z7768 u98 98),(R (R Z669 u69 69) u109 109)⟩,⟨(R u94 Z1345 94),Z5378,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R Z2350 u38 38),(R (R Z6219 u52 52) u116 116),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3295,(R Z7030 u70 70),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R Z7232 u110 110),(R u1 Z38 1)⟩,⟨Z829,Z4934,Z829,Z829⟩,⟨(R u94 Z1546 94),Z5507,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R Z2722 u21 21),Z6599,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z326,Z3757,(R (R (R Z7392 u52 52) u116 116) u118 118),Z326⟩,⟨(R Z1013 u52 52),Z5094,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1789,Z5767,Z1789,Z1789⟩,⟨(R u121 Z2936 121),(R (R Z6775 u52 52) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z524 27),Z4177,(R (R Z7557 u52 52) u116 116),(R u27 Z524 27)⟩,⟨Z1208,Z5212,Z1208,Z1208⟩,⟨(R Z2195 u44 44),(R (R Z6016 u52 52) u116 116),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R Z3182 u30 30),(R (R Z6922 u70 70) u98 98),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4811 u8 8),(R (R Z7834 u110 110) u118 118),(R u94 Z709 94)⟩,⟨(R u91 Z1381 91),Z5406,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2418,Z6296,Z2418,Z2418⟩,⟨Z3322,Z7052,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R (R (R Z7279 u52 52) u110 110) u116 116),(R u1 Z92 1)⟩,⟨Z895,Z4975,Z895,Z895⟩,⟨(R u27 Z1571 27),Z5569,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2810,(R (R (R Z6689 u52 52) u116 116) u118 118),Z2810,Z2810⟩⟩,⟨⟨Z396,Z3791,(R Z7431 u118 118),Z396⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5112,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1878 37),Z5798,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u57 Z2952 57),Z6804,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z577,(R Z4749 u8 8),(R Z7673 u110 110),Z577⟩,⟨Z1235,Z5273,Z1235,Z1235⟩,⟨(R u108 Z2261 108),(R (R (R Z6086 u52 52) u70 70) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3247,(R (R Z6949 u70 70) u98 98),Z3247,Z3247⟩⟩,⟨⟨Z753,(R Z4852 u8 8),(R (R Z7851 u52 52) u116 116),Z753⟩,⟨(R u27 Z1399 27),Z5429,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2467 108),Z6342,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3380,(R (R Z7091 u52 52) u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z161,Z3652,(R Z7304 u118 118),Z161⟩,⟨Z928,Z5041,Z928,Z928⟩,⟨Z1626,Z5665,Z1626,Z1626⟩,⟨Z2850,(R Z6715 u70 70),Z2850,Z2850⟩⟩,⟨⟨Z455,Z3830,(R (R Z7476 u110 110) u118 118),Z455⟩,⟨Z1148,Z5153,Z1148,Z1148⟩,⟨(R u104 (R u102 Z2052 102) 104),Z5850,(R u104 (R u102 Z2052 102) 104),(R u104 (R u102 Z2052 102) 104)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6852 u52 52) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4765 u8 8),(R Z7739 u98 98),(R u108 Z609 108)⟩,⟨Z1254,Z5323,Z1254,Z1254⟩,⟨(R u37 Z2284 37),(R (R Z6154 u52 52) u116 116),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3272,(R (R (R (R Z6997 u52 52) u70 70) u98 98) u116 116),Z3272,Z3272⟩⟩,⟨⟨Z773,(R Z4874 u8 8),Z773,Z773⟩,⟨Z1447,Z5461,Z1447,Z1447⟩,⟨(R u121 Z2529 121),Z6400,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3446,(R Z7142 u118 118),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3512,Z7197,(R u1 Z16 1)⟩,⟨Z804,(R Z4903 u8 8),Z804,Z804⟩,⟨(R u94 Z1534 94),Z5492,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2632,(R (R (R Z6555 u52 52) u98 98) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3724,(R (R Z7366 u52 52) u116 116),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z980 91),Z5079,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5735,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 Z2923 57),Z6755,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z503,Z3878,(R (R Z7528 u98 98) u118 118),Z503⟩,⟨(R u85 Z1187 85),Z5187,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2136,(R Z5991 u98 98),Z2136,Z2136⟩,⟨(R u57 Z3112 57),(R Z6903 u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z673,(R Z4796 u8 8),(R Z7785 u110 110),Z673⟩,⟨(R u94 Z1352 94),Z5383,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R Z2355 u38 38),Z6233,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3303,(R (R Z7034 u70 70) u118 118),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3570,Z7236,(R u1 Z42 1)⟩,⟨(R Z852 u21 21),Z4940,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u94 Z1550 94),Z5517,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2762,(R (R (R Z6659 u52 52) u110 110) u116 116),Z2762,Z2762⟩⟩,⟨⟨Z343,Z3762,(R Z7396 u118 118),Z343⟩,⟨Z1021,Z5099,Z1021,Z1021⟩,⟨(R (R Z1813 u97 97) u103 103),Z5772,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u121 Z2940 121),(R Z6783 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4585,(R (R Z7563 u52 52) u116 116),(R u91 Z546 91)⟩,⟨Z1216,Z5218,Z1216,Z1216⟩,⟨(R u108 Z2203 108),Z6028,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u94 Z3197 94),(R (R (R Z6928 u52 52) u70 70) u116 116),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z728,(R Z4818 u8 8),(R (R (R Z7838 u52 52) u110 110) u116 116),Z728⟩,⟨(R u91 Z1385 91),Z5413,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z6311 u98 98),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3337,(R (R Z7064 u52 52) u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R (R Z7283 u52 52) u116 116),(R u65 Z115 65)⟩,⟨Z904,Z4987,Z904,Z904⟩,⟨(R u91 Z1585 91),Z5582,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2816,(R (R Z6693 u52 52) u116 116),Z2816,Z2816⟩⟩,⟨⟨(R Z400 u70 70),Z3811,(R Z7448 u98 98),(R Z400 u70 70)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5123,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u37 Z1885 37),Z5805,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2956 57),Z6824,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z592,(R Z4753 u8 8),(R (R Z7678 u52 52) u116 116),Z592⟩,⟨Z1241,Z5295,Z1241,Z1241⟩,⟨(R u108 Z2265 108),(R Z6094 u70 70),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3259,(R (R (R Z6955 u52 52) u70 70) u116 116),Z3259,Z3259⟩⟩,⟨⟨Z758,(R Z4857 u8 8),Z758,Z758⟩,⟨(R u27 Z1403 27),Z5442,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2471,(R Z6362 u98 98),Z2471,Z2471⟩,⟨Z3386,Z7109,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3661,(R Z7317 u118 118),(R Z166 u8 8)⟩,⟨Z932,Z5054,Z932,Z932⟩,⟨(R u94 Z1634 94),Z5695,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R Z2857 u103 103),(R Z6722 u70 70),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z472,Z3837,Z7481,Z472⟩,⟨Z1157,Z5160,Z1157,Z1157⟩,⟨(R u104 Z2056 104),Z5870,(R u104 Z2056 104),(R u104 Z2056 104)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6871 u110 110) u118 118),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z618,(R Z4769 u8 8),(R (R (R Z7756 u98 98) u110 110) u118 118),Z618⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5330,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2291 37),Z6162,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3276,(R (R Z7003 u70 70) u110 110),Z3276,Z3276⟩⟩,⟨⟨Z777,(R Z4880 u8 8),Z777,Z777⟩,⟨(R Z1470 u30 30),Z5471,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2548,(R (R Z6478 u52 52) u116 116),Z2548,Z2548⟩,⟨Z3467,Z7166,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,Z7201,(R u65 Z22 65)⟩,⟨Z813,Z4914,Z813,Z813⟩,⟨(R u94 Z1538 94),Z5497,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R Z2642 u116 116),(R Z6562 u98 98),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3746,(R Z7383 u110 110),(R (R Z271 u8 8) u38 38)⟩,⟨Z992,Z5084,Z992,Z992⟩,⟨(R Z1734 u38 38),Z5741,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2927 57),(R Z6761 u118 118),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z508,Z3882,(R Z7536 u118 118),Z508⟩,⟨Z1193,Z5191,Z1193,Z1193⟩,⟨(R Z2141 u44 44),(R Z6008 u110 110),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z3144 121),(R (R Z6911 u70 70) u110 110),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z680,(R Z4802 u8 8),Z7789,Z680⟩,⟨(R u27 Z1365 27),Z5393,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2391,Z6257,Z2391,Z2391⟩,⟨Z3311,Z7038,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3577,(R (R Z7254 u98 98) u118 118),(R u65 Z63 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4948,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1554 27),Z5545,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2771,(R Z6669 u110 110),Z2771,Z2771⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3775,Z7402,(R (R Z350 u69 69) u103 103)⟩,⟨Z1032,Z5103,Z1032,Z1032⟩,⟨Z1822,Z5782,Z1822,Z1822⟩,⟨(R u121 Z2944 121),(R (R Z6789 u52 52) u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4735 u8 8),(R (R Z7646 u98 98) u110 110),(R u91 Z555 91)⟩,⟨(R Z1225 u8 8),Z5224,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2251 108),(R Z6044 u70 70),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3232,(R Z6934 u70 70),Z3232,Z3232⟩⟩,⟨⟨Z735,(R Z4831 u8 8),(R Z7842 u110 110),Z735⟩,⟨(R u91 Z1390 91),Z5417,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2438,Z6329,Z2438,Z2438⟩,⟨Z3352,(R Z7076 u110 110),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R (R Z7288 u52 52) u116 116),(R u65 Z125 65)⟩,⟨Z909,Z5010,Z909,Z909⟩,⟨(R u91 Z1592 91),Z5613,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2827,(R (R Z6697 u52 52) u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z415 1),Z3820,(R Z7452 u98 98),(R u1 Z415 1)⟩,⟨Z1111,Z5136,Z1111,Z1111⟩,⟨(R u37 Z1971 37),Z5816,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2976 121),(R (R Z6842 u98 98) u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4757 u8 8),(R (R Z7683 u52 52) u116 116),(R u108 Z600 108)⟩,⟨Z1246,Z5312,Z1246,Z1246⟩,⟨(R u108 Z2269 108),Z6105,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3264,(R Z6977 u70 70),Z3264,Z3264⟩⟩,⟨⟨Z763,(R Z4864 u8 8),Z763,Z763⟩,⟨(R u91 Z1424 91),Z5450,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u104 Z2481 104),(R Z6380 u110 110),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3403,(R (R Z7131 u98 98) u110 110),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z181,Z3668,(R Z7337 u110 110),Z181⟩,⟨Z936,Z5060,Z936,Z936⟩,⟨Z1642,Z5710,Z1642,Z1642⟩,⟨Z2863,(R (R Z6728 u70 70) u118 118),Z2863,Z2863⟩⟩,⟨⟨Z481,Z3854,(R Z7486 u118 118),Z481⟩,⟨Z1173,Z5168,Z1173,Z1173⟩,⟨(R u57 Z2074 57),Z5934,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R (R Z3073 u44 44) u52 52),Z6876,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z642,(R Z4778 u8 8),(R (R Z7760 u98 98) u118 118),Z642⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5345,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2332,(R Z6193 u98 98),Z2332,Z2332⟩,⟨Z3280,(R Z7008 u70 70),Z3280,Z3280⟩⟩,⟨⟨Z783,(R Z4885 u8 8),Z783,Z783⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5475,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R Z2563 u52 52),(R Z6533 u98 98),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3472,(R Z7171 u118 118),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3486,(R Z7182 u110 110),(R u1 Z5 1)⟩,⟨Z793,(R Z4891 u8 8),Z793,Z793⟩,⟨(R u94 Z1527 94),Z5482,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R (R Z2592 u98 98) u118 118),(R (R Z6546 u98 98) u110 110),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩⟩,⟨⟨Z188,Z3710,(R Z7353 u98 98),Z188⟩,⟨(R u91 Z964 91),Z5069,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u94 Z1647 94),Z5715,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R (R Z2885 u40 40) u52 52),Z6743,(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩⟩,⟨⟨Z488,Z3862,Z7507,Z488⟩,⟨(R u85 Z1178 85),Z5175,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R Z2112 u97 97) u109 109),Z5969,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u108 Z3094 108),(R Z6882 u118 118),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4784 u8 8),(R (R (R Z7765 u52 52) u98 98) u116 116),(R Z665 u69 69)⟩,⟨Z1331,Z5371,Z1331,Z1331⟩,⟨Z2342,Z6213,Z2342,Z2342⟩,⟨Z3288,(R (R Z7026 u70 70) u110 110),Z3288,Z3288⟩⟩⟩,⟨⟨⟨Z35,Z3550,Z7214,Z35⟩,⟨Z826,Z4927,Z826,Z826⟩,⟨(R u94 Z1543 94),Z5504,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u37 Z2708 37),(R Z6590 u118 118),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z322 u8 8),Z3753,(R (R Z7388 u52 52) u116 116),(R Z322 u8 8)⟩,⟨Z1006,Z5090,Z1006,Z1006⟩,⟨Z1786,Z5751,Z1786,Z1786⟩,⟨(R u121 Z2933 121),(R Z6769 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z515 27),(R Z3979 u8 8),(R (R Z7554 u110 110) u118 118),(R u27 Z515 27)⟩,⟨Z1203,Z5198,Z1203,Z1203⟩,⟨Z2170,(R (R Z6013 u52 52) u116 116),Z2170,Z2170⟩,⟨Z3175,(R Z6917 u70 70),Z3175,Z3175⟩⟩,⟨⟨Z698,(R Z4807 u8 8),(R Z7795 u118 118),Z698⟩,⟨(R u91 Z1378 91),Z5401,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2404,Z6288,Z2404,Z2404⟩,⟨Z3317,(R (R Z7049 u52 52) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3593,(R Z7262 u118 118),(R u1 Z89 1)⟩,⟨Z887,Z4966,Z887,Z887⟩,⟨(R u27 Z1565 27),Z5550,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2779 u38 38),(R (R Z6675 u52 52) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z387,Z3786,(R Z7428 u110 110),Z387⟩,⟨(R Z1040 u116 116),Z5108,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u104 Z1851 104),Z5787,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2949 57),Z6801,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z567,(R Z4745 u8 8),(R Z7654 u110 110),Z567⟩,⟨Z1232,Z5261,Z1232,Z1232⟩,⟨(R u108 Z2258 108),(R (R Z6078 u70 70) u110 110),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3240,(R Z6944 u70 70),Z3240,Z3240⟩⟩,⟨⟨Z749,(R Z4846 u8 8),(R Z7847 u118 118),Z749⟩,⟨(R u27 Z1396 27),Z5425,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2460 u40 40) u44 44),(R (R Z6336 u52 52) u116 116),(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,⟨Z3375,Z7083,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3642,Z7293,Z141⟩,⟨Z922,Z5038,Z922,Z922⟩,⟨Z1606,Z5636,Z1606,Z1606⟩,⟨Z2837,(R Z6706 u118 118),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z434 65),Z3826,Z7460,(R u65 Z434 65)⟩,⟨(R u94 (R u85 Z1123 85) 94),Z5145,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u104 (R u102 Z2049 102) 104),Z5847,(R u104 (R u102 Z2049 102) 104),(R u104 (R u102 Z2049 102) 104)⟩,⟨(R u121 Z2981 121),(R Z6847 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4762 u8 8),(R Z7736 u98 98),(R u108 Z606 108)⟩,⟨Z1251,Z5318,Z1251,Z1251⟩,⟨(R u108 Z2275 108),(R Z6131 u98 98),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3269,(R (R Z6992 u70 70) u98 98),Z3269,Z3269⟩⟩,⟨⟨Z770,(R Z4870 u8 8),Z770,Z770⟩,⟨(R u91 Z1429 91),Z5457,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u57 Z2503 57),(R (R Z6388 u52 52) u116 116),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3437,(R Z7136 u98 98),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3508,(R Z7192 u98 98),(R u1 Z10 1)⟩,⟨Z800,(R Z4900 u8 8),Z800,Z800⟩,⟨(R u94 Z1531 94),Z5488,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R Z2616 u52 52),(R Z6552 u98 98),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z192,Z3719,(R (R Z7359 u98 98) u118 118),Z192⟩,⟨(R u91 Z973 91),Z5076,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1652,Z5724,Z1652,Z1652⟩,⟨(R (R Z2907 u116 116) u118 118),Z6750,(R (R Z2907 u116 116) u118 118),(R (R Z2907 u116 116) u118 118)⟩⟩,⟨⟨Z498,Z3874,(R (R Z7525 u98 98) u110 110),Z498⟩,⟨Z1183,Z5181,Z1183,Z1183⟩,⟨Z2126,Z5984,Z2126,Z2126⟩,⟨(R u57 Z3106 57),(R (R (R Z6897 u52 52) u70 70) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z4792 u8 8),(R Z7782 u110 110),(R (R Z670 u69 69) u109 109)⟩,⟨Z1347,Z5379,Z1347,Z1347⟩,⟨(R Z2351 u38 38),(R Z6221 u118 118),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3297,(R (R (R (R Z7031 u52 52) u70 70) u116 116) u118 118),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,Z7233,(R u1 Z39 1)⟩,⟨Z830,Z4937,Z830,Z830⟩,⟨(R u94 Z1547 94),Z5508,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2755,(R Z6656 u110 110),Z2755,Z2755⟩⟩,⟨⟨Z331,Z3758,(R (R Z7393 u52 52) u116 116),Z331⟩,⟨(R Z1014 u52 52),Z5095,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1791,Z5768,Z1791,Z1791⟩,⟨(R u121 Z2937 121),(R Z6776 u118 118),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4179,(R Z7558 u118 118),(R u27 Z531 27)⟩,⟨Z1210,Z5213,Z1210,Z1210⟩,⟨(R u108 Z2197 108),(R Z6018 u118 118),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R Z3183 u30 30),(R Z6923 u70 70),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z4812 u8 8),(R Z7835 u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u91 Z1382 91),Z5407,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2427,Z6301,Z2427,Z2427⟩,⟨Z3323,Z7056,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,(R (R Z7280 u110 110) u118 118),(R u1 Z99 1)⟩,⟨Z896,Z4976,Z896,Z896⟩,⟨(R u27 Z1572 27),Z5571,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2811,(R (R (R Z6690 u52 52) u116 116) u118 118),Z2811,Z2811⟩⟩,⟨⟨(R u104 Z397 104),Z3792,Z7432,(R u104 Z397 104)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5113,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u37 Z1879 37),Z5799,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2953 57),(R Z6819 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z582,(R Z4750 u8 8),(R (R (R Z7674 u52 52) u110 110) u116 116),Z582⟩,⟨Z1236,Z5276,Z1236,Z1236⟩,⟨(R u108 Z2262 108),(R (R (R Z6088 u52 52) u70 70) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3251,(R Z6950 u70 70),Z3251,Z3251⟩⟩,⟨⟨Z754,(R Z4853 u8 8),Z754,Z754⟩,⟨(R u27 Z1400 27),Z5436,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2468 108),Z6343,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3382,(R Z7092 u118 118),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3653,Z7308,(R Z162 u8 8)⟩,⟨Z929,Z5051,Z929,Z929⟩,⟨(R Z1627 u30 30),Z5668,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R (R Z2853 u103 103) u117 117),(R Z6716 u70 70),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨Z459,Z3832,(R Z7477 u110 110),Z459⟩,⟨Z1154,Z5156,Z1154,Z1154⟩,⟨(R u104 (R u102 Z2053 102) 104),Z5851,(R u104 (R u102 Z2053 102) 104),(R u104 (R u102 Z2053 102) 104)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6853 u118 118),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4766 u8 8),(R Z7740 u98 98),(R u108 Z610 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5324,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2285 37),(R (R Z6155 u52 52) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3273,(R (R (R Z6998 u70 70) u98 98) u118 118),Z3273,Z3273⟩⟩,⟨⟨Z774,(R Z4875 u8 8),Z774,Z774⟩,⟨Z1463,Z5463,Z1463,Z1463⟩,⟨(R (R Z2537 u97 97) u117 117),(R Z6472 u110 110),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3449,(R Z7158 u110 110),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R (R Z7198 u52 52) u116 116),(R u1 Z18 1)⟩,⟨Z805,Z4904,Z805,Z805⟩,⟨(R u94 Z1535 94),Z5493,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2636,(R (R (R Z6556 u52 52) u98 98) u116 116),Z2636,Z2636⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3742,(R Z7367 u118 118),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z982 91),Z5080,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5736,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u57 Z2924 57),(R Z6758 u110 110),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z504,Z3879,(R Z7530 u98 98),Z504⟩,⟨(R u85 Z1188 85),Z5188,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2137,Z5995,Z2137,Z2137⟩,⟨(R u57 Z3118 57),(R Z6905 u70 70),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z675,(R Z4797 u8 8),(R Z7786 u110 110),Z675⟩,⟨Z1357,Z5384,Z1357,Z1357⟩,⟨Z2382,Z6245,Z2382,Z2382⟩,⟨Z3308,(R (R Z7035 u70 70) u118 118),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R Z7248 u98 98),(R u1 Z43 1)⟩,⟨(R u65 Z859 65),Z4941,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1551 94),Z5532,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2764,(R (R (R Z6660 u52 52) u110 110) u116 116),Z2764,Z2764⟩⟩,⟨⟨(R Z347 u69 69),Z3763,Z7397,(R Z347 u69 69)⟩,⟨Z1026,Z5100,Z1026,Z1026⟩,⟨(R (R Z1814 u97 97) u103 103),Z5773,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u121 Z2941 121),Z6784,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4587,(R Z7564 u118 118),(R u91 Z548 91)⟩,⟨Z1219,Z5219,Z1219,Z1219⟩,⟨(R u108 Z2205 108),(R Z6034 u70 70),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R (R Z3205 u110 110) u118 118),(R (R Z6929 u70 70) u118 118),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z729,(R Z4819 u8 8),(R (R (R Z7839 u52 52) u110 110) u116 116),Z729⟩,⟨(R u91 Z1387 91),Z5414,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2433 u103 103),Z6313,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3339,Z7068,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R Z7284 u118 118),(R u65 Z116 65)⟩,⟨Z905,Z5002,Z905,Z905⟩,⟨(R u91 Z1586 91),Z5598,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2819,(R (R Z6694 u52 52) u116 116),Z2819,Z2819⟩⟩,⟨⟨Z406,Z3813,(R (R (R Z7449 u52 52) u98 98) u116 116),Z406⟩,⟨Z1095,Z5129,Z1095,Z1095⟩,⟨(R (R u37 Z1888 37) u38 38),Z5812,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2973 121),(R (R Z6825 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4754 u8 8),(R Z7679 u118 118),(R u108 Z595 108)⟩,⟨Z1243,Z5301,Z1243,Z1243⟩,⟨(R u108 Z2266 108),(R Z6098 u70 70),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3260,(R (R Z6956 u70 70) u118 118),Z3260,Z3260⟩⟩,⟨⟨Z759,(R Z4858 u8 8),Z759,Z759⟩,⟨(R u91 Z1421 91),Z5445,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 (R u104 Z2478 104) 108),Z6365,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,⟨Z3388,Z7113,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3663,Z7319,(R Z167 u8 8)⟩,⟨Z933,Z5056,Z933,Z933⟩,⟨(R u94 Z1635 94),Z5696,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R (R Z2858 u103 103) u117 117),(R (R Z6725 u70 70) u110 110),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨Z475,Z3839,(R (R (R Z7483 u52 52) u116 116) u118 118),Z475⟩,⟨Z1158,Z5161,Z1158,Z1158⟩,⟨(R u104 Z2057 104),Z5871,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6872 u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z621,(R Z4773 u8 8),(R (R Z7757 u98 98) u110 110),Z621⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5333,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2294 37),Z6173,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3277,(R (R (R Z7005 u52 52) u70 70) u116 116),Z3277,Z3277⟩⟩,⟨⟨Z778,(R Z4881 u8 8),Z778,Z778⟩,⟨(R (R Z1472 u21 21) u30 30),Z5472,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2551,(R (R Z6479 u52 52) u116 116),Z2551,Z2551⟩,⟨Z3469,(R (R (R Z7167 u52 52) u116 116) u118 118),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3543,Z7203,(R u65 Z25 65)⟩,⟨Z820,Z4917,Z820,Z820⟩,⟨(R u94 Z1539 94),Z5498,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R Z2644 u116 116),(R Z6567 u98 98),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3747,(R (R (R Z7384 u52 52) u110 110) u116 116),(R Z272 u38 38)⟩,⟨Z995,Z5085,Z995,Z995⟩,⟨(R Z1735 u38 38),Z5747,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2929 57),Z6762,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z509,Z3883,Z7537,Z509⟩,⟨Z1194,Z5192,Z1194,Z1194⟩,⟨(R Z2143 u44 44),Z6009,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R (R Z3155 u109 109) u117 117),(R Z6912 u70 70),(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z682,(R Z4803 u8 8),(R (R (R Z7791 u52 52) u116 116) u118 118),Z682⟩,⟨(R u27 Z1368 27),Z5397,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2392,(R Z6272 u110 110),Z2392,Z2392⟩,⟨Z3313,Z7039,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3578,(R Z7255 u98 98),(R u65 Z64 65)⟩,⟨(R u65 Z872 65),Z4952,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1558 27),Z5546,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2774 u38 38),(R Z6671 u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3776,(R Z7405 u110 110),(R (R Z352 u69 69) u103 103)⟩,⟨Z1036,Z5104,Z1036,Z1036⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z5783,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R u121 Z2945 121),(R Z6790 u118 118),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4736 u8 8),(R Z7647 u98 98),(R u91 Z557 91)⟩,⟨(R Z1226 u8 8),Z5231,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2252 108),(R Z6048 u70 70),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3233,(R (R Z6936 u70 70) u98 98),Z3233,Z3233⟩⟩,⟨⟨Z738,(R Z4839 u8 8),(R (R (R Z7843 u52 52) u116 116) u118 118),Z738⟩,⟨(R u91 Z1391 91),Z5418,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2439,Z6332,Z2439,Z2439⟩,⟨Z3353,(R (R Z7078 u52 52) u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R (R Z7289 u52 52) u116 116),(R u65 Z126 65)⟩,⟨Z910,Z5011,Z910,Z910⟩,⟨(R u91 Z1596 91),Z5616,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2828,(R (R Z6698 u52 52) u116 116),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z417 1),Z3822,(R Z7455 u110 110),(R u1 Z417 1)⟩,⟨Z1114,Z5137,Z1114,Z1114⟩,⟨(R u37 Z1972 37),Z5839,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2977 121),(R Z6843 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z602,(R Z4758 u8 8),(R (R Z7684 u52 52) u116 116),Z602⟩,⟨Z1247,Z5313,Z1247,Z1247⟩,⟨(R u108 Z2270 108),Z6111,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3265,(R (R (R Z6978 u52 52) u70 70) u116 116),Z3265,Z3265⟩⟩,⟨⟨Z764,(R Z4865 u8 8),Z764,Z764⟩,⟨(R u91 Z1425 91),Z5451,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2488,Z6381,Z2488,Z2488⟩,⟨Z3415,(R Z7132 u98 98),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z182,Z3670,Z7338,Z182⟩,⟨(R u27 Z941 27),Z5062,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u94 Z1643 94),Z5711,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2868,(R Z6730 u70 70),Z2868,Z2868⟩⟩,⟨⟨Z482,Z3858,(R Z7487 u118 118),Z482⟩,⟨(R Z1174 u21 21),Z5170,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2086,(R (R Z5938 u52 52) u116 116),Z2086,Z2086⟩,⟨(R Z3074 u52 52),Z6877,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z643,(R Z4780 u8 8),(R Z7761 u98 98),Z643⟩,⟨Z1307,Z5353,Z1307,Z1307⟩,⟨Z2335,(R Z6194 u98 98),Z2335,Z2335⟩,⟨Z3281,(R (R Z7022 u70 70) u110 110),Z3281,Z3281⟩⟩,⟨⟨Z784,(R Z4886 u8 8),Z784,Z784⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5478,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R Z2565 u52 52),(R Z6534 u98 98),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3475,Z7173,Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R (R Z7184 u52 52) u116 116),(R u1 Z6 1)⟩,⟨Z796,(R Z4892 u8 8),Z796,Z796⟩,⟨(R u94 Z1528 94),Z5485,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R Z6547 u98 98) u110 110),(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R (R Z2593 u98 98) u116 116) u118 118)⟩⟩,⟨⟨Z189,Z3713,(R (R Z7356 u98 98) u110 110),Z189⟩,⟨(R u91 Z967 91),Z5071,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u94 Z1648 94),Z5716,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u104 Z2893 104),(R (R Z6744 u52 52) u116 116),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z492,Z3866,(R (R Z7508 u52 52) u116 116),Z492⟩,⟨Z1180,Z5176,Z1180,Z1180⟩,⟨Z2117,Z5971,Z2117,Z2117⟩,⟨(R u108 Z3097 108),Z6883,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z4785 u8 8),(R (R Z7766 u98 98) u118 118),(R (R Z666 u69 69) u109 109)⟩,⟨(R Z1332 u30 30),Z5372,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨Z2345,(R (R Z6217 u52 52) u116 116),Z2345,Z2345⟩,⟨Z3291,(R (R (R Z7027 u52 52) u70 70) u116 116),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3551,(R Z7228 u98 98),(R u1 Z36 1)⟩,⟨Z827,Z4930,Z827,Z827⟩,⟨(R u94 Z1544 94),Z5505,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u37 Z2712 37),(R Z6592 u118 118),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z323 u8 8),Z3754,(R Z7389 u118 118),(R Z323 u8 8)⟩,⟨(R Z1011 u52 52),Z5092,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1787,Z5752,Z1787,Z1787⟩,⟨(R u121 Z2934 121),(R Z6773 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4021 u8 8),(R Z7555 u110 110),(R u27 Z518 27)⟩,⟨Z1205,Z5201,Z1205,Z1205⟩,⟨(R Z2193 u44 44),(R (R Z6014 u52 52) u116 116),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z3180 u30 30),(R Z6918 u70 70),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u94 Z700 94),(R Z4809 u8 8),Z7796,(R u94 Z700 94)⟩,⟨(R u91 Z1379 91),Z5402,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2406,Z6292,Z2406,Z2406⟩,⟨Z3319,(R Z7050 u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3594,Z7263,(R u1 Z90 1)⟩,⟨Z892,Z4969,Z892,Z892⟩,⟨(R u27 Z1566 27),Z5567,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2806,(R (R Z6676 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u104 Z388 104),Z3787,Z7429,(R u104 Z388 104)⟩,⟨(R Z1041 u116 116),Z5110,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u108 Z1853 108),Z5788,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2950 57),(R (R Z6802 u52 52) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z570,(R Z4747 u8 8),(R (R Z7656 u52 52) u116 116),Z570⟩,⟨Z1233,Z5264,Z1233,Z1233⟩,⟨(R u108 Z2259 108),(R (R Z6080 u70 70) u110 110),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3245,(R Z6945 u70 70),Z3245,Z3245⟩⟩,⟨⟨Z750,(R Z4847 u8 8),(R (R (R Z7849 u52 52) u116 116) u118 118),Z750⟩,⟨(R u27 Z1397 27),Z5427,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2461 u40 40) u44 44),(R Z6338 u118 118),(R (R Z2461 u40 40) u44 44),(R (R Z2461 u40 40) u44 44)⟩,⟨Z3376,(R Z7089 u110 110),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z149,Z3644,(R Z7301 u110 110),Z149⟩,⟨Z924,Z5039,Z924,Z924⟩,⟨Z1614,Z5637,Z1614,Z1614⟩,⟨Z2839,Z6712,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z437 65),Z3828,(R Z7474 u110 110),(R u65 Z437 65)⟩,⟨(R u94 (R u85 Z1126 85) 94),Z5147,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u104 (R u102 Z2050 102) 104),Z5848,(R u104 (R u102 Z2050 102) 104),(R u104 (R u102 Z2050 102) 104)⟩,⟨(R u121 Z2982 121),(R Z6850 u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4763 u8 8),(R (R (R Z7737 u52 52) u98 98) u116 116),(R u108 Z607 108)⟩,⟨Z1252,Z5320,Z1252,Z1252⟩,⟨(R u37 Z2278 37),Z6149,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3270,(R (R (R Z6995 u70 70) u98 98) u110 110),Z3270,Z3270⟩⟩,⟨⟨Z771,(R Z4872 u8 8),Z771,Z771⟩,⟨(R u91 Z1430 91),Z5458,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2511,(R Z6392 u118 118),Z2511,Z2511⟩,⟨Z3441,Z7140,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3509,Z7193,(R u1 Z11 1)⟩,⟨(R Z801 u8 8),(R Z4901 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u94 Z1532 94),Z5490,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R Z2618 u52 52),(R (R (R Z6553 u52 52) u98 98) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z193,Z3721,(R Z7360 u98 98),Z193⟩,⟨(R u91 Z977 91),Z5077,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1657,Z5732,Z1657,Z1657⟩,⟨(R u57 Z2915 57),Z6752,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z499,Z3875,(R Z7526 u98 98),Z499⟩,⟨Z1184,Z5185,Z1184,Z1184⟩,⟨Z2134,(R Z5989 u98 98),Z2134,Z2134⟩,⟨(R u57 Z3110 57),(R Z6901 u70 70),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z671,(R Z4793 u8 8),(R (R (R Z7783 u52 52) u110 110) u116 116),Z671⟩,⟨(R u94 Z1350 94),Z5380,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R Z2353 u38 38),Z6226,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3299,(R (R (R Z7032 u52 52) u70 70) u116 116),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3568,(R (R Z7234 u52 52) u116 116),(R u1 Z40 1)⟩,⟨(R u1 Z833 1),Z4938,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u94 Z1548 94),Z5511,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2758,(R (R (R Z6657 u52 52) u110 110) u116 116),Z2758,Z2758⟩⟩,⟨⟨Z332,Z3759,(R (R Z7394 u52 52) u116 116),Z332⟩,⟨Z1016,Z5096,Z1016,Z1016⟩,⟨Z1799,Z5770,Z1799,Z1799⟩,⟨(R u121 Z2938 121),Z6779,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4561,(R (R (R Z7561 u52 52) u116 116) u118 118),(R u91 Z541 91)⟩,⟨Z1212,Z5214,Z1212,Z1212⟩,⟨(R u108 Z2198 108),(R Z6020 u118 118),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R Z3184 u30 30),(R (R Z6926 u70 70) u110 110),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z724,(R Z4815 u8 8),(R Z7836 u110 110),Z724⟩,⟨(R u91 Z1383 91),Z5410,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2429 u103 103) u109 109),(R Z6309 u98 98),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3327,(R Z7058 u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R Z7281 u110 110),(R u1 Z100 1)⟩,⟨Z898,Z4978,Z898,Z898⟩,⟨(R u91 Z1580 91),Z5572,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2813,(R (R (R Z6691 u52 52) u116 116) u118 118),Z2813,Z2813⟩⟩,⟨⟨(R u104 Z398 104),Z3803,(R Z7444 u98 98),(R u104 Z398 104)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5114,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u37 Z1880 37),Z5800,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2954 57),Z6820,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4751 u8 8),(R (R Z7675 u110 110) u118 118),(R Z588 u44 44)⟩,⟨Z1238,Z5292,Z1238,Z1238⟩,⟨(R u108 Z2263 108),(R (R Z6090 u70 70) u118 118),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3257,(R (R Z6953 u70 70) u110 110),Z3257,Z3257⟩⟩,⟨⟨Z755,(R Z4855 u8 8),Z755,Z755⟩,⟨(R u27 Z1401 27),Z5439,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u104 Z2469 104),Z6344,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3384,Z7093,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3654,(R Z7310 u98 98),(R Z163 u8 8)⟩,⟨Z930,Z5052,Z930,Z930⟩,⟨(R Z1628 u30 30),Z5671,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R (R Z2855 u103 103) u117 117),(R Z6717 u70 70),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨Z463,Z3833,(R (R Z7479 u52 52) u116 116),Z463⟩,⟨Z1155,Z5158,Z1155,Z1155⟩,⟨(R u104 Z2054 104),Z5852,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6869 u110 110),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4767 u8 8),(R (R Z7754 u98 98) u110 110),(R u108 Z611 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5325,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2287 37),(R (R Z6156 u52 52) u116 116),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3274,(R (R Z6999 u70 70) u98 98),Z3274,Z3274⟩⟩,⟨⟨Z775,(R Z4876 u8 8),Z775,Z775⟩,⟨(R (R Z1468 u21 21) u30 30),Z5466,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2541,Z6473,Z2541,Z2541⟩,⟨Z3462,(R (R (R Z7159 u52 52) u110 110) u116 116),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R Z7199 u118 118),(R u65 Z19 65)⟩,⟨Z806,Z4905,Z806,Z806⟩,⟨(R u94 Z1536 94),Z5494,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2639,(R (R Z6558 u98 98) u118 118),Z2639,Z2639⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3743,Z7368,(R (R Z269 u8 8) u38 38)⟩,⟨Z985,Z5081,Z985,Z985⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5737,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u57 Z2925 57),Z6759,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z506,Z3880,(R Z7533 u110 110),Z506⟩,⟨(R u85 Z1189 85),Z5189,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2138 u44 44),(R Z6005 u110 110),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z3132 121),(R (R Z6907 u70 70) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z676,(R Z4798 u8 8),(R (R Z7787 u52 52) u116 116),Z676⟩,⟨(R u27 Z1363 27),Z5388,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2388,Z6248,Z2388,Z2388⟩,⟨Z3309,(R Z7036 u70 70),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R (R Z7251 u98 98) u110 110),(R u1 Z44 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4945,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u94 Z1552 94),Z5535,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2766,(R (R Z6664 u110 110) u118 118),Z2766,Z2766⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3764,Z7399,(R (R Z348 u69 69) u103 103)⟩,⟨Z1027,Z5101,Z1027,Z1027⟩,⟨(R (R Z1817 u97 97) u103 103),Z5778,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u121 Z2942 121),(R Z6787 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4729,(R Z7565 u118 118),(R u91 Z550 91)⟩,⟨(R Z1222 u8 8),Z5220,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2214,(R Z6042 u70 70),Z2214,Z2214⟩,⟨Z3211,(R Z6931 u70 70),Z3211,Z3211⟩⟩,⟨⟨Z732,(R Z4821 u8 8),(R (R Z7840 u110 110) u118 118),Z732⟩,⟨(R u91 Z1388 91),Z5415,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2434 u103 103) u109 109),(R Z6326 u110 110),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨Z3341,Z7070,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,Z7285,(R u65 Z117 65)⟩,⟨Z906,Z5005,Z906,Z906⟩,⟨(R u91 Z1590 91),Z5604,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2821,(R (R Z6695 u52 52) u116 116),Z2821,Z2821⟩⟩,⟨⟨(R u1 Z408 1),Z3816,(R (R Z7450 u98 98) u118 118),(R u1 Z408 1)⟩,⟨Z1107,Z5134,Z1107,Z1107⟩,⟨(R u37 Z1969 37),Z5813,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2974 121),(R Z6826 u118 118),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z596,(R Z4755 u8 8),Z7680,Z596⟩,⟨Z1244,Z5305,Z1244,Z1244⟩,⟨(R u108 Z2267 108),(R Z6100 u70 70),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3262,(R (R Z6972 u70 70) u98 98),Z3262,Z3262⟩⟩,⟨⟨Z760,(R Z4861 u8 8),Z760,Z760⟩,⟨(R u91 Z1422 91),Z5446,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 (R u104 Z2479 104) 108),(R Z6377 u110 110),(R u108 (R u104 Z2479 104) 108),(R u108 (R u104 Z2479 104) 108)⟩,⟨Z3390,(R (R Z7114 u52 52) u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z173,Z3665,(R Z7333 u98 98),Z173⟩,⟨Z934,Z5057,Z934,Z934⟩,⟨(R u94 Z1636 94),Z5708,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2859,(R Z6726 u70 70),Z2859,Z2859⟩⟩,⟨⟨Z478,Z3840,(R (R Z7484 u52 52) u116 116),Z478⟩,⟨Z1167,Z5162,Z1167,Z1167⟩,⟨(R u104 (R Z2062 u103 103) 104),Z5872,(R u104 (R Z2062 u103 103) 104),(R u104 (R Z2062 u103 103) 104)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6874 u52 52) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z639,(R Z4776 u8 8),(R (R Z7758 u98 98) u110 110),Z639⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5336,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2296 37),Z6177,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3278,(R (R Z7006 u70 70) u118 118),Z3278,Z3278⟩⟩,⟨⟨Z780,(R Z4882 u8 8),Z780,Z780⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5473,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2558,(R (R Z6480 u52 52) u116 116),Z2558,Z2558⟩,⟨Z3470,(R (R Z7168 u52 52) u116 116),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R Z7205 u98 98),(R u65 Z26 65)⟩,⟨Z822,Z4921,Z822,Z822⟩,⟨(R u94 Z1540 94),Z5500,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R Z2645 u116 116),Z6581,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z300,Z3749,(R (R Z7385 u110 110) u118 118),Z300⟩,⟨Z1000,Z5086,Z1000,Z1000⟩,⟨(R Z1737 u38 38),Z5748,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2930 121),Z6763,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z510,Z3887,Z7538,Z510⟩,⟨Z1199,Z5193,Z1199,Z1199⟩,⟨(R u108 Z2147 108),Z6010,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z3158,(R (R (R Z6913 u52 52) u70 70) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z684,(R Z4804 u8 8),(R (R Z7792 u52 52) u116 116),Z684⟩,⟨(R u27 Z1371 27),Z5398,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2398,Z6273,Z2398,Z2398⟩,⟨Z3314,Z7041,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3579,(R Z7259 u110 110),(R u65 Z69 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4955,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1559 27),Z5547,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2776 u38 38),(R Z6672 u110 110),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z384,Z3780,(R (R Z7407 u52 52) u116 116),Z384⟩,⟨(R Z1037 u116 116),Z5105,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5784,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2946,Z6792,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z558 91),(R Z4738 u8 8),(R (R (R Z7648 u52 52) u98 98) u116 116),(R u91 Z558 91)⟩,⟨(R Z1227 u8 8),Z5233,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2253 108),(R Z6056 u70 70),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3234,(R (R Z6940 u70 70) u110 110),Z3234,Z3234⟩⟩,⟨⟨Z739,(R Z4840 u8 8),(R (R Z7844 u52 52) u116 116),Z739⟩,⟨(R u91 Z1392 91),Z5420,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2445,(R (R Z6333 u52 52) u116 116),Z2445,Z2445⟩,⟨Z3359,(R Z7079 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R Z7290 u118 118),(R u65 Z127 65)⟩,⟨Z918,Z5014,Z918,Z918⟩,⟨(R u91 Z1597 91),Z5632,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2829,(R (R Z6699 u52 52) u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z421 1),Z3823,(R (R Z7457 u52 52) u116 116),(R u1 Z421 1)⟩,⟨(R (R Z1117 u21 21) u30 30),Z5138,(R (R Z1117 u21 21) u30 30),(R (R Z1117 u21 21) u30 30)⟩,⟨(R u37 Z1973 37),Z5841,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2978 121),(R (R (R Z6844 u52 52) u98 98) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z603,(R Z4759 u8 8),(R Z7685 u118 118),Z603⟩,⟨Z1248,Z5315,Z1248,Z1248⟩,⟨(R u108 Z2271 108),Z6113,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3266,(R (R Z6979 u70 70) u118 118),Z3266,Z3266⟩⟩,⟨⟨Z765,(R Z4866 u8 8),Z765,Z765⟩,⟨(R u91 Z1426 91),Z5452,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2490 57),(R (R Z6385 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3417,(R (R (R Z7133 u52 52) u98 98) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z184,Z3706,(R (R Z7339 u52 52) u116 116),Z184⟩,⟨(R u27 Z945 27),Z5064,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u94 Z1644 94),Z5712,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2874,Z6731,Z2874,Z2874⟩⟩,⟨⟨Z484,Z3859,(R Z7502 u98 98),Z484⟩,⟨(R u85 Z1175 85),Z5171,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2093 121),(R Z5956 u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R (R Z6878 u52 52) u116 116) u118 118),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z644,(R Z4781 u8 8),(R Z7762 u98 98),Z644⟩,⟨(R Z1328 u30 30),Z5363,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2336,(R Z6195 u98 98),Z2336,Z2336⟩,⟨Z3282,(R (R (R (R Z7023 u52 52) u70 70) u110 110) u116 116),Z3282,Z3282⟩⟩,⟨⟨Z787,(R Z4887 u8 8),Z787,Z787⟩,⟨(R u94 Z1483 94),Z5479,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R (R (R Z2588 u98 98) u116 116) u118 118),(R Z6535 u98 98),(R (R (R Z2588 u98 98) u116 116) u118 118),(R (R (R Z2588 u98 98) u116 116) u118 118)⟩,⟨Z3479,Z7176,Z3479,Z3479⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,Z7188,(R u1 Z8 1)⟩,⟨(R Z798 u8 8),(R Z4898 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u94 Z1529 94),Z5486,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2594,(R Z6549 u98 98),Z2594,Z2594⟩⟩,⟨⟨Z190,Z3716,(R Z7357 u98 98),Z190⟩,⟨(R u91 Z970 91),Z5073,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1650,Z5721,Z1650,Z1650⟩,⟨(R u104 Z2895 104),(R Z6745 u118 118),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z496,Z3868,(R Z7509 u118 118),Z496⟩,⟨Z1181,Z5177,Z1181,Z1181⟩,⟨Z2122,Z5974,Z2122,Z2122⟩,⟨(R Z3100 u116 116),(R (R Z6891 u70 70) u98 98),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z4788 u8 8),(R (R Z7767 u98 98) u118 118),(R (R Z668 u69 69) u109 109)⟩,⟨(R u94 Z1344 94),Z5375,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2348,(R (R Z6218 u52 52) u116 116),Z2348,Z2348⟩,⟨Z3294,(R (R Z7028 u70 70) u118 118),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3563,Z7229,(R u1 Z37 1)⟩,⟨Z828,Z4933,Z828,Z828⟩,⟨(R u94 Z1545 94),Z5506,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u37 Z2714 37),Z6596,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z324 u8 8),Z3756,Z7391,(R Z324 u8 8)⟩,⟨(R Z1012 u52 52),Z5093,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1788,Z5760,Z1788,Z1788⟩,⟨(R u121 Z2935 121),Z6774,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4023 u8 8),(R Z7556 u110 110),(R u27 Z522 27)⟩,⟨Z1206,Z5204,Z1206,Z1206⟩,⟨(R Z2194 u44 44),(R (R Z6015 u52 52) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z3181 u30 30),(R Z6920 u70 70),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4810 u8 8),(R (R (R Z7833 u52 52) u110 110) u116 116),(R u94 Z703 94)⟩,⟨(R u91 Z1380 91),Z5404,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2415,Z6293,Z2415,Z2415⟩,⟨Z3321,Z7051,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,Z7264,(R u1 Z91 1)⟩,⟨Z894,Z4972,Z894,Z894⟩,⟨(R u27 Z1570 27),Z5568,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2808,Z6682,Z2808,Z2808⟩⟩,⟨⟨(R u104 Z389 104),Z3789,(R (R Z7430 u52 52) u116 116),(R u104 Z389 104)⟩,⟨(R u85 Z1070 85),Z5111,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5796,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u57 Z2951 57),(R Z6803 u118 118),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z576,(R Z4748 u8 8),Z7658,Z576⟩,⟨Z1234,Z5270,Z1234,Z1234⟩,⟨(R u108 Z2260 108),(R Z6082 u70 70),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3246,(R Z6947 u70 70),Z3246,Z3246⟩⟩,⟨⟨Z752,(R Z4849 u8 8),(R (R (R Z7850 u52 52) u116 116) u118 118),Z752⟩,⟨(R u27 Z1398 27),Z5428,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 (R u104 Z2466 104) 108),(R Z6340 u118 118),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3378,Z7090,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z151,Z3645,(R (R Z7303 u52 52) u116 116),Z151⟩,⟨Z925,Z5040,Z925,Z925⟩,⟨Z1623,Z5653,Z1623,Z1623⟩,⟨Z2841,(R Z6714 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z441 65),Z3829,(R (R (R Z7475 u52 52) u110 110) u116 116),(R u65 Z441 65)⟩,⟨(R u94 Z1132 94),Z5150,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u104 (R u102 Z2051 102) 104),Z5849,(R u104 (R u102 Z2051 102) 104),(R u104 (R u102 Z2051 102) 104)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6851,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z608,(R Z4764 u8 8),(R (R Z7738 u98 98) u118 118),Z608⟩,⟨Z1253,Z5321,Z1253,Z1253⟩,⟨(R u37 Z2281 37),Z6151,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3271,(R (R Z6996 u70 70) u98 98),Z3271,Z3271⟩⟩,⟨⟨Z772,(R Z4873 u8 8),Z772,Z772⟩,⟨Z1446,Z5460,Z1446,Z1446⟩,⟨(R u121 Z2516 121),Z6399,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3443,(R (R Z7141 u52 52) u116 116),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3510,(R Z7196 u110 110),(R u1 Z15 1)⟩,⟨(R Z803 u8 8),(R Z4902 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u94 Z1533 94),Z5491,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2619 u52 52),(R (R (R Z6554 u52 52) u98 98) u116 116),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3722,(R Z7361 u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z979 91),Z5078,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5734,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u57 Z2917 57),(R Z6754 u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z501,Z3876,(R (R (R Z7527 u52 52) u98 98) u116 116),Z501⟩,⟨(R u85 Z1186 85),Z5186,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2135,(R Z5990 u98 98),Z2135,Z2135⟩,⟨(R u57 Z3111 57),(R Z6902 u70 70),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z672,(R Z4795 u8 8),(R (R Z7784 u110 110) u118 118),Z672⟩,⟨(R u94 Z1351 94),Z5381,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R Z2354 u38 38),Z6232,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3301,(R (R (R Z7033 u52 52) u70 70) u116 116),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3569,(R Z7235 u118 118),(R u1 Z41 1)⟩,⟨(R u1 Z840 1),Z4939,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u94 Z1549 94),Z5514,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2760,(R (R (R Z6658 u52 52) u110 110) u116 116),Z2760,Z2760⟩⟩,⟨⟨Z334,Z3760,(R Z7395 u118 118),Z334⟩,⟨Z1018,Z5098,Z1018,Z1018⟩,⟨(R (R Z1812 u97 97) u103 103),Z5771,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u121 Z2939 121),Z6781,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4563,(R (R Z7562 u52 52) u116 116),(R u91 Z544 91)⟩,⟨Z1214,Z5215,Z1214,Z1214⟩,⟨(R u108 Z2201 108),Z6022,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u94 Z3188 94),(R Z6927 u70 70),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z726,(R Z4816 u8 8),(R (R (R (R Z7837 u52 52) u110 110) u116 116) u118 118),Z726⟩,⟨(R u91 Z1384 91),Z5412,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2430 u103 103) u109 109),(R Z6310 u98 98),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3333,Z7063,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,(R Z7282 u110 110),(R u1 Z101 1)⟩,⟨Z901,Z4984,Z901,Z901⟩,⟨(R u91 Z1584 91),Z5581,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2815,(R (R (R Z6692 u52 52) u116 116) u118 118),Z2815,Z2815⟩⟩,⟨⟨(R u104 Z399 104),Z3810,(R (R Z7447 u98 98) u110 110),(R u104 Z399 104)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5120,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u37 Z1881 37),Z5803,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2955 57),(R Z6823 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4752 u8 8),(R Z7676 u110 110),(R Z589 u44 44)⟩,⟨Z1240,Z5294,Z1240,Z1240⟩,⟨(R u108 Z2264 108),(R (R Z6092 u70 70) u118 118),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3258,(R Z6954 u70 70),Z3258,Z3258⟩⟩,⟨⟨Z757,(R Z4856 u8 8),Z757,Z757⟩,⟨(R u27 Z1402 27),Z5440,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u104 Z2470 104),Z6348,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3385,(R Z7108 u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3656,(R (R Z7316 u52 52) u116 116),(R Z164 u8 8)⟩,⟨Z931,Z5053,Z931,Z931⟩,⟨(R Z1629 u30 30),Z5687,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2856 u103 103) u117 117),(R Z6719 u70 70),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨Z471,Z3835,(R Z7480 u118 118),Z471⟩,⟨Z1156,Z5159,Z1156,Z1156⟩,⟨(R u104 Z2055 104),Z5869,(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z6870 u52 52) u110 110) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z612,(R Z4768 u8 8),(R (R (R (R Z7755 u52 52) u98 98) u110 110) u116 116),Z612⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5326,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2290 37),(R Z6158 u118 118),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3275,(R (R Z7000 u70 70) u98 98),Z3275,Z3275⟩⟩,⟨⟨Z776,(R Z4877 u8 8),Z776,Z776⟩,⟨(R (R Z1469 u21 21) u30 30),Z5469,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2547,(R (R Z6477 u52 52) u116 116),Z2547,Z2547⟩,⟨Z3463,(R (R Z7163 u52 52) u116 116),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3539,Z7200,(R u65 Z21 65)⟩,⟨Z809,Z4910,Z809,Z809⟩,⟨(R u94 Z1537 94),Z5496,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R Z2641 u116 116),(R (R Z6560 u98 98) u118 118),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3745,Z7369,(R (R Z270 u8 8) u38 38)⟩,⟨Z989,Z5082,Z989,Z989⟩,⟨Z1726,Z5739,Z1726,Z1726⟩,⟨(R u57 Z2926 57),(R (R Z6760 u52 52) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z507,Z3881,(R (R Z7535 u52 52) u116 116),Z507⟩,⟨(R u85 Z1190 85),Z5190,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2140 u44 44),(R Z6007 u110 110),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z3138 121),(R Z6908 u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z678,(R Z4801 u8 8),(R Z7788 u118 118),Z678⟩,⟨(R u27 Z1364 27),Z5389,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2389,(R Z6254 u98 98),Z2389,Z2389⟩,⟨Z3310,Z7037,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R (R (R Z7253 u52 52) u98 98) u116 116),(R u1 Z45 1)⟩,⟨(R u65 Z866 65),Z4946,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1553,Z5544,Z1553,Z1553⟩,⟨Z2768,(R Z6666 u110 110),Z2768,Z2768⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3774,(R Z7401 u98 98),(R (R Z349 u69 69) u103 103)⟩,⟨Z1029,Z5102,Z1029,Z1029⟩,⟨Z1818,Z5779,Z1818,Z1818⟩,⟨(R u121 Z2943 121),Z6788,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4733 u8 8),(R Z7643 u98 98),(R u91 Z554 91)⟩,⟨(R Z1224 u8 8),Z5221,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2222,(R Z6043 u70 70),Z2222,Z2222⟩,⟨Z3219,(R Z6932 u70 70),Z3219,Z3219⟩⟩,⟨⟨Z733,(R Z4822 u8 8),(R (R Z7841 u110 110) u118 118),Z733⟩,⟨(R u91 Z1389 91),Z5416,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2435,(R Z6328 u110 110),Z2435,Z2435⟩,⟨Z3351,(R Z7072 u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R (R (R Z7287 u52 52) u116 116) u118 118),(R u65 Z118 65)⟩,⟨Z908,Z5008,Z908,Z908⟩,⟨(R u91 Z1591 91),Z5610,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2824,(R (R Z6696 u52 52) u116 116),Z2824,Z2824⟩⟩,⟨⟨(R u1 Z411 1),Z3817,(R Z7451 u98 98),(R u1 Z411 1)⟩,⟨Z1108,Z5135,Z1108,Z1108⟩,⟨(R u37 Z1970 37),Z5814,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2975 121),Z6827,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4756 u8 8),(R (R (R Z7682 u52 52) u116 116) u118 118),(R u108 Z598 108)⟩,⟨Z1245,Z5308,Z1245,Z1245⟩,⟨(R u108 Z2268 108),Z6104,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3263,(R (R Z6976 u70 70) u110 110),Z3263,Z3263⟩⟩,⟨⟨Z761,(R Z4862 u8 8),Z761,Z761⟩,⟨(R u91 Z1423 91),Z5448,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2480 108),(R Z6379 u110 110),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3401,(R Z7128 u98 98),Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z178,Z3666,Z7334,Z178⟩,⟨Z935,Z5058,Z935,Z935⟩,⟨Z1641,Z5709,Z1641,Z1641⟩,⟨Z2861,(R (R (R Z6727 u52 52) u70 70) u116 116),Z2861,Z2861⟩⟩,⟨⟨Z480,Z3841,(R (R Z7485 u52 52) u116 116),Z480⟩,⟨(R Z1170 u21 21),Z5163,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u57 Z2067 57),Z5918,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3052,(R Z6875 u118 118),Z3052,Z3052⟩⟩,⟨⟨Z640,(R Z4777 u8 8),(R (R (R Z7759 u52 52) u98 98) u116 116),Z640⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5338,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2330,Z6185,Z2330,Z2330⟩,⟨Z3279,(R Z7007 u70 70),Z3279,Z3279⟩⟩,⟨⟨Z781,(R Z4883 u8 8),Z781,Z781⟩,⟨(R u94 Z1476 94),Z5474,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2560,Z6487,Z2560,Z2560⟩,⟨Z3471,(R (R Z7169 u52 52) u116 116),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3546,(R Z7209 u110 110),(R u65 Z31 65)⟩,⟨Z824,Z4924,Z824,Z824⟩,⟨(R u94 Z1541 94),Z5501,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u37 Z2703 37),(R (R Z6585 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z320,Z3750,(R Z7386 u110 110),Z320⟩,⟨Z1001,Z5087,Z1001,Z1001⟩,⟨Z1765,Z5749,Z1765,Z1765⟩,⟨(R u121 Z2931 121),Z6764,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z511,Z3890,(R Z7552 u110 110),Z511⟩,⟨Z1201,Z5194,Z1201,Z1201⟩,⟨(R u108 Z2159 108),Z6011,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3166,(R (R Z6914 u70 70) u118 118),Z3166,Z3166⟩⟩,⟨⟨Z686,(R Z4805 u8 8),(R (R Z7793 u52 52) u116 116),Z686⟩,⟨(R u27 Z1372 27),Z5399,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2401,(R (R Z6277 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3315,(R Z7043 u98 98),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3589,Z7260,(R (R Z87 u70 70) u98 98)⟩,⟨Z883,Z4956,Z883,Z883⟩,⟨(R u27 Z1560 27),Z5548,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2777 u38 38),(R (R Z6673 u52 52) u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z385,Z3783,Z7410,Z385⟩,⟨(R Z1038 u116 116),Z5106,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z5785,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R u57 Z2947 57),Z6794,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z560,(R Z4740 u8 8),(R (R Z7649 u98 98) u118 118),Z560⟩,⟨Z1228,Z5240,Z1228,Z1228⟩,⟨(R u108 Z2255 108),(R (R Z6062 u70 70) u98 98),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3236,(R (R (R Z6942 u52 52) u70 70) u116 116),Z3236,Z3236⟩⟩,⟨⟨Z742,(R Z4842 u8 8),(R (R Z7845 u52 52) u116 116),Z742⟩,⟨(R u91 Z1393 91),Z5421,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2451,(R (R Z6334 u52 52) u116 116),Z2451,Z2451⟩,⟨Z3372,Z7080,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R Z7291 u118 118),(R u65 Z129 65)⟩,⟨Z920,Z5017,Z920,Z920⟩,⟨(R u91 Z1598 91),Z5633,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2830,(R (R Z6700 u52 52) u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z424 1),Z3824,(R Z7458 u118 118),(R u1 Z424 1)⟩,⟨(R (R Z1119 u21 21) u30 30),Z5141,(R (R Z1119 u21 21) u30 30),(R (R Z1119 u21 21) u30 30)⟩,⟨(R u37 Z1974 37),Z5845,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2979 121),(R (R Z6845 u98 98) u118 118),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4760 u8 8),(R Z7686 u118 118),(R u108 Z604 108)⟩,⟨Z1249,Z5316,Z1249,Z1249⟩,⟨(R u108 Z2272 108),Z6115,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3267,(R Z6980 u70 70),Z3267,Z3267⟩⟩,⟨⟨Z766,(R Z4867 u8 8),Z766,Z766⟩,⟨(R u91 Z1427 91),Z5453,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2493 57),(R (R Z6386 u52 52) u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3432,(R (R Z7134 u98 98) u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z185,Z3707,(R Z7340 u118 118),Z185⟩,⟨(R u27 Z951 27),Z5066,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u94 Z1645 94),Z5713,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2881 u52 52),Z6732,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z485,Z3860,Z7503,Z485⟩,⟨(R u85 Z1176 85),Z5172,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2100 121),Z5961,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z6879 u52 52) u116 116),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z645,(R Z4782 u8 8),(R (R (R (R Z7763 u52 52) u98 98) u116 116) u118 118),Z645⟩,⟨(R Z1329 u30 30),Z5366,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2339,Z6197,Z2339,Z2339⟩,⟨Z3283,(R (R (R Z7024 u70 70) u110 110) u118 118),Z3283,Z3283⟩⟩,⟨⟨Z789,(R Z4888 u8 8),Z789,Z789⟩,⟨(R u85 Z1487 85),Z5480,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2589 u116 116) u118 118),(R Z6536 u98 98),(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩,⟨Z3483,(R Z7178 u98 98),Z3483,Z3483⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35266 ok35266)
