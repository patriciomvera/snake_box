import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s41156 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224719069) (lf 57349) (lf 57349)) (node (lf 1297089473536073752) (lf 1080971123154092056) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 16845889723) (lf 1135012669683630144) (lf 16845889723) (lf 16845889723)) (node (lf 1843297) (lf 1062958373106712588) (lf 1843297) (lf 1843297))) (node (node (lf 147335430619140) (lf 141304358904001) (lf 147335430619140) (lf 147335430619140)) (node (lf 15503581351) (lf 954870336271843392) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268288241712) (lf 8486511182484352008250) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076843046387410583718) (lf 127556637687840) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117110136283269) (lf 3178801) (lf 117110136283269) (lf 117110136283269)) (node (lf 11142328850567662002214) (lf 756691608480841758) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040714383) (lf 108863664848916) (lf 16040714383) (lf 16040714383)) (lf 140203907735787)) (node (node (lf 121506572230805) (lf 3195245) (lf 121506572230805) (lf 121506572230805)) (node (lf 93091568007182266614972436) (lf 7896017195049270280216) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8255135771) (lf 15973376110) (lf 8255135771) (lf 8255135771)) (lf 7852433461))) (node (node (node (lf 1597603) (lf 70927023726655) (lf 1597603) (lf 1597603)) (node (lf 106113677861009) (lf 878300893987373086) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115557187741) (lf 1080987066341130336) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709958095008) (lf 13288718350) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 96217938927759) (lf 9482770504547611443392) (lf 96217938927759) (lf 96217938927759)) (node (lf 128104984289445) (lf 1144030866671910996) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197695649) (lf 9372062987713613070400) (lf 141300197695649) (lf 141300197695649)) (node (lf 1117024664621465768) (lf 122056797306916) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 14429642899) (lf 3359035) (lf 14429642899) (lf 14429642899)) (node (lf 131403384938639) (lf 1080956279210246184) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433429) (lf 12013797408) (lf 7852433429) (lf 7852433429)) (lf 70926084186161)) (node (node (lf 8117414157133615939724) (lf 3252619) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 93696104730989123072213014) (lf 837756402578964510) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1567320846287716436) (lf 9933226004) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 2040055))) (node (node (node (lf 1105927) (lf 9408965512754617893054) (lf 1105927) (lf 1105927)) (node (lf 15235080355) (lf 1116999921246863400) (lf 15235080355) (lf 15235080355)) (node (lf 1564735) (lf 7084333437505344225310) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 96766955749396) (lf 7852630117) (lf 7852630117))) (node (node (lf 97317584773261) (lf 3293455) (lf 97317584773261) (lf 97317584773261)) (node (lf 1532067) (lf 1135032463510175844) (lf 1532067) (lf 1532067)) (node (lf 1035941177349128326) (lf 9372081032898448162936) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056427) (lf 122058407919676) (lf 2056427) (lf 2056427))) (node (node (lf 101715094446217) (lf 3195205) (lf 101715094446217) (lf 101715094446217)) (node (lf 16174686383) (lf 1080969473349779520) (lf 16174686383) (lf 16174686383)) (node (lf 1108007568553951382) (lf 1112519961656279088) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1153054011597586608)) (node (node (lf 88521357615255) (lf 3408255) (lf 88521357615255) (lf 88521357615255)) (node (lf 1515577) (lf 1144006674798854184) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811278492) (lf 14765064284) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8389615723))) (node (node (node (lf 92918464454789) (lf 70926889525313) (lf 92918464454789) (lf 92918464454789)) (node (lf 12148056197) (lf 1008913530995081268) (lf 12148056197) (lf 12148056197)) (node (lf 12819325087) (lf 8855464071760653877294) (lf 12819325087) (lf 12819325087)) (node (lf 1099008067021611172) (lf 127556637638682) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1220629) (lf 3490079) (lf 1220629) (lf 1220629)) (node (lf 11879620749) (lf 1008889889079164952) (lf 11879620749) (lf 11879620749)) (node (lf 1925315) (lf 120955406614579) (lf 1925315) (lf 1925315)) (node (lf 1957999) (lf 122060555403356) (lf 1957999) (lf 1957999))) (node (node (lf 87421711769747) (lf 3244381) (lf 87421711769747) (lf 87421711769747)) (node (lf 8855301943827497287824) (lf 1144050654458658936) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6510256153) (lf 14765416540) (lf 6510256153) (lf 6510256153)) (lf 2056403)) (node (node (lf 7010483411371519295630) (lf 123158389719136) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953526441) (lf 963869286773473332) (lf 12953526441) (lf 12953526441)) (node (lf 123710025162911) (lf 84671790792716) (lf 123710025162911) (lf 123710025162911)) (lf 70926889492541)))) (node (node (node (node (lf 286731) (lf 141304224522429) (lf 286731) (lf 286731)) (node (lf 123705863954589) (lf 107212988186654) (lf 123705863954589) (lf 123705863954589)) (node (lf 1548349) (lf 1080980469271363668) (lf 1548349) (lf 1548349)) (node (lf 8657838175) (lf 15570403340) (lf 8657838175) (lf 8657838175))) (node (node (lf 13758505101) (lf 141304224751809) (lf 13758505101) (lf 13758505101)) (node (lf 26940786663461) (lf 1035935129564659776) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691421857) (lf 9150548936441364922432) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108608659625) (lf 15570567200) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7822230218758660702340) (lf 3375413) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702671) (lf 954849992085504030) (lf 11879702671) (lf 11879702671)) (node (lf 14698586323) (lf 16577101844) (lf 14698586323) (lf 14698586323)) (lf 140203907735727)) (node (node (lf 103914654638229) (lf 3342701) (lf 103914654638229) (lf 103914654638229)) (node (lf 103915996881045) (lf 7822257240352062128152) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832853147) (lf 17181335680) (lf 14832853147) (lf 14832853147)) (lf 16712114357))) (node (node (node (lf 2483134469) (lf 141304358985967) (lf 2483134469) (lf 2483134469)) (node (lf 7084274890716363292816) (lf 1026927928028200990) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 16980091067) (lf 1080989265364385892) (lf 16980091067) (lf 16980091067)) (node (lf 6913040483) (lf 122055320911886) (lf 6913040483) (lf 6913040483))) (node (node (lf 927828394321764486) (lf 3514795) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 101716705222793) (lf 1117010368419266646) (lf 101716705222793) (lf 101716705222793)) (node (lf 9445602264933595545760) (lf 9150593983432754987092) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742819) (lf 140748495257636) (lf 7315742819) (lf 7315742819))) (node (node (lf 7895918115861830975622) (lf 3506491) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416622121) (lf 1080959577745129518) (lf 35737416622121) (lf 35737416622121)) (node (lf 120960574963860) (lf 127554086658080) (lf 120960574963860) (lf 120960574963860)) (lf 132507192107241)) (node (node (lf 18144022454287) (lf 3449251) (lf 18144022454287) (lf 18144022454287)) (node (lf 1515671) (lf 1008893188419354654) (lf 1515671) (lf 1515671)) (node (lf 121510733455517) (lf 792721504474628128) (lf 121510733455517) (lf 121510733455517)) (lf 2039929))) (node (node (node (lf 10134560903) (lf 70927023841377) (lf 10134560903) (lf 10134560903)) (node (lf 10773132748219717271556) (lf 878304193596047406) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8523358271) (lf 8265006123018195828766) (lf 8523358271) (lf 8523358271)) (node (lf 13134604257418382426148) (lf 120956211920916) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 792721505079378060) (lf 3227925) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 128655344124066) (lf 1135033563021803622) (lf 128655344124066) (lf 128655344124066)) (node (lf 876623) (lf 16577790003) (lf 876623) (lf 876623)) (node (lf 68727060930661) (lf 140750105870396) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 828750302635278484) (lf 3342661) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106114751783057) (lf 1080980468466057300) (lf 106114751783057) (lf 106114751783057)) (node (lf 6510272597) (lf 12617441340) (lf 6510272597) (lf 6510272597)) (lf 1007667)) (node (node (lf 88521357582479) (lf 3211649) (lf 88521357582479) (lf 88521357582479)) (node (lf 8120639541) (lf 954858788983832622) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701911) (lf 15973023854) (lf 69825498701911) (lf 69825498701911)) (lf 17114833147))) (node (node (node (lf 684626317392527492) (lf 70926620958785) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8412526037914533249156) (lf 1116999922052169780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 8412580087702768582708) (lf 17114325151) (lf 17114325151)) (node (lf 1612353544697692198) (lf 15570518042) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 10182981059645284720658) (lf 3277089) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 15906250893) (lf 95667981778990) (lf 15906250893) (lf 15906250893)) (node (lf 14832738445) (lf 806225706555179020) (lf 14832738445) (lf 14832738445)) (node (lf 62129856897071) (lf 140752253354076) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 120409073901723) (lf 3162463) (lf 120409073901723) (lf 120409073901723)) (node (lf 417827) (lf 783712107270357016) (lf 417827) (lf 417827)) (node (lf 991329) (lf 14899634270) (lf 991329) (lf 991329)) (lf 1728691)) (node (node (lf 8191210140627843072142) (lf 131954482741360) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16711622825) (lf 1080962877085319220) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612375) (lf 891800696545083404) (lf 140202699612375) (lf 140202699612375)) (lf 114852675792889672658419804)))) (node (node (node (node (lf 1204357) (lf 139104127525053) (lf 1204357) (lf 1204357)) (node (lf 106113677910161) (lf 116561320050772) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723839311925) (lf 1008923974744932438) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321697) (lf 1044957168736649228) (lf 6510321697) (lf 6510321697))) (node (node (lf 25840603750407) (lf 141303956250849) (lf 25840603750407) (lf 25840603750407)) (node (lf 1333096278779019300) (lf 1144021520621748288) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 141300197744801) (lf 9298167925027583557696) (lf 141300197744801) (lf 141300197744801)) (node (lf 136905372803301) (lf 1044957170078826528) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2080579607) (lf 3506485) (lf 2080579607) (lf 2080579607)) (node (lf 105015240155279) (lf 1116979578671136798) (lf 105015240155279) (lf 105015240155279)) (node (lf 1744981) (lf 10335182874) (lf 1744981) (lf 1744981)) (lf 8855513644349823500462)) (node (node (lf 121508719763613) (lf 3309935) (lf 121508719763613) (lf 121508719763613)) (node (lf 9002857885867424759956) (lf 7896161310237346398232) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569883) (lf 666609719791747084) (lf 14698569883) (lf 14698569883)) (lf 16443547861))) (node (node (node (lf 303109) (lf 141304358887615) (lf 303109) (lf 303109)) (node (lf 8265006124671624741008) (lf 1144021518340046878) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953559197) (lf 1135039057962696816) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 140747018862606) (lf 15369789603) (lf 15369789603))) (node (node (lf 79724190736521) (lf 3195149) (lf 79724190736521) (lf 79724190736521)) (node (lf 6789194545579406164104) (lf 1035951072684589152) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630403) (lf 9372026976508780085344) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 122057602613296) (lf 16040960235) (lf 16040960235))) (node (node (lf 2214797333) (lf 3326269) (lf 2214797333) (lf 2214797333)) (node (lf 1369129474381430824) (lf 1035926880006225972) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 134155184283796) (lf 12013830180) (lf 134155184283796) (lf 134155184283796)) (lf 141303419363505)) (node (node (lf 34636831121423) (lf 3219847) (lf 34636831121423) (lf 34636831121423)) (node (lf 1466519) (lf 1134993977985957918) (lf 1466519) (lf 1466519)) (node (lf 123709890928797) (lf 11006967844) (lf 123709890928797) (lf 123709890928797)) (lf 141303956185273))) (node (node (node (lf 11208351879) (lf 70927023808577) (lf 11208351879) (lf 11208351879)) (node (lf 11342749859) (lf 1026927929101942830) (lf 11342749859) (lf 11342749859)) (node (lf 4228243487) (lf 9298167906335885885470) (lf 4228243487) (lf 4228243487)) (node (lf 134706081112293) (lf 130851816718356) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 1812111379) (lf 3375385) (lf 1812111379) (lf 1812111379)) (node (lf 1941681) (lf 1144046259834699888) (lf 1941681) (lf 1941681)) (node (lf 1695949) (lf 87970057445408) (lf 1695949) (lf 1695949)) (node (lf 1639378441600868452) (lf 15839314028) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1269787) (lf 3260747) (lf 1269787) (lf 1269787)) (node (lf 16174686377) (lf 1117015862554853472) (lf 16174686377) (lf 16174686377)) (node (lf 794711) (lf 1622135) (lf 794711) (lf 794711)) (lf 2007267)) (node (node (lf 122608365609119) (lf 107212988088350) (lf 122608365609119) (lf 122608365609119)) (node (lf 3825541145) (lf 1035923582276649006) (lf 3825541145) (lf 3825541145)) (node (lf 69825364418591) (lf 6493893502061884063756) (lf 69825364418591) (lf 69825364418591)) (lf 17114816747))) (node (node (node (lf 756688309946753156) (lf 141304359002361) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 6912598055) (lf 954870335869190202) (lf 6912598055) (lf 6912598055)) (node (lf 70922862583857) (lf 9298113875234985246772) (lf 70922862583857) (lf 70922862583857)) (node (lf 131407277777095) (lf 1044957169676173338) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 117108257235091) (lf 3309861) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906349197) (lf 116558702706772) (lf 15906349197) (lf 15906349197)) (node (lf 7449862223) (lf 9396215820) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 140752387571806) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 981886983818403986) (lf 3514795) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1466531) (lf 954848893110747160) (lf 1466531) (lf 1466531)) (node (lf 12691900407449786155032) (lf 1900723) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 8121131109)) (node (node (lf 53328528793625) (lf 107212853936152) (lf 53328528793625) (lf 53328528793625)) (node (lf 94905178124558541550665754) (lf 1008908581582143546) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699579551) (lf 1044925282898968588) (lf 140202699579551) (lf 140202699579551)) (lf 114852675792886373586534460)))) (node (node (node (node (lf 1335431) (lf 9335178535360133824700) (lf 1335431) (lf 1335431)) (node (lf 123705863938201) (lf 131954482839664) (lf 123705863938201) (lf 123705863938201)) (node (lf 1423205656064114740) (lf 1135024764311535702) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 123710025212065) (lf 87970459942926) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 9961593105863866925062) (lf 9482770506747171700960) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318121824393) (lf 1035944475614822484) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197728433) (lf 9150666030031676768320) (lf 141300197728433) (lf 141300197728433)) (node (lf 1117024664621465828) (lf 13288898596) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10671562903) (lf 3424567) (lf 10671562903) (lf 10671562903)) (node (lf 16040452263) (lf 864783497096069160) (lf 16040452263) (lf 16040452263)) (node (lf 6241820693) (lf 990876586591281178) (lf 6241820693) (lf 6241820693)) (lf 1974385)) (node (node (lf 121508719730829) (lf 3482023) (lf 121508719730829) (lf 121508719730829)) (node (lf 516153) (lf 9150548914451132366872) (lf 516153) (lf 516153)) (node (lf 68725987057749) (lf 127552745177100) (lf 68725987057749) (lf 68725987057749)) (lf 991351))) (node (node (node (lf 10000375941) (lf 9445881521099734106334) (lf 10000375941) (lf 10000375941)) (node (lf 11208532131) (lf 954870334661230632) (lf 11208532131) (lf 11208532131)) (node (lf 16980091061) (lf 1144052854287220860) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 87970862596116) (lf 1876069) (lf 1876069))) (node (node (lf 97316511015049) (lf 3326221) (lf 97316511015049) (lf 97316511015049)) (node (lf 8560118009301034107016) (lf 1144037463741677664) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 178127595274244) (lf 9150666049822886068324) (lf 178127595274244) (lf 178127595274244)) (node (lf 16040943843) (lf 140749300564016) (lf 16040943843) (lf 16040943843))) (node (node (lf 84122774184073) (lf 3440961) (lf 84122774184073) (lf 84122774184073)) (node (lf 1369155863667154984) (lf 1035930178541109306) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 122609976631495) (lf 12013928496) (lf 122609976631495) (lf 122609976631495)) (lf 1153054011731837160)) (node (node (lf 52228882915343) (lf 3441021) (lf 52228882915343) (lf 52228882915343)) (node (lf 1368215) (lf 954855490448949288) (lf 1368215) (lf 1368215)) (node (lf 139103053717661) (lf 12617580604) (lf 139103053717661) (lf 139103053717661)) (lf 1121531563521933496))) (node (node (node (lf 7305658333200028598407) (lf 70926889590897) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12148088997) (lf 1135014320159031342) (lf 12148088997) (lf 12148088997)) (node (lf 12953575599) (lf 8264979110216524578862) (lf 12953575599) (lf 12953575599)) (node (lf 1099008067021611234) (lf 90170288537626) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 14161191059) (lf 3244315) (lf 14161191059) (lf 14161191059)) (node (lf 1548429) (lf 85772108693528) (lf 1548429) (lf 1548429)) (node (lf 1695939) (lf 1114163) (lf 1695939) (lf 1695939)) (node (lf 16980517101) (lf 1062971571138560094) (lf 16980517101) (lf 16980517101))) (node (node (lf 10404368998033136959498) (lf 3277139) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106114751733905) (lf 1117024658647875696) (lf 106114751733905) (lf 106114751733905)) (node (lf 712729) (lf 122059079704670) (lf 712729) (lf 712729)) (lf 2023651)) (node (node (lf 122606218076303) (lf 107214867136570) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953526453) (lf 1144009973333737518) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424395685918) (lf 81373255860236) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 9372081034554964132026))) (node (node (node (lf 1155085) (lf 141304358969585) (lf 1155085) (lf 1155085)) (node (lf 15503532199) (lf 1080971125435793466) (lf 15503532199) (lf 15503532199)) (node (lf 70922862567473) (lf 8412670162993851039802) (lf 70922862567473) (lf 70922862567473)) (node (lf 127008828350631) (lf 8117360113933724549152) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 99516071190661) (lf 3457321) (lf 99516071190661) (lf 99516071190661)) (node (lf 61026184060967) (lf 131951865495664) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040714439) (lf 9529876494) (lf 16040714439) (lf 16040714439)) (node (lf 110620845065368920025317422) (lf 130857722298476) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 103914654638235) (lf 3424615) (lf 103914654638235) (lf 103914654638235)) (node (lf 64324987297813) (lf 1035913686403563544) (lf 64324987297813) (lf 64324987297813)) (node (lf 8255152219) (lf 15839158380) (lf 8255152219) (lf 8255152219)) (lf 8389566549)) (node (node (lf 1297089471455674392) (lf 954870333587488792) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 138001528627387) (lf 1135009371148746810) (lf 138001528627387) (lf 138001528627387)) (node (lf 9371954918371161194654) (lf 103363488743436) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 139105067180253))))) (node (node (node (node (node (lf 155653) (lf 141304224719037) (lf 155653) (lf 155653)) (node (lf 88521357631641) (lf 1116999920173121560) (lf 88521357631641) (lf 88521357631641)) (node (lf 138001528610971) (lf 963886878959517780) (lf 138001528610971) (lf 138001528610971)) (node (lf 6510338141) (lf 1071965572361469964) (lf 6510338141) (lf 6510338141))) (node (node (lf 9731940485) (lf 141304358772929) (lf 9731940485) (lf 9731940485)) (node (lf 15503515783) (lf 963877535526600768) (lf 15503515783) (lf 15503515783)) (node (lf 96718788228421268288241696) (lf 9150593969139103825978) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870067985174806694) (lf 1062958374448889888) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 6641530511650192507012) (lf 3211569) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91277957943850287122137102) (lf 783713206245113886) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978770998018190) (lf 9932529684) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 140203907735783)) (node (node (lf 121506572230797) (lf 3244397) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916265447573) (lf 8264952076524132401176) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967087323) (lf 15972884590) (lf 14967087323) (lf 14967087323)) (lf 16980582645))) (node (node (node (lf 873787397950718084) (lf 115457138711704186634747966) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863905425) (lf 954870333990141982) (lf 123705863905425) (lf 123705863905425)) (node (lf 12685107381) (lf 1117015863360159840) (lf 12685107381) (lf 12685107381)) (node (lf 1153045214564941984) (lf 127556637540366) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 113810124972175) (lf 9482761497348356702400) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716168319113) (lf 1008923977362178134) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197630113) (lf 8265105231896812109908) (lf 141300197630113) (lf 141300197630113)) (node (lf 1117024664621449384) (lf 15570599972) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 10671546503) (lf 3391803) (lf 10671546503) (lf 10671546503)) (node (lf 131404458745999) (lf 864786795630952494) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510330785941) (lf 10738393120) (lf 121510330785941) (lf 121510330785941)) (lf 1657395039200723052)) (node (node (lf 8117414155484147122316) (lf 3375481) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1515699) (lf 864778000343236638) (lf 1515699) (lf 1515699)) (node (lf 1567320846489067604) (lf 108861987029018) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 2089207))) (node (node (node (lf 1543626759) (lf 2105473) (lf 1543626759) (lf 1543626759)) (node (lf 1859747) (lf 1135014319756378152) (lf 1859747) (lf 1859747)) (node (lf 4362592315) (lf 8855220868584682405918) (lf 4362592315) (lf 4362592315)) (node (lf 64328745918501) (lf 103364025614356) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 97317584773257) (lf 3326223) (lf 97317584773257) (lf 97317584773257)) (node (lf 1925307) (lf 1144039662764933220) (lf 1925307) (lf 1925307)) (node (lf 1035945575395639430) (lf 135800423866400) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 15570796604) (lf 1941613) (lf 1941613))) (node (node (lf 101715631349897) (lf 3227973) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751783081) (lf 1116998270368809024) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108003719927611542) (lf 108864268107827) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1007733)) (node (node (lf 88521357615247) (lf 3441023) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362543157) (lf 810743600907714606) (lf 4362543157) (lf 4362543157)) (node (lf 9298154428528259072156) (lf 14899282014) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 8389615707))) (node (node (node (lf 92919001325701) (lf 70926889394241) (lf 92919001325701) (lf 92919001325701)) (node (lf 15369412773) (lf 1026927929504596020) (lf 15369412773) (lf 15369412773)) (node (lf 17114325179) (lf 7822257255745224917044) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 1062958374046236698) (lf 1892455) (lf 1892455))) (node (node (lf 46732801155093) (lf 3178785) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250917) (lf 1116976280136253464) (lf 15906250917) (lf 15906250917)) (node (lf 1925339) (lf 122057804283998) (lf 1925339) (lf 1925339)) (node (lf 69826572574827) (lf 15571058780) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 102815008792731) (lf 3277149) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466419) (lf 1144052853481914492) (lf 1466419) (lf 1466419)) (node (lf 991317) (lf 14764925020) (lf 991317) (lf 991317)) (lf 2056371)) (node (node (lf 8191075032088930599054) (lf 125357412974692) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953526425) (lf 1008905283047260212) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862863) (lf 1044919785340747788) (lf 140202833862863) (lf 140202833862863)) (lf 70926889361469)))) (node (node (node (node (lf 286739) (lf 139104664527069) (lf 286739) (lf 286739)) (node (lf 88521357598865) (lf 107214464581684) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738222026805) (lf 1117009266290393172) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510338081) (lf 129751768203276) (lf 6510338081) (lf 6510338081))) (node (node (lf 13758603405) (lf 141304224686305) (lf 13758603405) (lf 13758603405)) (node (lf 31339370061861) (lf 1080971125838446656) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197744829) (lf 8412724209487914467392) (lf 141300197744829) (lf 141300197744829)) (node (lf 136905372803303) (lf 129753110380576) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7822230220957683957892) (lf 3391797) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040468655) (lf 1008893187614048286) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 720660606197432346) (lf 14698602707) (lf 14698602707)) (lf 140203773452463)) (node (node (lf 121506840682645) (lf 3162479) (lf 121506840682645) (lf 121506840682645)) (node (lf 134702322458773) (lf 7896044216647034552344) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967070931) (lf 17180917879) (lf 14967070931) (lf 14967070931)) (lf 16980549861))) (node (node (node (lf 106501) (lf 141304358985951) (lf 106501) (lf 106501)) (node (lf 8264866511433774596240) (lf 1080971123556745246) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139100906021021) (lf 1117018062383415396) (lf 139100906021021) (lf 139100906021021)) (node (lf 7181475939) (lf 15570419726) (lf 7181475939) (lf 7181475939))) (node (node (lf 927837190414786694) (lf 3547567) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 128105521225897) (lf 1135024766928781398) (lf 128105521225897) (lf 128105521225897)) (node (lf 9445602264933595480224) (lf 9298167936022699835476) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8255283307) (lf 103365904662576) (lf 8255283307) (lf 8255283307))) (node (node (lf 1253401) (lf 3522875) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 837768496401563700) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098999269653364884) (lf 127554087215136) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141303419363565)) (node (node (lf 52229017165851) (lf 3473785) (lf 52229017165851) (lf 52229017165851)) (node (lf 2023609) (lf 1026907586928869406) (lf 2023609) (lf 2023609)) (node (lf 139103053766813) (lf 10738532384) (lf 139103053766813) (lf 139103053766813)) (lf 13872528070710259515448))) (node (node (node (lf 11208302727) (lf 70927023841345) (lf 11208302727) (lf 11208302727)) (node (lf 10773348921001831055364) (lf 878307492130979886) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4228341807) (lf 8855301933377975222302) (lf 4228341807) (lf 4228341807)) (node (lf 130307766132963) (lf 122055723565076) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 792721505079378056) (lf 3277077) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1450149) (lf 1144040762276560998) (lf 1450149) (lf 1450149)) (node (lf 647179) (lf 98415821258766) (lf 647179) (lf 647179)) (node (lf 1639371844329750628) (lf 14765572188) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 828746454143238280) (lf 3162443) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 132504104607919) (lf 1117009265485086804) (lf 132504104607919) (lf 132504104607919)) (node (lf 712789) (lf 16577429564) (lf 712789) (lf 712789)) (lf 111830139851395718072385586)) (node (node (lf 122606352326807) (lf 3309953) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362543145) (lf 963865988238589998) (lf 4362543145) (lf 4362543145)) (node (lf 53332690001951) (lf 17180983424) (lf 53332690001951) (lf 53332690001951)) (lf 16980599019))) (node (node (node (lf 756683911430455428) (lf 70926084087873) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1368103) (lf 1135014320561684532) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 8855301945472603127860) (lf 1581121) (lf 1581121)) (node (lf 1612353545167495206) (lf 129752707727386) (lf 1612353545167495206) (lf 1612353545167495206))) (node (node (lf 10182981059645083369476) (lf 3326241) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12684927117) (lf 98966516662324) (lf 12684927117) (lf 12684927117)) (node (lf 15906480269) (lf 806229005090111500) (lf 15906480269) (lf 15906480269)) (node (lf 69826572574767) (lf 15571075166) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 837756402579759250) (lf 3277151) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 417811) (lf 810733705034629144) (lf 417811) (lf 417811)) (node (lf 794649) (lf 14899142750) (lf 794649) (lf 794649)) (lf 9224480056518695862450)) (node (node (lf 8191210140077751713934) (lf 136352529252472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16711622809) (lf 1116991674104348724) (lf 16711622809) (lf 16711622809)) (node (lf 122610245099679) (lf 87970325725196) (lf 122610245099679) (lf 122610245099679)) (lf 114852675792889672658419772)))) (node (node (node (node (lf 1335429) (lf 9445872513900345131196) (lf 1335429) (lf 1335429)) (node (lf 123705863954577) (lf 117660831678550) (lf 123705863954577) (lf 123705863954577)) (node (lf 1423172670715281460) (lf 1035945572509204566) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 70925010313249) (lf 1062977064804384780) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 43433863667727) (lf 141303956250817) (lf 43433863667727) (lf 43433863667727)) (node (lf 1333096279248805926) (lf 963886881576763476) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 106115557171361) (lf 9371954901322555981888) (lf 106115557171361) (lf 106115557171361)) (node (lf 132506789388457) (lf 1062977066146562080) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5838675991) (lf 3522869) (lf 5838675991) (lf 5838675991)) (node (lf 131404458762415) (lf 1134993977180651550) (lf 131404458762415) (lf 131404458762415)) (node (lf 6241820755) (lf 12013748250) (lf 6241820755) (lf 6241820755)) (lf 9372026984762365821102)) (node (node (lf 103914386137229) (lf 3342703) (lf 103914386137229) (lf 103914386137229)) (node (lf 9002839869819446395028) (lf 8265096191712208519192) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16846119067) (lf 720652915320291340) (lf 16846119067) (lf 16846119067)) (lf 16443547829))) (node (node (node (lf 9463472261) (lf 141304358756543) (lf 9463472261) (lf 9463472261)) (node (lf 8265006124671490523280) (lf 878300894658461736) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 16980123837) (lf 1144046257217454192) (lf 16980123837) (lf 16980123837)) (node (lf 15772475619) (lf 1044957168870866958) (lf 15772475619) (lf 15772475619))) (node (node (lf 88520417992845) (lf 3244301) (lf 88520417992845) (lf 88520417992845)) (node (lf 8560118009301034123428) (lf 1080987068958376032) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1728707) (lf 9298276029010826690656) (lf 1728707) (lf 1728707)) (node (lf 15906726115) (lf 15570698288) (lf 15906726115) (lf 15906726115))) (node (node (lf 3825410069) (lf 3350935) (lf 3825410069) (lf 3825410069)) (node (lf 11216124835161333678120) (lf 1135006071808557108) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1761367) (lf 11006828580) (lf 1761367) (lf 1761367)) (lf 141303419347177)) (node (node (lf 52229017165839) (lf 3375485) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564839) (lf 1144001177240715294) (lf 1564839) (lf 1564839)) (node (lf 139103322218653) (lf 127554355789860) (lf 139103322218653) (lf 139103322218653)) (lf 1153058410315284712))) (node (node (node (lf 13355835527) (lf 70927023743073) (lf 13355835527) (lf 13355835527)) (node (lf 99517145063587) (lf 1035935128356700206) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341871) (lf 9371954882630858309662) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132901) (lf 140747421515796) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1812127763) (lf 3490073) (lf 1812127763) (lf 1812127763)) (node (lf 1548453) (lf 1135043458626453624) (lf 1548453) (lf 1548453)) (node (lf 1679555) (lf 87970058002464) (lf 1679555) (lf 1679555)) (node (lf 16980484331) (lf 15973531758) (lf 16980484331) (lf 16980484331))) (node (node (lf 32437673615379) (lf 3293515) (lf 32437673615379) (lf 32437673615379)) (node (lf 12953460881) (lf 1135030261064368224) (lf 12953460881) (lf 12953460881)) (node (lf 8120967255) (lf 2023622) (lf 8120967255) (lf 8120967255)) (lf 2007251)) (node (node (lf 87421577519247) (lf 107213659177000) (lf 87421577519247) (lf 87421577519247)) (node (lf 8120639529) (lf 1080959578550435886) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424664186958) (lf 891790800940285964) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 17114816731))) (node (node (node (lf 106507) (lf 141304359002353) (lf 106507) (lf 106507)) (node (lf 11342766243) (lf 963877535123947578) (lf 11342766243) (lf 11342766243)) (node (lf 35738222010417) (lf 9298185932829023305780) (lf 35738222010417) (lf 35738222010417)) (node (lf 131407277777063) (lf 891802896910549024) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 117108525670547) (lf 3326245) (lf 117108525670547) (lf 117108525670547)) (node (lf 1062952877964951692) (lf 117658214334550) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 6375989263) (lf 16577036300) (lf 6375989263) (lf 6375989263)) (node (lf 69826438094895) (lf 15839592556) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 981886983952621714) (lf 3539301) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1466515) (lf 963856092365504536) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 1900663) (lf 1794139) (lf 1794139)) (lf 8121131093)) (node (node (lf 53330676293663) (lf 878300893584719896) (lf 53330676293663) (lf 53330676293663)) (node (lf 11585104751532957909018) (lf 1035930179346415674) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699514015) (lf 96766418878476) (lf 140202699514015) (lf 140202699514015)) (lf 141304224768237)))) (node (node (node (node (lf 1597575) (lf 9445872510601273245884) (lf 1597575) (lf 1597575)) (node (lf 106113677893777) (lf 136352529350776) (lf 106113677893777) (lf 106113677893777)) (node (lf 1423205656265465908) (lf 1144031963566293078) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 141302345490593) (lf 90169483231246) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 9961593105864873598986) (lf 9482770506747171700928) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 128104984289447) (lf 1080980471888609364) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197728417) (lf 9298239982621621616704) (lf 141300197728417) (lf 141300197728417)) (node (lf 9150666052579048063144) (lf 999907979934023716) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10268893319) (lf 3473719) (lf 10268893319) (lf 10268893319)) (node (lf 12819226767) (lf 954855489643642920) (lf 12819226767) (lf 12819226767)) (node (lf 958549) (lf 127553684004890) (lf 958549) (lf 958549)) (lf 70926084202605)) (node (node (lf 6936696433977169445004) (lf 3391859) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 417831) (lf 9150593950447406153752) (lf 417831) (lf 417831)) (node (lf 12839492374438441861204) (lf 1071933686255829004) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1040503))) (node (node (node (lf 11074117765) (lf 9445881521099734106302) (lf 11074117765) (lf 11074117765)) (node (lf 1351843) (lf 1008913530189774888) (lf 1351843) (lf 1351843)) (node (lf 139100905971869) (lf 6420223629252828135454) (lf 139100905971869) (lf 139100905971869)) (node (lf 7315693667) (lf 8117288049742616723476) (lf 7315693667) (lf 7315693667))) (node (node (lf 97317584773263) (lf 3162383) (lf 97317584773263) (lf 97317584773263)) (node (lf 1433763) (lf 1035953271707844708) (lf 1433763) (lf 1433763)) (node (lf 127008023044231) (lf 9298276037806919712880) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846282987) (lf 8781641067768174051376) (lf 16846282987) (lf 16846282987))) (node (node (lf 88520954929289) (lf 3522881) (lf 88520954929289) (lf 88520954929289)) (node (lf 11879702697) (lf 1135009370343440442) (lf 11879702697) (lf 11879702697)) (node (lf 118211661586583) (lf 11812134960) (lf 118211661586583) (lf 118211661586583)) (lf 1085498367919587504)) (node (node (lf 52228882882575) (lf 3539325) (lf 52228882882575) (lf 52228882882575)) (node (lf 2023591) (lf 1008898685977493544) (lf 2023591) (lf 2023591)) (node (lf 9298167940976811344076) (lf 1622152) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 1153058410315186360))) (node (node (node (lf 84122371432583) (lf 70926889590881) (lf 84122371432583) (lf 84122371432583)) (node (lf 11342749829) (lf 878304193998700596) (lf 11342749829) (lf 11342749829)) (node (lf 12953575583) (lf 8412553062806469427246) (lf 12953575583) (lf 12953575583)) (node (lf 1062977070778040484) (lf 96767358402586) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 10403111059) (lf 3277083) (lf 10403111059) (lf 10403111059)) (node (lf 1941693) (lf 711652313672171544) (lf 1941693) (lf 1941693)) (node (lf 1794255) (lf 1466504) (lf 1794255) (lf 1794255)) (node (lf 16175177933) (lf 129757942956140) (lf 16175177933) (lf 16175177933))) (node (node (lf 10404369013426501148682) (lf 3227993) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 132504104607913) (lf 1135039057157390448) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120885273) (lf 15570878515) (lf 8120885273) (lf 8120885273)) (lf 2023635)) (node (node (lf 122608365592731) (lf 107215269789760) (lf 122608365592731) (lf 122608365592731)) (node (lf 12416622761) (lf 837768497206870068) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862875) (lf 8117234002149041668108) (lf 140202833862875) (lf 140202833862875)) (lf 2072701))) (node (node (node (lf 147335430619140) (lf 141304358969569) (lf 147335430619140) (lf 147335430619140)) (node (lf 11745419427) (lf 1116999922454822970) (lf 11745419427) (lf 11745419427)) (node (lf 70922862567457) (lf 8486457139288823463994) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407143297191) (lf 1044931881311010848) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 117108257235077) (lf 3522857) (lf 117108257235077) (lf 117108257235077)) (node (lf 34637904994319) (lf 136349912006776) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893165199) (lf 12013649934) (lf 13893165199) (lf 13893165199)) (node (lf 110621361578709332567638062) (lf 140753327095916) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 121506840682651) (lf 3457383) (lf 121506840682651) (lf 121506840682651)) (node (lf 93089501971846011145191444) (lf 1080949682677350424) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6241869851) (lf 15838666860) (lf 6241869851) (lf 6241869851)) (lf 8389566517)) (node (node (lf 10625756967207516225560) (lf 963877532842246168) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12685107355) (lf 954868684588482624) (lf 12685107355) (lf 12685107355)) (node (lf 9371954918371161129118) (lf 1044938477038698508) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 139105067180221))))) (node (node (node (node (node (lf 155655) (lf 141304224653533) (lf 155655) (lf 155655)) (node (lf 88521357631633) (lf 1135014318682636312) (lf 88521357631633) (lf 88521357631633)) (node (lf 16845856923) (lf 1008922875233304660) (lf 16845856923) (lf 16845856923)) (node (lf 70925010329693) (lf 120955675049996) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 10537279629) (lf 141304224751857) (lf 10537279629) (lf 10537279629)) (node (lf 8486285992611741450374) (lf 1008913531800387648) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228421268288176160) (lf 9298113881832055013440) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 132506789404901) (lf 120957017227296) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7822122132367603810436) (lf 3309873) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 810734804009386014) (lf 11879702695) (lf 11879702695)) (node (lf 12470404365078758055954) (lf 12013699092) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 132507192058031)) (node (node (lf 121508719730843) (lf 3260781) (lf 121508719730843) (lf 121508719730843)) (node (lf 101716973625493) (lf 8412526029114077249560) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853203) (lf 16577839214) (lf 14832853203) (lf 14832853203)) (lf 16712114405))) (node (node (node (lf 1089541) (lf 115457138711704186634616894) (lf 1089541) (lf 1089541)) (node (lf 123708011454617) (lf 963877533244899358) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100906021045) (lf 1135030261869674592) (lf 139100906021045) (lf 139100906021045)) (node (lf 140752589668512) (lf 1062958373240930318) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 113811198713999) (lf 3162371) (lf 113811198713999) (lf 113811198713999)) (node (lf 128105521160357) (lf 1026938375871692886) (lf 128105521160357) (lf 128105521160357)) (node (lf 7121298999747529801888) (lf 9150548947436481200212) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1925227) (lf 129753378816036) (lf 1925227) (lf 1925227))) (node (node (lf 14429708439) (lf 3440955) (lf 14429708439) (lf 14429708439)) (node (lf 8781505959783715618958) (lf 954858788178526254) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134705007206549) (lf 16577200160) (lf 134705007206549) (lf 134705007206549)) (lf 13577380161132323242032)) (node (node (lf 8117414157133615890572) (lf 3408249) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564857) (lf 954849992890810398) (lf 1564857) (lf 1564857)) (node (lf 123709890978005) (lf 10335879194) (lf 123709890978005) (lf 123709890978005)) (lf 2023655))) (node (node (node (lf 2617368583) (lf 70927023841401) (lf 2617368583) (lf 2617368583)) (node (lf 1351717) (lf 1144021519011135528) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 7822257243650597011486) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 13288767508) (lf 7315693605) (lf 7315693605))) (node (node (lf 6493974569610265067656) (lf 3178773) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12550791331) (lf 1080990367493259366) (lf 12550791331) (lf 12550791331)) (node (lf 8486466157489704943750) (lf 2023475) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930667) (lf 129754989428796) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 6789122479188201341064) (lf 3260741) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97318524493969) (lf 1135012668878323776) (lf 97318524493969) (lf 97318524493969)) (node (lf 1108007568553853078) (lf 12616958003) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 958515)) (node (node (lf 105014166282395) (lf 3473791) (lf 105014166282395) (lf 105014166282395)) (node (lf 3825639465) (lf 837765198671986734) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976408625308) (lf 1900680) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 8389615675))) (node (node (node (lf 92919001391241) (lf 70926621089889) (lf 92919001391241) (lf 92919001391241)) (node (lf 15369281669) (lf 1035935128759353396) (lf 15369281669) (lf 15369281669)) (node (lf 12819226783) (lf 8264979113515059462196) (lf 12819226783) (lf 12819226783)) (node (lf 1612353545167495266) (lf 120956614574106) (lf 1612353545167495266) (lf 1612353545167495266))) (node (node (lf 10182836929063844724740) (lf 3211553) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12685025421) (lf 86871888756766) (lf 12685025421) (lf 12685025421)) (node (lf 1053962173398220994) (lf 15570370611) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 62129856929839) (lf 129757136912476) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 120407194837147) (lf 3293533) (lf 120407194837147) (lf 120407194837147)) (node (lf 434227) (lf 711654513232298008) (lf 434227) (lf 434227)) (node (lf 696345) (lf 16577691740) (lf 696345) (lf 696345)) (lf 1859795)) (node (node (lf 8191210140627843104918) (lf 126456924602470) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711688377) (lf 1026919681556774964) (lf 16711688377) (lf 16711688377)) (node (lf 123710025097375) (lf 8707556834106585333772) (lf 123710025097375) (lf 123710025097375)) (lf 68727329366109)))) (node (node (node (node (lf 9518673074317735018500) (lf 139104664527037) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 106113677910169) (lf 107214867234874) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311931) (lf 1135023664799907924) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329633) (lf 130851279847436) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 918820095555379332) (lf 141304224686273) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 10920724719606218145828) (lf 1116999922857476160) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115691323553) (lf 8855446067257749012544) (lf 106115691323553) (lf 106115691323553)) (node (lf 132506789404841) (lf 130852622024736) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7822230220957885309060) (lf 3424565) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 97318524477583) (lf 1026907586123563038) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 738675004706947098) (lf 14430134419) (lf 14430134419)) (lf 9372026984762366017742)) (node (node (lf 103914654638221) (lf 3211631) (lf 103914654638221) (lf 103914654638221)) (node (lf 6936804533563976614036) (lf 8264979098121896673304) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16846151899) (lf 17181892736) (lf 16846151899) (lf 16846151899)) (lf 16980549845))) (node (node (node (lf 2483200005) (lf 141304358985919) (lf 2483200005) (lf 2483200005)) (node (lf 8265006124671624773784) (lf 1116999920575774750) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953559221) (lf 1117019161895043174) (lf 12953559221) (lf 12953559221)) (node (lf 7181492323) (lf 129751902421006) (lf 7181492323) (lf 7181492323))) (node (node (lf 927837191354318991) (lf 3383707) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 128104984289417) (lf 1144031966183538774) (lf 128104984289417) (lf 128104984289417)) (node (lf 9445602264933327044768) (lf 9150593984532266614870) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449960547) (lf 13288996912) (lf 7449960547) (lf 7449960547))) (node (node (lf 18143619768341) (lf 3277117) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446959) (lf 864790094165835828) (lf 62126769446959) (lf 62126769446959)) (node (lf 134154714497172) (lf 792723697793630244) (lf 134154714497172) (lf 134154714497172)) (lf 141303419363561)) (node (node (lf 18144022421519) (lf 3539321) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564851) (lf 1080950782457413662) (lf 1564851) (lf 1564851)) (node (lf 123709890928845) (lf 1062937482117349408) (lf 123709890928845) (lf 123709890928845)) (lf 141303956283625))) (node (node (node (lf 13355786375) (lf 70927023808625) (lf 13355786375) (lf 13355786375)) (node (lf 10773348927598900822020) (lf 954870335063883822) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228341791) (lf 8855446048566051340318) (lf 4228341791) (lf 4228341791)) (node (lf 128108474425509) (lf 15570468884) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 792721505079361672) (lf 3293461) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1548465) (lf 1117024662070427760) (lf 1548465) (lf 1548465)) (node (lf 876635) (lf 98416223911956) (lf 876635) (lf 876635)) (node (lf 1639378441600868458) (lf 14899789918) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 828750302635278472) (lf 3195211) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953460905) (lf 1135023663994601556) (lf 12953460905) (lf 12953460905)) (node (lf 8120885333) (lf 1622067) (lf 8120885333) (lf 8120885333)) (lf 2023669)) (node (node (lf 105014166282383) (lf 107212585435160) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362543129) (lf 1008901984512376878) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701855) (lf 1062970467466182748) (lf 69825498701855) (lf 69825498701855)) (lf 16980599003))) (node (node (node (lf 756688309476966532) (lf 116061638510497148122693696) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3154452519) (lf 1144021519816441908) (lf 3154452519) (lf 3154452519)) (node (lf 35738356260913) (lf 9371810779537410097204) (lf 35738356260913) (lf 35738356260913)) (node (lf 131407277777123) (lf 130852219371546) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10182981059645284720644) (lf 3359011) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 15906349221) (lf 102265051545658) (lf 15906349221) (lf 15906349221)) (node (lf 129757137707148) (lf 9395658764) (lf 129757137707148) (lf 129757137707148)) (node (lf 61030076833839) (lf 129757271130206) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 981871590655615122) (lf 3318163) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1482931) (lf 837755302798901272) (lf 1482931) (lf 1482931)) (node (lf 8120967193) (lf 16577708126) (lf 8120967193) (lf 8120967193)) (lf 2007157)) (node (node (lf 1318945) (lf 138551552508028) (lf 1318945) (lf 1318945)) (node (lf 1531963) (lf 1144013271868620852) (lf 1531963) (lf 1531963)) (node (lf 140202699612319) (lf 8707583855704349605900) (lf 140202699612319) (lf 140202699612319)) (lf 114852675792889672658288700)))) (node (node (node (node (lf 1597573) (lf 9445872513900345000124) (lf 1597573) (lf 1597573)) (node (lf 88521223381137) (lf 123158389817440) (lf 88521223381137) (lf 88521223381137)) (node (lf 11658900736126696767540) (lf 1080981568782991446) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 8657838113) (lf 81373390077966) (lf 8657838113) (lf 8657838113))) (node (node (lf 9961448981879698046982) (lf 141303956119745) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 92919941079177) (lf 1008922877850550356) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197728441) (lf 8855464081656258527296) (lf 141300197728441) (lf 141300197728441)) (node (lf 136904835899561) (lf 96768029491236) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5838725143) (lf 3359031) (lf 5838725143) (lf 5838725143)) (node (lf 131403519221903) (lf 1144001176435408926) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933397) (lf 10335739930) (lf 5704933397) (lf 5704933397)) (lf 9372026984762097385646)) (node (node (lf 121506572181645) (lf 3441009) (lf 121506572181645) (lf 121506572181645)) (node (lf 9002857884217955877012) (lf 9150539907251877609496) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810525) (lf 108861047504908) (lf 1810525) (lf 1810525)) (lf 16443416757))) (node (node (node (lf 10000343173) (lf 140204578824415) (lf 10000343173) (lf 10000343173)) (node (lf 2617548835) (lf 878304193193394216) (lf 2617548835) (lf 2617548835)) (node (lf 139101174472861) (lf 1135043456009207928) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504007331) (lf 84672327663636) (lf 15504007331) (lf 15504007331))) (node (node (lf 97316511015053) (lf 3260685) (lf 97316511015053) (lf 97316511015053)) (node (lf 8560081976655523119240) (lf 1117015865977405536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1859779) (lf 9372063005305799114848) (lf 1859779) (lf 1859779)) (node (lf 16846266603) (lf 129754184122416) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330428900450345598996) (lf 3375425) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1369155862660497448) (lf 864793392700719162) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 6376054867) (lf 16577232932) (lf 6376054867) (lf 6376054867)) (lf 132507057856689)) (node (node (lf 52228882915351) (lf 3391869) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564823) (lf 783718704608559144) (lf 1564823) (lf 1564823)) (node (lf 139103053717709) (lf 11812274224) (lf 139103053717709) (lf 139103053717709)) (lf 9445854497302812360888))) (node (node (node (lf 13355901063) (lf 70927023743041) (lf 13355901063) (lf 13355901063)) (node (lf 12148056227) (lf 1080971124630487086) (lf 12148056227) (lf 12148056227)) (node (lf 8523341855) (lf 8855464062964560855070) (lf 8523341855) (lf 8523341855)) (node (lf 134705812644005) (lf 8707854076080038838292) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10134659219) (lf 3162395) (lf 10134659219) (lf 10134659219)) (node (lf 1351821) (lf 1144050657881211000) (lf 1351821) (lf 1351821)) (node (lf 1794253) (lf 135802303610940) (lf 1794253) (lf 1794253)) (node (lf 139104396091621) (lf 17181491328) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 50031738740763) (lf 3342667) (lf 50031738740763) (lf 50031738740763)) (node (lf 16174817457) (lf 1144037460319125600) (lf 16174817457) (lf 16174817457)) (node (lf 6510272537) (lf 120959567364147) (lf 6510272537) (lf 6510272537)) (lf 2007219)) (node (node (lf 122606218076311) (lf 107214061830190) (lf 122606218076311) (lf 122606218076311)) (node (lf 8120639513) (lf 1116988375569465390) (lf 8120639513) (lf 8120639513)) (node (lf 105784551419033653416149022) (lf 78074720927756) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 17114816699))) (node (node (node (lf 122891) (lf 141304359002337) (lf 122891) (lf 122891)) (node (lf 11745435815) (lf 1008913531397734458) (lf 11745435815) (lf 11745435815)) (node (lf 35738222010401) (lf 9372026952319524274228) (lf 35738222010401) (lf 35738222010401)) (node (lf 128108608413863) (lf 90170691190816) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 99516339658901) (lf 3375401) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 123155772473440) (lf 1433647) (lf 1433647)) (node (lf 7449731087) (lf 999897532962947084) (lf 7449731087) (lf 7449731087)) (node (lf 110621361578709332567834702) (lf 15973810286) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 88521223397525) (lf 3359079) (lf 88521223397525) (lf 88521223397525)) (node (lf 1482805) (lf 1008892088639291416) (lf 1482805) (lf 1482805)) (node (lf 6376104027) (lf 2023656) (lf 6376104027) (lf 6376104027)) (lf 8121131061)) (node (node (lf 53330676293657) (lf 878304192119652376) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819341499) (lf 1080966175620202554) (lf 12819341499) (lf 12819341499)) (node (lf 9371954918371161194702) (lf 8191147079233580695564) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224768221)))) (node (node (node (node (lf 1335443) (lf 2089087) (lf 1335443) (lf 1335443)) (node (lf 123705863938193) (lf 138551552606332) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557187765) (lf 1026943870812586080) (lf 106115557187765) (lf 106115557187765)) (node (lf 141302345474209) (lf 96766553096206) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 81605370723245044522893318) (lf 9482770506747171569856) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 128104447402121) (lf 1117009268907638868) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115288670369) (lf 9372026958916594040896) (lf 106115288670369) (lf 106115288670369)) (node (lf 1080992019110461608) (lf 1071965573972082724) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 14429659287) (lf 3522871) (lf 14429659287) (lf 14429659287)) (node (lf 16040583343) (lf 1008898685172187176) (lf 16040583343) (lf 16040583343)) (node (lf 696341) (lf 846775146974248992) (lf 696341) (lf 696341)) (lf 62129856946225)) (node (node (lf 8117288054694580748428) (lf 3424627) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516135) (lf 783713207050420254) (lf 516135) (lf 516135)) (node (lf 1567305453124927572) (lf 9530572814) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 974951))) (node (node (node (lf 11074183301) (lf 9445881521099733975230) (lf 11074183301) (lf 11074183301)) (node (lf 15235063971) (lf 1026927928699289640) (lf 15235063971) (lf 15235063971)) (node (lf 16980091037) (lf 7084306415907579953182) (lf 16980091037) (lf 16980091037)) (node (lf 59930162520101) (lf 1044923084412551188) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 88520417976457) (lf 3211535) (lf 88520417976457) (lf 88520417976457)) (node (lf 1532079) (lf 1080989267981631588) (lf 1532079) (lf 1532079)) (node (lf 1035945575865442498) (lf 9372063014101892137072) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1958123) (lf 13289095228) (lf 1958123) (lf 1958123))) (node (node (lf 88520954912905) (lf 3547567) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953460911) (lf 954868683783176256) (lf 12953460911) (lf 12953460911)) (node (lf 122609976533143) (lf 16577331248) (lf 122609976533143) (lf 122609976533143)) (lf 1153054011731837104)) (node (node (lf 86441664369572614550798358) (lf 3359103) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2023575) (lf 1080956280015552552) (lf 2023575) (lf 2023575)) (node (lf 8265136760400524181660) (lf 120959567724636) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 2056315))) (node (node (node (lf 92918464454791) (lf 70926889590849) (lf 92918464454791) (lf 92918464454791)) (node (lf 15369314469) (lf 878307492533633076) (lf 15369314469) (lf 15369314469)) (node (lf 17114341567) (lf 9150422825756193669166) (lf 17114341567) (lf 17114341567)) (node (lf 1099005867797004452) (lf 103364428267546) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 14161240211) (lf 3326235) (lf 14161240211) (lf 14161240211)) (node (lf 1941645) (lf 864774701003046936) (lf 1941645) (lf 1941645)) (node (lf 1925327) (lf 1114231) (lf 1925327) (lf 1925327)) (node (lf 16980484325) (lf 130857454583918) (lf 16980484325) (lf 16980484325))) (node (node (lf 10404369013426299748362) (lf 3178845) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 132503030800529) (lf 1144046256412147824) (lf 132503030800529) (lf 132503030800529)) (node (lf 794709) (lf 16577790150) (lf 794709) (lf 794709)) (lf 2023603)) (node (node (lf 122606218043535) (lf 116561319952468) (lf 122606218043535) (lf 122606218043535)) (node (lf 12416622745) (lf 864790094971142196) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195679) (lf 1044916486805815308) (lf 123710025195679) (lf 123710025195679)) (lf 68727732019293))) (node (node (node (lf 147335430619140) (lf 141304358969537) (lf 147335430619140) (lf 147335430619140)) (node (lf 15503515811) (lf 1135014320964337722) (lf 15503515811) (lf 15503515811)) (node (lf 70922862469153) (lf 8265105217603160948794) (lf 70922862469153) (lf 70922862469153)) (node (lf 9076870068535266394310) (lf 103364830920736) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 117110136316053) (lf 3359023) (lf 117110136316053) (lf 117110136316053)) (node (lf 61027123601455) (lf 138548935262332) (lf 61027123601455) (lf 61027123601455)) (node (lf 16040845519) (lf 9530433550) (lf 16040845519) (lf 16040845519)) (node (lf 110621361578709332299202606) (lf 140753461313646) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 86322065875085) (lf 3539303) (lf 86322065875085) (lf 86322065875085)) (node (lf 93091568025198314593337380) (lf 1116978479696379928) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8255168603) (lf 16577822828) (lf 8255168603) (lf 8255168603)) (lf 7852564565)) (node (node (lf 1297089473536073758) (lf 1008913529116033048) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 138001394393243) (lf 1008911880117026880) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918370892693662) (lf 13288701964) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 139105067049149))))) (node (node (node (node (node (lf 286727) (lf 141304224653501) (lf 286727) (lf 286727)) (node (lf 106113677910173) (lf 1144021517937393688) (lf 106113677910173) (lf 106113677910173)) (node (lf 9224227824150620029082) (lf 1026937273742819412) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690051105) (lf 122055186694156) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 112710479126669) (lf 141304224751841) (lf 112710479126669) (lf 112710479126669)) (node (lf 1384489) (lf 1026927930309902400) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268019740704) (lf 8265105220901695832128) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136904835916005) (lf 122056528871456) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7822230220957885309074) (lf 3326257) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819243183) (lf 864777999537930270) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 9933086740) (lf 14430150867) (lf 14430150867)) (lf 140203907735759)) (node (node (lf 88521223348365) (lf 3309933) (lf 88521223348365) (lf 88521223348365)) (node (lf 134702591025317) (lf 9150395792063801491480) (lf 134702591025317) (lf 134702591025317)) (node (lf 16846135515) (lf 17180917811) (lf 16846135515) (lf 16846135515)) (lf 16712114389))) (node (node (node (lf 1409392645) (lf 115457138711701987074490430) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454609) (lf 1008913529518686238) (lf 123708011454609) (lf 123708011454609)) (node (lf 12685107357) (lf 1144037461124431968) (lf 12685107357) (lf 12685107357)) (node (lf 140752589652128) (lf 120955809267726) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 783713206245908614) (lf 3227907) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 128104447385737) (lf 1080981571400237142) (lf 128104447385737) (lf 128104447385737)) (node (lf 9445602264933595545776) (lf 8855446078252865290324) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449976939) (lf 130852890460196) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429642887) (lf 3473723) (lf 14429642887) (lf 14429642887)) (node (lf 1450033) (lf 1008901983707070510) (lf 1450033) (lf 1450033)) (node (lf 134155184283858) (lf 990879885126164512) (lf 134155184283858) (lf 134155184283858)) (lf 1657395039200722992)) (node (node (lf 1302559) (lf 3424633) (lf 1302559) (lf 1302559)) (node (lf 1515687) (lf 963857192145567774) (lf 1515687) (lf 1515687)) (node (lf 139103053766869) (lf 127553684701210) (lf 139103053766869) (lf 139103053766869)) (lf 2023639))) (node (node (node (lf 9597689991) (lf 70927023841393) (lf 9597689991) (lf 9597689991)) (node (lf 55528894308389) (lf 878300895061114926) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592287) (lf 8264979101420431556638) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 990900779605524500) (lf 7852564517) (lf 7852564517))) (node (node (lf 792713258540826760) (lf 3195157) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 15772115119) (lf 1117019164512288870) (lf 15772115119) (lf 15772115119)) (node (lf 745551) (lf 135804450734131) (lf 745551) (lf 745551)) (node (lf 68726792478821) (lf 130854501072956) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 720660063086346376) (lf 3293509) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 132503030849705) (lf 1144019868133081152) (lf 132503030849705) (lf 132503030849705)) (node (lf 9076798001593970114710) (lf 12617932860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007715)) (node (node (lf 122606352326811) (lf 3539327) (lf 122606352326811) (lf 122606352326811)) (node (lf 3825639449) (lf 864786796436258862) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 15838806124) (lf 1826911) (lf 1826911)) (lf 8523833403))) (node (node (node (lf 6198790635083801870468) (lf 70926621089857) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125906229436549) (lf 1080971125033140276) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325167) (lf 8412553066105004310580) (lf 17114325167) (lf 17114325167)) (node (lf 13208400242012121219110) (lf 122056126218266) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10182981044251920580612) (lf 3244321) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 15906349233) (lf 92369446895656) (lf 15906349233) (lf 15906349233)) (node (lf 15906611405) (lf 806222408020246540) (lf 15906611405) (lf 15906611405)) (node (lf 69826572574823) (lf 130856648556636) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 102815008776339) (lf 3342685) (lf 102815008776339) (lf 102815008776339)) (node (lf 483379) (lf 756690509506084888) (lf 483379) (lf 483379)) (node (lf 8120868889) (lf 14898937907) (lf 8120868889) (lf 8120868889)) (lf 1859763)) (node (node (lf 8191210140627843104910) (lf 131951059927051) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12416524441) (lf 1035926880811532340) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862815) (lf 6936696424625011425292) (lf 140202833862815) (lf 140202833862815)) (lf 68726792364093)))) (node (node (node (node (lf 1106053) (lf 139104664395965) (lf 1106053) (lf 1106053)) (node (lf 123705863954585) (lf 107215269888064) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570860085) (lf 1144030864054665300) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838173) (lf 140746884644876) (lf 8657838173) (lf 8657838173))) (node (node (lf 1171471) (lf 141304224555201) (lf 1171471) (lf 1171471)) (node (lf 10920724719606218145828) (lf 1135014321366990912) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 141300197744817) (lf 9150593972437638709312) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835915945) (lf 140748226822176) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1237015) (lf 3473717) (lf 1237015) (lf 1237015)) (node (lf 131403519221927) (lf 1080950781652107294) (lf 131403519221927) (lf 131403519221927)) (node (lf 8043744303020015894674) (lf 108863664898074) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9372026984762366017710)) (node (node (lf 121506840682637) (lf 3285391) (lf 121506840682637) (lf 121506840682637)) (node (lf 9002857885867424759972) (lf 9150422813661565763608) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070875) (lf 135805659840622) (lf 14967070875) (lf 14967070875)) (lf 16980549813))) (node (node (node (lf 172037) (lf 141304358887647) (lf 172037) (lf 172037)) (node (lf 8265006124671624773776) (lf 1135014319085289502) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139101174472885) (lf 1117024659453182064) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504023779) (lf 130851414065166) (lf 15504023779) (lf 15504023779))) (node (node (lf 927837191354310790) (lf 3178765) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 128105521160329) (lf 1026943873429831776) (lf 128105521160329) (lf 128105521160329)) (node (lf 9445602263833815416992) (lf 9150621006130030886998) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8255299691) (lf 120958090969136) (lf 8255299691) (lf 8255299691))) (node (node (lf 1677910037) (lf 3309885) (lf 1677910037) (lf 1677910037)) (node (lf 62126769446953) (lf 1008905282241953844) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098999269653364884) (lf 11006271524) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 132507192074417)) (node (node (lf 52229017165847) (lf 3187075) (lf 52229017165847) (lf 52229017165847)) (node (lf 1466535) (lf 1116979579476443166) (lf 1466535) (lf 1466535)) (node (lf 139103322218709) (lf 108862658117668) (lf 139103322218709) (lf 139103322218709)) (lf 141303956283577))) (node (node (node (lf 10134610055) (lf 70927023808609) (lf 10134610055) (lf 10134610055)) (node (lf 10773348927599102173188) (lf 1008913530592428078) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8523341883) (lf 9150593953745941037086) (lf 8523341883) (lf 8523341883)) (node (lf 130307497681061) (lf 129752305074196) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1204243) (lf 3326229) (lf 1204243) (lf 1204243)) (node (lf 1450125) (lf 1135039060579942512) (lf 1450125) (lf 1450125)) (node (lf 1486246157188972554) (lf 98416626565146) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 1639378441399517284) (lf 1900742) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 828750302635262088) (lf 3244363) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11879653521) (lf 1080987065535823968) (lf 11879653521) (lf 11879653521)) (node (lf 5839167513) (lf 1622195) (lf 5839167513) (lf 5839167513)) (lf 2056437)) (node (node (lf 122606352326799) (lf 13087506576) (lf 122606352326799) (lf 122606352326799)) (node (lf 8120705081) (lf 1026916383021891630) (lf 8120705081) (lf 8120705081)) (node (lf 69825364451359) (lf 129757942448236) (lf 69825364451359) (lf 69825364451359)) (lf 16980598971))) (node (node (node (lf 756688309946753158) (lf 116061638510494949099438144) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 6912548903) (lf 878307492936286266) (lf 6912548903) (lf 6912548903)) (node (lf 35738356162593) (lf 8855392017465150701620) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643271) (lf 140747824168986) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 99516071190675) (lf 3227941) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906152589) (lf 105563586428992) (lf 15906152589) (lf 15906152589)) (node (lf 1695823) (lf 12013633548) (lf 1695823) (lf 1695823)) (node (lf 69826438324271) (lf 130856782774366) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 981886983952629915) (lf 3342687) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1532083) (lf 864776900563173400) (lf 1532083) (lf 1532083)) (node (lf 991257) (lf 1900595) (lf 991257) (lf 991257)) (lf 8389599349)) (node (node (lf 35736342749209) (lf 139651064135806) (lf 35736342749209) (lf 35736342749209)) (node (lf 11585104751533025091634) (lf 954865386053599290) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202699579599) (lf 90169349013516) (lf 140202699579599) (lf 140202699579599)) (lf 114852675792889672121417788)))) (node (node (node (node (lf 1204359) (lf 9445872513899808129212) (lf 1204359) (lf 1204359)) (node (lf 106113677893785) (lf 125357413072996) (lf 106113677893785) (lf 106113677893785)) (node (lf 1423205656265465914) (lf 1117010365802020950) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 141302345490653) (lf 84671925010446) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 9961593097067773902854) (lf 141303419248833) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 128104447402149) (lf 1026937276360065108) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115557105825) (lf 9371981922920320254016) (lf 106115557105825) (lf 106115557105825)) (node (lf 136905372803241) (lf 103365099356196) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10268893331) (lf 3408183) (lf 10268893331) (lf 10268893331)) (node (lf 11745419407) (lf 783718703803252776) (lf 11745419407) (lf 11745419407)) (node (lf 761941) (lf 16577151002) (lf 761941) (lf 761941)) (lf 9372022478413690945710)) (node (node (lf 121508719730837) (lf 3457393) (lf 121508719730837) (lf 121508719730837)) (node (lf 466995) (lf 8265105198911463276568) (lf 466995) (lf 466995)) (node (lf 68725718605909) (lf 9396355084) (lf 68725718605909) (lf 68725718605909)) (lf 9298276040562678857908))) (node (node (node (lf 11074084997) (lf 140203773386943) (lf 11074084997) (lf 11074084997)) (node (lf 10699552943005363372067) (lf 878307491728326696) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12685058205) (lf 1144050655263965304) (lf 12685058205) (lf 12685058205)) (node (lf 8634112179769926238370) (lf 8707556838504631844884) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 88520417992841) (lf 3293453) (lf 88520417992841) (lf 88520417992841)) (node (lf 8560118009301034123400) (lf 1135030264486920288) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 827477) (lf 9372081019704308629600) (lf 827477) (lf 827477)) (node (lf 1941739) (lf 130853695766576) (lf 1941739) (lf 1941739))) (node (node (lf 88520954929301) (lf 3408193) (lf 88520954929301) (lf 88520954929301)) (node (lf 1369155863667154990) (lf 1008908580776837178) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 6376054807) (lf 11811577904) (lf 6376054807) (lf 6376054807)) (lf 141303419314353)) (node (node (lf 34636696870927) (lf 3416479) (lf 34636696870927) (lf 34636696870927)) (node (lf 2023615) (lf 810740302372831272) (lf 2023615) (lf 2023615)) (node (lf 121510330736797) (lf 108864268730428) (lf 121510330736797) (lf 121510330736797)) (lf 1153058410315284664))) (node (node (node (lf 13356032135) (lf 70927023611969) (lf 13356032135) (lf 13356032135)) (node (lf 125906229436579) (lf 1116999921649516590) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575611) (lf 7822257252446690033710) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079461) (lf 87971265249306) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 10403094675) (lf 3195163) (lf 10403094675) (lf 10403094675)) (node (lf 1941669) (lf 1144052856904466556) (lf 1941669) (lf 1941669)) (node (lf 1925325) (lf 13288669235) (lf 1925325) (lf 1925325)) (node (lf 16175177957) (lf 999920076843630684) (lf 16175177957) (lf 16175177957))) (node (node (lf 10404224882845061103626) (lf 3162451) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 16174686353) (lf 1117018061578109028) (lf 16174686353) (lf 16174686353)) (node (lf 991319) (lf 122059079008307) (lf 991319) (lf 991319)) (lf 2056439)) (node (node (lf 105014032031887) (lf 107214464483380) (lf 105014032031887) (lf 105014032031887)) (node (lf 94300641436780481642561560) (lf 1135002774078980142) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 105785658228184424664121374) (lf 6493920523659648335884) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 16846119099))) (node (node (node (lf 221195) (lf 141304359002305) (lf 221195) (lf 221195)) (node (lf 11342766215) (lf 1026927929907249210) (lf 11342766215) (lf 11342766215)) (node (lf 35738221944865) (lf 8855301948771138011194) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407143526599) (lf 96767761055776) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 117108525703317) (lf 3424553) (lf 117108525703317) (lf 117108525703317)) (node (lf 26941189316623) (lf 125354795728996) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966972615) (lf 108863664799758) (lf 14966972615) (lf 14966972615)) (node (lf 110621361578709332567834670) (lf 17181769856) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 88521223397517) (lf 3408231) (lf 88521223397517) (lf 88521223397517)) (node (lf 33538661720085) (lf 1026906487148806168) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241869907) (lf 15838576691) (lf 6241869907) (lf 6241869907)) (lf 8389566565)) (node (node (lf 1297071879269629976) (lf 878307490654584856) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 105016045559963) (lf 1116994972639232058) (lf 105016045559963) (lf 105016045559963)) (node (lf 8265145767599913156766) (lf 891816089708101644) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224768189)))) (node (node (node (node (lf 1597587) (lf 70927023726687) (lf 1597587) (lf 1597587)) (node (lf 123708011454621) (lf 139651064234110) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953559227) (lf 1035951070067343456) (lf 12953559227) (lf 12953559227)) (node (lf 140752589668572) (lf 103363622961166) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 87420906365063) (lf 9482770506746634698944) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318121808009) (lf 1135023667417153620) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197695665) (lf 9298276011418640646208) (lf 141300197695665) (lf 141300197695665)) (node (lf 1117020816129425576) (lf 120957285662756) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10671546515) (lf 3211577) (lf 10671546515) (lf 10671546515)) (node (lf 16040452239) (lf 1035920282936459304) (lf 16040452239) (lf 16040452239)) (node (lf 6241820693) (lf 10737836064) (lf 6241820693) (lf 6241820693)) (lf 70926084202545)) (node (node (lf 8117414157133615939732) (lf 3539315) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 319511) (lf 810734804814692382) (lf 319511) (lf 319511)) (node (lf 1567320846489067610) (lf 108861584375828) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 974935))) (node (node (node (lf 738671712145571973) (lf 9445881518900173848766) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1368227) (lf 1080971124227833896) (lf 1368227) (lf 1368227)) (node (lf 9298023808194401697948) (lf 8855193846986918133790) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6778806309) (lf 90169885884436) (lf 6778806309) (lf 6778806309))) (node (node (lf 97316510998665) (lf 3260687) (lf 97316510998665) (lf 97316510998665)) (node (lf 1925295) (lf 1117018065000661092) (lf 1925295) (lf 1925295)) (node (lf 963883583311200390) (lf 9372081028500401651824) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925347) (lf 120958896275516) (lf 1925347) (lf 1925347))) (node (node (lf 101715631349909) (lf 3178821) (lf 101715631349909) (lf 101715631349909)) (node (lf 11879702673) (lf 1008911879311720512) (lf 11879702673) (lf 11879702673)) (node (lf 1108007568553951430) (lf 990888681219186736) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1153054011731804336)) (node (node (lf 86441664369572614550765582) (lf 3383707) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9076653869361316282518) (lf 1116985077034582056) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811344028) (lf 15570878600) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8523849851))) (node (node (node (lf 92919001325703) (lf 70926889525345) (lf 92919001325703) (lf 92919001325703)) (node (lf 125906229469349) (lf 954870335466537012) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325103) (lf 8265096203806836424750) (lf 12819325103) (lf 12819325103)) (node (lf 1099008066820260004) (lf 13288816666) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 7748434236364146507923) (lf 3440927) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685025445) (lf 954846693550620696) (lf 12685025445) (lf 12685025445)) (node (lf 1794243) (lf 2023560) (lf 1794243) (lf 1794243)) (node (lf 9298240007368016167116) (lf 1071986466974711916) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 85232590957989897410068490) (lf 3195229) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 132504104607889) (lf 1135043455203901560) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120967253) (lf 14764703795) (lf 8120967253) (lf 8120967253)) (lf 2056419)) (node (node (lf 122608365592719) (lf 117660831580246) (lf 122608365592719) (lf 122608365592719)) (node (lf 16711622837) (lf 954862087518715956) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862871) (lf 6493947545257412608012) (lf 140202833862871) (lf 140202833862871)) (lf 70926889492573))) (node (node (node (lf 17985282058) (lf 141304358904033) (lf 17985282058) (lf 17985282058)) (node (lf 11745419399) (lf 1144021520219095098) (lf 11745419399) (lf 11745419399)) (node (lf 96716463925156082222497824) (lf 9150548933142830039098) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9076870068535266394278) (lf 13288865824) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 117110136348821) (lf 3457327) (lf 117110136348821) (lf 117110136348821)) (node (lf 61026184060943) (lf 139648446890110) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966972559) (lf 16577052686) (lf 14966972559) (lf 14966972559)) (lf 132507192090855)) (node (node (lf 103914386186389) (lf 3178861) (lf 103914386186389) (lf 103914386186389)) (node (lf 93091568025198314593337364) (lf 1134992878205894680) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6376087579) (lf 15972810803) (lf 6376087579) (lf 6376087579)) (lf 7852564533)) (node (node (lf 10625756967207516225560) (lf 1026927927625547800) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819325083) (lf 1080969474155085888) (lf 12819325083) (lf 12819325083)) (node (lf 9371950412022486253726) (lf 127556637523980) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224719085))))))
set_option maxRecDepth 524288 in
private def p41156 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x69c0ec8e7f08ee368c264907908ee13bc26584c712fe26044c289af1362263c46a88e5120624b44b1815903ee0cdc20d80cf01a204ac17a8375210602ac00780471b3e3dac0848dbd0a221682841c0b11b75420616a8e98a0ff41ec277907da0a236ea83dcdfd0996132403f88b712da261c83cc6cd1da1410e4c7892ca03f132c821901f1bd122e649988b8a0ef132c03f507587da41ce18f86bd059200640554e638e5a20a438948e9931e23a26d1c4ef0992398c6d186cd008e02c44c080ab13620bd44818336a0e30fb4837c6bd205740ac164506d920641ae4d8895ea0d31af438950678d7a0b2401084e4a0cb02cc831c31f015941864bc89a91385417e35e84e4a0bb02b4057905b808e033282bc583105e415a82cc58320af185c2fd50558c3213a40c785830bf616f42e0883520a71e344095051808e02c4054504f81ae206a826c047016e02a2825c6bd059141262c7816ca08f02145a2504589d202cc0c7808ca08713243668e82a0831e9c3d185fea07f1e9c3d185f4a07b077c23380aea07708ec0115039875e1d9c33f5037854601b281ac0bb20670c54055503186ea09a2817c3fb02dd40b603d80d11f89236e4c788daa05708ec179502984760b22813c82f0bf51fde3fb88030ed5409602684c0a047135c268872d0ce21c3280ad01500f940863f386cd203f3c8c03f501d8d9a406e2fe8964a033124425083bea02f0dcc1b88022a02b3c8c36650139ffa3c5a808c6710981403e143806ca01b228c384889ca0170c7c055500992da2412803d0071dd2180c77850078c12183c770500589623c6c1df84c1098609cc27b80230a1a1502801d001053a0efa800c2af028201b27aac4e71ea901ee039802700f53ffe035806907ce05227fec1c9039a0efa7fdc26f1dfd3fe601380811e461b2a2fec96d130d17e62fe84db0bf13fde383870109c93fd60908540922b1e8c2318914907b1e8c41e4ff387d20ada7f8c7bf0f36211c37588229fdf0db407a83dd07213fb60c881890a553fae1d483a503d53fa630c85c092ab25542674fe787be040a7f2c45d094d3e760858148937b3e744de4fe3917a3f864d889809e871e847a14f8d9f1a0dfa7efc3eb1e853f7634b8fd49fb7117444084ac87e30d9c1f84fd987520e940f04fd7937e26f27eac7a107d21ed27e9c57f037205627e8c3b509593f3e10f84aa9f9b086c2554fcb81a205627e4cfbd00f925064d889409f8f01b40634fc582b23f0e79388ae9f8304947dfc5070a853ef645c893312913eee1dc81e0921b26a44864fb981c60dfa490c9bf12413ede3468fb584f21a027d9c64b0ed53ec60f3837e9f5f1e8434a87b49f5b1c8438f8ef89f57116c2564fa988ce1c427d3c3e108ba0d6c253491381fa16f2455c8ab12250dfe1b2837e9f4b1e8c3e488389f3b26fc4d149999f3a0a4a47cc99911f13e8e1ec82689f431b6440b4f9f9272269e4d489a6872b0db41ca4f9d91f226644d54f9b86da0f641c841e7921626920f1c1e3076a079a7ccc1f91f2f22c47cac9b111c924ee455893a92f726644bd4f938f421e147c783a70f693e463d0878907be1ed27c7c62f0d013e3649b890b936e242a48ac7d5107922b64568915074123de4d488f692eb26fc4ba49979332265a23fc93508fd234e18783be915322a44694f8b86de1e8c3ea876a9f131e743148668871f0db41c7439386da0e4a7c3c44b1f0b1f141f7c36707dd3e0e0c582329f03045c0a54f7f84720a127bec9451197263c4654f658a0e14b240dc58902d90e361b6838c902f206c3a788169e671e9c08e85070a8132f63c6881899771114243866187423ccc49a465b8f423d92257c7a504fa18d433f414f8cb61d443304147829e0ea40a344ab895e0e942554c99993232ec4258cbc9ef7071c7bcc0d702d93dde441845d10793dd61f382b69ee7061c7b8c0390119127e0a681d1077d123e24f848f077d3dbe4c18f6d9342250a7b5c4e90072065404647bb87ca1eea260c4b1098114c63d083e90f7514a629487530a6123fe3a787610a4d0ae64cc88fe856b0ad41d382b8972b0fa43dc4b9397262e545cc854917353da607e852c9ecf0fac3dd4f6587d61ee25c9cb91172e15345c94b918aa6157c5c84f6380523d8603e83351ebf22c44d889029ebb02a4055806b00d2049423283e71e353d6e18587109eb322d47abc98f12c53d5635b84e49ea71ac42724f5184861daa7a7c13d020523c64b688f09e9b147c2d04f4b8b161daa7a4c2ff01313d1e2c784e49e8b09cc1594f2180523c8403ec07300f93d0e3c187b6813301d404c4f41861202aa79fc01900263cf6156806a9e7701ac03483e705653ce61f184ac9e6f26dc4cd4f358e3a1b2a799c9bf12293cc614f806a9e5f008400c867109813cb6153806a9e5722bc45dc9af11753ca609d83be9e4f26bc46a4f2591ae26c445e4f23930e25b445b4f2184963c7e45988ef934223ba78ec4fd0e293c6e3d28279077d3c6623187d5080d3c5e28080ae9e2b0f8c10b81489e27111c0f984869e230f8c110814c9e1f1e8c3858f0d85021a0a785c6e904e20c02784c2790cfd192631486489e0f021410a81a49e0b0d3c04282f2855704742a0429b85560a6c1df4caf8f3a1e7c6574c5d8886111462e4f0380aa1312780c3c30816120277fc6290ccd0946128825b0045) (ReplayFast.packedGroup 6 0x1f4c41e50ed8fce1b32875c51901cd43a61d2814aa1cf0afc27250e59ebe0cda871c31b077d438602390df806a019a86ec83106461c4a86dc7a7009e151285bc5c10b7a1f3c3c690b6a1a7116c86981e8a1b30f8c8558144880f0dbc230840692870c7c35e8942a1af0c7c78b50d586de101a869c3a90949150e3d38542a1a31dac80984b509c9433e1ba8108a19b23a40fb50cb88ee0cda864c6c10ed5431e23c8416a0ab415c82a50c58f6222824bcc9a912f1241e4998906a1870f7413450c1810a2c3a85fc2f3063e42f635e90289337266c3a54c01a08e300285dc03902fa035c08550b980ce0bd41438332a11b0c7c35e908c92e30c9c277831f20b923864b888e0a16f148c4c3876a928702bc3898019128542d6308859ca16718540fe50b182323ffa842c89f210a1c4a857c5110b8500ee01d8ebc918f26c446350ad8a2e1672855c3b5094942a63cb876aa14f0dd4852c3ed0825428e47482009f831e9c7e050a18262039a84fc7a7024a150a84ec56b03ed426e07588c99342232246ac8d5135e24fa84cc1a7212f07dc2b589049b3f08ec1344987896a1afc27244cb8486008a01dc03b0fb6132c7688d9f0fc2261c766902b09e6388484ac4ef063e425283ec1f711aa26bc47149879daa13a42c186170b7641f430b85831aa613bc71084f51da6415c4178986a0fb3b5430b84e90b0617040c78e7f08ee060c72f81951c8a13bc83e81a71f9623544d78901066e0bd484acdbb2127011c05880aaa1230c7c8344fe98b063fa2843c0b11ed541ee0238033016201aa475c93311d53efe3d38fbea0271aec35c876a899700ec2658d9f9da21f9c765490588ee07f2265c03b120a367c843902b1da237f476684f31c421f8476a861d0996138c80944cb8fb6132c26385c10b76062c0bd851120f542361648019015d421e3ed84cb098e160c30c85c10b76062c0bd85111bfa41ee7228e5f00fe009c06888af116626bc4d088d51192057420780ea9b3f241401d84d71b3e40ac7688ecd0fc213cc76a8e210c3a404e3f08ed51a9e354c3ed84ef1d9e1cb418f87130e2220c4339902d0752013c809502da0320efc3d888a29b3f1354482803b09de3b446fe87e100563b5481690871c4213d403e8ed3115e38944d781a7038e235472f8fcb1d9e39143968d9ea05b1f8476a861909aa1f6c2778ecf1f46388427a8ed31c4a20bc3968211113d3e8e05b8dba9b3f062c57c49439e320b22482c4ef128637f473f8ecd20ee11dc27988b71c4225b4482833705ea41ec7d14943928600ec3ed832709de160c7688dfd1cfe1f8483b84771daa22dc458861712da26c42e0890511ca0cdc19c82f5050e367c7d18e2109ea3b4c41786bd21193e8e05580471b75367e73f84ef0192033402380af034e07640fb819b025600d403649879f8217d24a1c03b09de135c4a184f509e63b446fe8e7f1da63b343f0907708ee3b5445b882f12da241419b8d9f1d9d250e4a184d700760c9c27784c9205a40ac7688dfd1cfe38843f0907708ee3b5445b896d130e24143658337067218e43228ecf05ea0a1c74c872d0e262d040558831094a003c00c8fa2a05b250c19384ef099613242638d531da237f473f8e2100fe11dc45b896d130e24143658337067218e432282f5050e3a6405680ab034e077c0ec81dd001e00640288e5f04d240b48488e449b3f0bd46cf509186da0efc1c282f2a11f0e141df4943a0f6135c4a18ed0a11b1c4c3968ecea1030cdc0fe82f5034e02ba83dc3270192033402384ef099637f473f8ecd00fe11dc45b88b112da26c448288e5066e0bd405781a720c540ae76984f11d99367e396871292870c9c06480cd008e13bc26584c9098e37f473f807f08ee22dc457896d135e261c48288d50d960cdc32282f51d3202bc0d381d90476397c16483ed02b500ee01d8ebc8127183c655403ba0f6024c6cf84c91da2388436684f31306261476689a1131e250c4b1902b00763b2c26390798a2e168201dc4e9031e18642c185bd011a1444012803b0972191474c502ba0f6024c05e8dbaa04f007c272501f8b1e05ba76fc2430591389630d90269c0720dc2fd4dd3806e050c1518070930320bc389492d896a1daa049cd9f1ba639fc70182f51c4213d4049847709923b4476986cd0d7a26044c289b1131e2394481892d03ee0ce420b812b050e0fb416480190026019c6dd4e0388ee132419b89031362260483c4dd39ba6367c73f8477064e132476880cb1c421b3401984f51302261476989b1131e1af44728903125a0cdc20b841b05ea024c1f68375059207dc8408085003a04ac1bb81031c8938064d8908c9ba7367c19384cb0992407c23b908f1362240c19b82f51c021b344c28987131e25b449688b7082e01fc1f68dd309ea41bc7014e019c4a380427a90771dbe22dc35e896d125e105c1f6902aa11f132c264898111621b3403f8e00a0eb05dc83a808ca11b2604366508b87c6129283fc6050b3d093e1ba824ea0eb13540b64d9fa0f6367c059907f034e073c0e190749f97132c2638fcaa0eb13bc26584c9098e3b447668e5f0d9a13c44bf8ed3135e235483a815aa113011c09e8068a10f13bc0e7904d1b75421617a846b066d367e75e8d9f1cfe41fc0d3847709923b3476886cd130226c447290638c1607f26d1c4ef20c5367e75e907b20fe)) (q (ReplayFast.packedGroup 6 0x45060dc89a1227f001404b4ffb82a236e4897807f116e402419389430c32160c7fd8e43027a00d4116846b066e0bd417f8ec709fa24f44d485fb094e43e41ec904b003a040a7fdc151064e01e40708ebd09ee3fea878c6a705fe1bea82bc1a702a206e487c8ec10c32160c27e85faa00341346dc4943a0021c640c58e4302f6397406880271d8a01f44578f2720ae1c747618ec71286387c6dc89a11d8213f475e804d2021250e72e8d471ed214044a150b780a6253282bc18b1c86009c03e88af1e4e05ec72e80d11d5636e406190b720ae387a85bc17b1cba062c7218027200201f44578f2701a2268476085830c323aac6dc80c3116623246a38d4b21e242dc10181d1039601bc89ec29905520efa85bd0b70bed43c60bd8e5d1d8a062c721802700fa22bc79380d113423b046dc88b31eda3af429e853901be3f4c74b864521bb147425c50b781863b1427e8ec70e363b2425182310256449a82bcf6920ad424627d80530151415e18480ad014e137427f801905923b041f6857f02b9400e0618db8a003062c721817b1cba009c03e88af1e4e3c04755900309de00ec7e581a71b72413470f84f31d82186480050038316390c0bd8e5d1b72400c70f8f692073413427d8ebca00736e4780818b1c86009c03e88af1e4e05ec72e80d113423b0430c8e43004e39740688ec500fa22bc7558f2713423b0475e88bb2002069c4df809b02ae133417a82ff07da272c7638645209608ec74b500189ee160c03c8ffb8bee14f429c80df1ff30bcc7e9c04d096244ca7b4c1a7039e26fc2bf8ec092ef25dc4ac87ec9ebb14048464f01864e44ba77fc4ef017602a4731c0531d7938961b790b69c0700d4801449f8232127a5c8c0471eb9272e0398ff8937f009c04049b78a0243724dac6bb1cc526c601a9000935f13f471249a989fa380a4d0c0771fa5267e3ce8ffa933b1e547b4499b8ada2e424c7c79d1dfd19a63ce86688cd71e7433546658f3a1992333c79d0ccd0fce1b383f28f571e643d548258f362092413c79b104d208e3cd882282bf01dc0af415780ee055a0aec07702b9056e03b815a82b301dc0ac409b80ea026a1bdc36506f50df61b2837c87030d941c0409580ea025204ec0750139025e03a80969317110c780407f80e601fa4b6c17521e125a62809090929b13e4808493d89fa415a495c93d125523ee49e88fa926726a44a648ed935223b2498c933126123ce49988f291bb24cc46e48cf9266233a461c9331185246e4d8891a92b726dc4cd4959936e26d2491c9b7124508de4df823691fb26fc47e495792da272a497c96d125d14164c78504801b268400649539342256a4a5c9af1295245e4d78916914b26bc4524951935e262a4a7c9af12d11d2e4cf874a929b26743a5450592b214124a5c9570a09133e4a884ce923f253c267491b929a133a48cc953099d245e4a584ce87af247c1eb43a192360e82476c9190741229e48b83a0846f23b411b400d914e0032452c8a500193f7e3d08fde9fe3114c7f84fb58f4a3ed27dbc7a51f6d3fd62868ff49f5f0fa47d74f938d0e3e4a7c7c7a51f1d3e9e4408fa69eef1e8c7bb4f678f423d9a3ddc7a10f752e563d08b94898b12c426244bd896212f2781c4b11e0520e63d1883890831e8c420483b8f4620ea287c4b30a1d1ee63d087b88f6b1e843da47b38f421eca41fc7a3107d037e1b980de8f6f1e843db439186da0e42340c7a50d013c363d28f0c8d071e94341467d8f4a19f2784c7a51e1119fe3d2867e898712c426144bf896212fa31bc4b50c6d3cbe27c8f2e85571e9c155453f8f4e14fa2a3c7a70a8d15063d385408a8b1e9c2a2475d8eba40e2657c799195d44be755912f059e37e289dc0bb1f8b014c27d8f4092d7263c4b5408180e603447e28080a25f3af48978eaaa27300741608170a26f0efc09f8385020544d627c84e4a107161c841512f9d8a01cc6dc804d018644bc72180270a3a3b0c156806b006e3a5c32280811f7a12e2899c037207544c60e281c1077d44be061804d225b04f4895c03500d144a6202876aa24f1474073512589a2136c2de5123861a0efa4c8c96d1321448640f86faa06714048195119827a446288fc49d2237012488d511d891a0c4c1b05117817a445a88dc04b077d4466082801700cd445e274818f20e700cc0464fa38a3a390a7cac17b103501c6156806f80de003c0384f378fce167a4b8c9711d79368e1d0874b1e6e245a4b8c03b1f2a40ac38c84ef12e23e8c6a78da3038641ca6d1cf9520563e8c6d15115854a0efa7d1cfa312e141ce78c9072a2271e2c40c5105894a0f641f18102a12b0f6c081507783a60efa4b8c9711f2a40ac84a907692e313bc4b89104a10716143b54f199e3242424b8cf9512e2420c83bce7f1d9a069c6fe9077116322c44d888e52223182c4824971a1063e544b8902aa20b02b418f9104a21f0abc1df510786ee3a9a881c37701d524761d0893d12393e5601d910700761c642779103105e424246bc9b111ad3b7e35f8ede92bf3e544af510d8d461a843178682a2170a1c19851098f5a228a883ced10e423b52882c03b22073b4438e8ed2a203183c2cf50ff936222c215ac25d056943f623e8b3ea1f712cc27250f986de3c6287bca851522213c546496392c6263c4a250f58e12419a879c017015143c60e1904ea1df) (q (ReplayFast.packedGroup 6 0x35146a48d4b0fb61f7c7649171228e0bd435e906f229a05d406b8f79080a0ffc26f85911b7200d409e822d020a040c25087952236132c3b5514d87da397487c815b03723b048a19085a29a42127a6cec5116a3d5c45b85fd02be3afc72191590d9a13347a651599c86009c76288b31eda057c75f91590d8e45b28bcc58f135d45c604d8099066a0cdc0228043088e0f2c330c661090545b628f84b8a2b3057c75f86f51d8a1f7c764914722b144060398954890b1bd40af8ec500e63afc8b6830b0d561aa42668327116a3d5c0f68d451a9244048b886010b3a167c3bc87df1d92128c3988bd3175a2ffc22884850a2624ec3a5510180e63afc8b6830b05963a5c01484cd116a3d5c4578f27116e23c488081751cba45c4300821d043e167c3ef86c71d921cc430d83611d820a1c4d0800b049545c618582cb1d2e22dc2fe8db922e2191436851778fb61f7c76484a30e6245d6417889ea20301cc75f916d0616133445a8f5700f2390c0d1916f1b724404760917122e7180c2cf51718186351c6a587db0fbe3b242518731113e08c41b08831027644f28b7c60122d1440645a8f570b1e26bc76487df220145b645b85fd11721b343ef8ec912aa451e2b98575135e3b0237ac15f1d7e3b1476386f5228e01fa89bc03d226d45ae03e802922cf0b2c74b515593221be28a3c6a700e622bc86fd167038e437a897c04d00d51bd67628ec702be3afc6a28d490dea3aac03f82ff0d4e22dc45791470bfa40244c888bb0d9a0cd419b90f10df2026404d87df0fba09bc22383cb104a010c88fc8ed13851bd67628ec702be3afc37a9155223e351c6a58db9018601f401280270052390c74b813d053e08a4246912ea23f1a9c88f51698a3216728b3cffb1cb9459628c85a2a2c715ec068815ca2ab086410e91551b7201f40148e97053e01ba8aacec51d8e1a9c0af8ebf223f01cc45b88af0bfa1b343ef8ec90c36437e76090bf8aea245a800c03720011bd675e86f5202336e4061804d00fa009401380291c863a5c09e9001853e019a37acec71d7a3b14353815f1d7e01cc6a38d4b116e22bc2fe89910d9a1f7c76484a31b72030c02682310276050c48b85730aea3b0427b85fb103a20cc37d86f5227a0efc17a8663047e0a127fdc57b122d3fe6246911e9287014c808430f827a437a0afc15f09de250c1878e1f039e3b042788ec71d7a014c6dc80b72015250e1878e1f02be13bc800430f82be13bc27a8ec71d7a36e40268ffa82bf3b147fc830f0c3a3b243908eab1d86057c107821300e236e2187c07f02be3fe438c89431d8a01e46a388af1176455476391631c3e14040e1830f1e3242fa187d1551d8e0c3c6dc5163834e1c64761809b05ea3af48b0c6bd09f2457e3388710861f1c64061830f041a01c4761430f8186351c6a58233023204f40a18e4322ba44f4187515d834e07440e28ec11cba456e2bf89bea2ab1c6438d871d1d923aac76184a31a8e352c6dc80c3055a08cc1b081190286119418283be82bf057c03f512f818608a488f8066a00704dc09f83be82bf3fe438c89431d8a22bc45d894f02be1874764871b0e423b0c7638eab225e186476086011a8e352c8018e5d1036004400b80db1b72030c1568067223a050c112830f877e0c3c1b05003837215fc2ea85331d7a13e433884c50082025a0afcff91d8a400c38e8ec702be455470f415f9ff23b14801871d1d8e1c84764893d1d823b0c1938943115e1c6403c8d471a96057c72e881b0b1205bc00e80db01ba1af420283ff1b720bcc153864d0ed620043d68655205a19cc34d464d8c9a19b431b415f864e3c9c45d815f0372026c8abc2f520dd44be70f831581760c5428080aca0073b144a18ff920063aac6a38d4b225e397440d8017003a036c6dc80c3045608bc0a1848d077e44f418782850ce63b0a897ceab116623246dc80c3045604ac09e8e43004e449e0689126a0073aac763871b1d92128c801822e9ff301e46a38d4b225e3fe470f9157038639747b48e431b7202dc09e90e122b63ff41578ec2a2b70c9c14a82f2a2b322bc0398916a2af3fe481cce1f207236e28aac5012001454e27d8053015d454606b8104a0af13e425f415f87da415c2bf8097000a057a8a7c6730509452e45e9145a1fe01fa7fdd0111d853fe6897832700f201fc45788bb1e4e36e47fd81a7012e026c00282f505fe3af4763906f07da055c72e81671ff13fee8978ec500fe22cc46488b712ae26444a18d4b1ff6397440d8589003e033c06b816f1c86009c8a28ec1228e3b1c8a586bd080a0ffc272914f0b5a18747fa883d0a3a303c60185d11749453e7fd8e5d0b12250c40d914b1d8a44bc03f88b71322255c45988c91b72033c06d80dd02de035c7218027228a3b048a38ec707fe40241938d471a963af48a782f506320cdc1df846b22a5453e35e8ec11a8e352c8a791510e2e19c433d874120320efc8a9c1430459453e5d68541229d45468a68914a29f30842e58c14a29b1cb4761514b9d8a44bc03f8943116e26444ab88b311923fec72e85891036033c06b8e43004e451476091471d8e13e475e5149854e01b28a3c8af117622dc4c880730d4e0bfc878809b0b9e245a8a2c619228617ec40e90f11d8e24f4764851d01ce04ac2b5856f045a11ac437514389ee3af27fdc07f115e3c9c45d8ffb1d82) (ReplayFast.packedGroup 6 0x19a77fc37909de4214731ce1f1dfe3d34763831f1cc602aa77fceff06f142160af8df902ee39740c38e4301a2121475f8379098e45640d3908511b23c9c4649170a2b30de427a8ec709e63b0475e815f1bf2061c72184851d7e13bc2648ec5059e3aac8a391589e3b00bc78e4eff9dfe42444b88eaa8a2720bc2fa437982be37e476285131c3e0de43538ec70a020c7c8498db886f3121475f8ec502be37e42898e1f06f2073c76081c31cba15fc03b891f1eda0b5474b919b80621914838448582be12146fc51658fae101a289c15f1bf21bd428950b9877e26be08f81230045144e2898ec502be37e44d78db900660b5474b80310c8a45bc4a390b911e2001c020824b050e01aa85cc379034e24fc45d8096935f0de428989af1d8a01d40d3815f1bf2061c8428e4311ba466c4aa508582ee061c72e8e4320cb03440ac49af8af615d472e81c71d81250e29685c286f3057c6fc894306f213444d790651c3d26be1bc84d709aa134476285131286057c6fc8d471a9601d48ce82cf1d5626bc72180391ef239742bd808905aa3a5c018864522ca245c6dc813d045208ac23586010a2e12e44a389450bfa40247ab90850b363b2436284a11106124444b911b21721c4a8b2c93f20e142163ef87210da126be289851f005e057c6fc894306f213547629085099a0b5474b864522da25147ab859d0b421f7c76489af22c9421601780751d8a144c4a1815f1bf20b3c16a8eab1d2e19148b68947127e17f48428916a33b0de40af808b1bf1466e28f802f11b23c9c7b6895d22da465e36385a091ab23548b65085a32242128b7d16d0972390c288813d020a1aa600b806886f3250c0af8df9232e3b14289894302be37e46a28d4900ea36e401980bd1ee60234721817705aa00bc28f8e5d1d2e15ec068864522da24fc4a28f27122e232c7ab91631342056435486ab01d645bc2d0844d1d820de43ef83ef1d92249441789330bf214cc4a551998ce212f28cbce1f0a0241927a3c4fd1e8d4656301859ca327013401151918fbe1c84366518f87ba0e3a82ac4fd20a9463609580e6a317134404651818c8a0b5474b49439286387c0af8df9016645f68488ebca2e32574017851f01ce15ac2ce49439d8a3b1c0af8df912861c741678eaa9e0325742ce49439e02250a8b5d11b00cd3c060af86f51bf1250e7638f011d8a144c353815f1bf207b44a18e5d1b7200cc83a80d71c86456601782d51d2e191478ec6cb1ede45b24a1cec71d560bfc03a86a71a8a35242bd891b122e22f4481897f0d9a1f7c8b846f5817a36e2289c15f1bf23afc242d1171b71057e762815f1d7e121428989431e9a3b1c37a8e1f1d7a014c88046f59e9a3b1c0d384c9098e1c642798ebd1d82071c72e807f115e1bd445d8f271d56056439080051d923b0c04a882f0ce20bd478e4f4d89e213d476081cf1c3d250e03f8ec5090a144c7a68ec709de057c75f91591c3e0c54755897112863b0a8accf4d1d8e13bc26484f31d7a3b048a386f51d55451e38c87211d923b0c41789af0ce2138c38646f5916e17f438c86f50d9e18e46dc8ec3055a437e338869c9e9b1c7427a8eab1dfe387a289c07f1e9a144c0d3815f1d7e22bc8ac90de9e9b3b1c7a688af090a3b1438e916b1d553d3676286a70a26057c7a68ebea1bf387c0e781c31d8239742ba917c9e9b01cc86f45138a2601fa326c23d0c99144e8c08ec502be3afc24288b51eae451c36286a5099a1c642cf8db90c063b0427e8ec30a263aac3908ec9105e1c343388ebc8a270c2c06182ad0a263d328a3c8b51eae22bc8c08ec502be3afc0399147122d45963018ec0a28f15cc2bd91471cba3b248c487df1c86183c8b2518982ea3de28c0c4851d8a3b1c38e8eab1d86460403d8db91c86461e06182ad027a01ba8c0d1811b7246160268ebca3033b1476386a7090a22dc2fe91810d9e3b0c38e8eab1b72030c15686451d2e00dc03551819d8a057c75f84850d9222cc7b6802b20e3145c25c503981860ab41b0448580f2121470f9181098e13bc81c81cf1d8213c47638ebd00a601fc0e18e5d034e22bc793815b063e40d483851838cc613028c0c4851c3e057c75f9039034e073c0e18ec11cba15d48be917f915e01fa8bec15f1d7e3b1403c80731e4e3fec0ad86a707da3b1c18f904b0a0241bc00c9034a2ef011c8abc0b7225940e62429038a10b451c764501189f6014c17a80ae890b057c75f8ec500f2121426384c909ea13cc7638ebd1d82404484281a7038e397403f88af11763c9c0ad815907da00148ab8094a10b01fc26484f51d8e3af42798ec120223aac27788b70bfa402436687db0fbe3b2430d89af105e138c84250118dea1b344c488b920211bd63ef91770c363b22242c6f5090a456403f517b8472008a8acc1a7115e22ec04b80411d7a44064a68ec28a27128c3988360890b121403f44cb9256271a242cec5116a3d5c45b85fd02be3afc2658601090a1b34266859e890b132c30084851d563b1445a8f57115e253c45d88b7201222e437a86e102be3afc0f68d451a921f7c3ee87e51d9245c48a3861b05f61674760851322021aa44ad89c11046152c2e944cb9d8a22d47ab88b70bfa057c75f84cb0d9a133483c514d82ea45427a6c60f1d91132e7a684851d563b144578f27117622dc80486f502be3afc03c81ed1a8e)))) (q (q (ReplayFast.packedGroup 6 0x47ae015815f1cfa01ec45988c91eda147409884b901ce36e432280cf1fa63a5a8f4c0971d8613d43388ec6a3cb13cc8f251e781a2039a8f2c1b3012d478e76382ff05a23aaa8f0d1b9012d477e273880b0a4a170a8eec09b098e13d427981591d8e3b0472e91db8d623d1a8ecc15f1cfa069c0d4904f1cb9475e27784f509ca1ac476351d587ba05326a4c15f1cfa198404b81a7035235228c2c1a922fb060472e4f698d7a3d1a0afc3791ed2057c27591311b71450e302859aa26300cc05e808c9ed336e48988e1f016e450c09e8e431bf23da48be51319b72450c09e8e430a3a0de48988529230a019457851859b72057c761914306f237e409e8ebd009a390c75f85290a3a050c5dc9185006e0b8c0358eab044608846028bfb0c1e0cbc764873318114616721802b1d2e0e345ef82471f7b01f47de916ca26336e48a1813d1c86050c7619185053a44c28c2cebd1b72450c09e8e4302be3b0c28e812b1bf200ac1bc8d471a96461472e80d101ce01f48e8c8cb1169461602684e70b12461440d820f038a071c2de8f1d1e66471633a84c2a30b1624273813d0022037403582230b7a1704405852ca2bb232446c51439b723b0c6a38d4b2286387c05b806f055e0a747fe917ca28736e48c28df91b723b0c01591c5054e01f445a8f57115e3c9c157837922ba00d48e88ebf236e033c06b8e5d0af6268476091431d7a130434785170b3a15a42b58b7ca3a336e48ae80351bf2057c76180711d5600ac8e282a700fa22bc45d88b711e20abc14383791a8e352c2738ebd096247442928523071e1acc08180d701aa39748ea84bf09ca160c2a051d589f213dc7638ec105fe472a8e8c15f09ce3a5c1bc810706ea0e3c124880b000e19842e1515d9bf236e4761802b238a01f445a8f57053a0abc1bc8e431d7a44c475f851f1cc614a47608b7109ee15bc260868f181544c66fc802b00fa22cc46488af1e4e0de46a38d4b22ba474472e91311035474606891d0a2bb37e4015807d116623244578f2706f2351c6a580cf23a239742c480db077e0ffc8ae816ea3a3057c28e84e71bf200ac1bc91b101ce3b042b5856f1fd2186461188051e85473e1218636a38b36e48e28035239d47166dc91851b723b0c0388eab1bf2474474b8e43005601f445a8f5711663db41bc806d238a3afc28f916d1cc614a47608b71177215ac2b78247180a302c5ef861b21f71e2487d51c5802a00446fc815f005601f44598f6d119222bc79388bb06f23af428e84b923aa39742c4881b034e071c76084f31eaa026c27c91c4a3ab14746fc802b06f203448d880eb01ce3b04123856b0c322eea8e9c1b9137d474601b91cfa30a01b2038c0c300e13d3601b8f4ca39b0f841594f6983863da472e51cb89e606e404d425381ae040c1298022a393040c3ca8104a38f1f3c20351c585fe3b1a8e1c1cf09fe41328e0c0b7237f011c805c501201546f630e85c0a06b140481a51bb81ae3f4a8dcd1a711791ace35a86b30ed546de0818105236b1e541c751b38f260e528d8c0d11341093e28884b7049e041a8d7c8b912a946b6841876b0d6a13928d5c67f0eca15028d4c593080a05c28afc6b109f21ca48af46618b0616247608e5d09e6198287dc3df0f6d04363589134820f04340088106a1d716443b547f989ce1b7c40587f9210643ec3b54d499ef23972330c1b9012d0de60af82dd1b723af402686611c3e0de46a2d1011d8d19866fc8ebd1b7201346a380b709f6424426084bf03862e4472e80351ed2390a1bcd1a905ea057c6dc8df9005601f44578f271d7a0b5c74b88b31eda013446488bb116e23c480481ed1a8a35241bc84f51d7e198410a80c3013602648d58eaa8cc337e4015807d115e3c9c75e83791d7e13d48d482f502be36e416b8e971166013446488bb116e23c480481ed1a8a35248d68eab013602640038005008a010c330828700d601bc01a812b21d546b6168815ea35336e475e804d2352387c27d9190a353057c6dc8df9005601f44578f271d7a0b5c74b88b31eda013446488bb116e23c480481ed1a8a35241bc84f51d7e46a410a80c31d560bfc04d80992357001c002804500861984143806d006a390c8b6851f048e03aa330c3350662092438f8447078619828d4cdf9005601f44578f271d7a0de475f84f502be36e445988c911760b4475582ff013200148d4812b027a43ae8758e42a35336e475e804d00d200d4721851d0a522c928d3d0ff00f944f689e8066a34b1ffc3b551a389ce468640286dea33f210444f519d8ae6160c4aa84f11d814656457807ca32302ac10280ae9f67118c3ea884092f719447d943a192f60e828b8c2f5066945be054804f077d45663ed85a0a28f251446580eaa10b15ec0ae4f298aea167278ec1431e513bfe29e81289cc715d48ca46f5917201f21bcc4b102be062c0bd8e431cba03444d08378890b1e3440a43799d82160c27b8f5482bf057c6fc86f506f213bc731815f1bf23bfc2428ebf06f213242638ec509ea13cc7638ebd1d823c740d381c71cba0b3c16a8eab1d2e00c432288d51c863dc401c9147210a260a46ac8d520c9451e8c88ec91d86408e41790229e3b0de42798ec11d7a13d4763815f1bf23bfc2428ebf09de132476282cf1d56451c16a8e970062191478e86cb1c86260c01c90859eda45bc6dc4f4d854e) (q (ReplayFast.packedGroup 6 0x3b0c043894d0cea2dc4763814905fe0e941928bc89f47390c20184c909d23afc28f84eb1d8a36e4017815f1cfa3e8c7608f2912c23db48b6864522cd3e8e20180bf09a200cc0af8ebd009a18ce25f853d1ffd132670f815f1cfa3af42648ec109e606cc8588eab1b720134721802f1d86253476382ff013622f44a08fa3097249348c08ec48993387c75e90b11d563f2c72e8db9009a12c420180331c86057c2c784f709ca130425f86330a7214f428e8fff1d86253476382ff099214a404282bf179113262c784031a8e352c0c1924b0bc213227e5c15f1cfa06a472180d11b72013401791ef1d8623144a688bb1e4e3b1c7e5925b85fe026a891d12301d946068c08402a4b344e40115257854e09a25c8c4fb009a13045c884bea20301348804f4989ea3d2292ac4e903060232929d22f03f949461e487aaa49f23dc149524d85ba100a925c5c10b7a1e343e5876aa493034490452478faa118c41d52458b1207a4921c46102e149064ac87ea8a57141c295523f80ae19fc25e523d9eae133a8eecf2923ca46ee4618966a1630b3c20146c18d821392856c0b1172123060d484f501361be44c888c0a1530b3c0654df9a16201a2264c2c302dd100e6dc91dd006a100c70f8ebd09f637e48548029008e057c73e8d471a96132475f807d116a23a47ab84bf215a3b0c4d891bb015e438c29e923b9d8248e628b8f28a15b37e42648ebf215200a40af8e7d00fa42b445a519d9cba42d62bd8f418a2e42d2264d1dd0806387c75e84fb096237e4854802902be39f403e88b3116a3db447484c91cba035c2c4818102da3d540d38ec50c8a47ea264c4031c3e36e40238ebd09f637e47a08eab097e14cc854802902be39f403e88b7115e253c2fe88b9096201cc761894d1d8e48b47628f550ae6160c8ce8ec10992182c0d585d4a45b191479a51dd9bf242a401491dd0806387c75e84fb096242a41228f41245a16247aa82f2a463077c82e5223877e0504870520f824a151279ac6a71e693d062018e1f1b72011c7a051bb8806387c6dc80471a8e352c0e981d7241e443c891c12b00d9443e14e910e9e0315ec90486071e4e3c02854cdb91d2e3af485491bb224542a66fc8e43004e47742018e1f1d7a13ec89184b10b1242a46dc8e97006e100c70f8047246201b40958ebd1bf201ec45988c9116e17f47988eab004e3b0c4a68ec70e3a1a9c365863924463f4a918cdb924623a5a891cdf9224648d645a807ea247448c75f815f1cfa42b63088e5d0af63d5c85651239bf2057c73e8e5d005601f445a88e9246a04ac8918ec10356182c0fc51238806387c75e84fb0962448c76292378b063d5291ac4031c3e36e40238e97006e01b4918c2a71d85448e6fc8d4b1a8e100c70f8db91d2e3af427d922d22463aac72e802b00fa22dc80488af008e130401b80731d86253415389b10cea3b1c036871d0d4e04e41df92311d8215fc919c4f1122d48c60af8e7d0806387c6dc804703be02bc17a8467066e4164917c47d1d9148760678fd2a247011c05c9123243948b66fc815f1cfa3974721922b81a24886013922100f548a61ee8390919f039c4678966a44f12dc543522582c60b22911c01d019e09a41ba80e4a44322cc46491ee86430c8419183bea43f148c359521d808e02e480050e3862e438a90dc54f03f107760ee921983be0efa891c0a90156050409c846522453cc601b804701723cc290bc50d0a853ca63038f28a3bb37e475f815f1cfa01f445a8f5711d222cc46486111c861464098859d03f215cc2bd81a723ba39727a0c0b91e81485600280e6a4270604908c0d702e1483e0af8e7d034e07640fc86071d814836067800b02160dd4126425784ae008a905c92b0e9548260d592078afe0562027c04f00a20efa901c3ff02e541de0eb9076a1533d54762466189f612c47aa44039bf200ac6dc8df902be39f43308ebf011e351c6a5807d116622d47b689531eae184475e804d0a2e398c25c859d0b463b0431c85730af61f6c27b8ec31cba12fc26092030a6614e429e866f0cea00d406b920724020efc09581db0ae23de40b987a901ee03d420190a8a40301a4900806ca40f00d4902c14100d201b415480c8a40737e43308ebf02be39f403e88b51eae23a445988c90c22390c28c81310b3a07e42b981a723b9480615680c8a3ff050488d51dd82be39f475f81a523ba390a8fec01904d147e645688f50525478e38986850e2d47760b69185819e428628c90a0a2fb008c2c480d702e2206c23091df09623d548d4824309ee1dac0f485230a76143a330d18509ce3af42588df9005601f445788bb1e4e1984721917d23f2010400291e323b947ee25c91d78aba15940fc46618056057c73e807d1166232445788bb09ce12c48f780051b72198402691e323ae02628fcc4e7096219848eb8096821b12c408651e39d8625348f151f7836607e28fac1b30c1647ce8f281f923e323a445f51859d7a37e476291851b720014020802b02be39f403e88af116622d476188bb11923db4474894d1d8e13d48f78e43006a45f404d82ff1d560ab4036812b03f20b2c74b86450aba12e28bec15f1cfa06a48be91d8a3df14748505151830245428f5c03700d201b414f80c8a30b47ac721802b02be39f403e88af11763b0c6dc804d129a3b1c27a8097230a35228f6c057077d) (ReplayFast.packedGroup 6 0x35408152a58b7e16142964df5995237d2951c6a11ae14a7e44c87a3045a126c2518491094208ac26d82f3222e020c25e929f2543137c1d88059202d4a7e15883bf254246dc94f52a181aa4a7e35085831ab216246d3529ba53222643d1849b094616142c184e309be4a7c2a383b1024e048484182430c6e008c132929aa53f16142c184db253b150409384c0a537020c179529989c6136c43e88930e194a5e11684a1172616242c3849b249a1e946528ca3252e420c3dc86711a9d4a5e3d28ca519464a5633687b897632ec45cf840f17414a3e2c485831e4b39a46acce2b1c9a3bac687c0d11953472c79289a0994b412c76f83712105328e385870511312e4e11684e309b6169c400888910ee2234386928f13372e4c4cd8ca30aaa153c6544ca3994a1584656499b8ace266c2ad8ca29a0334046ac91b11a1d4a4e26f801d0032004c094827aa523446c036528f8f4a16142c185410762420c33b853ea08b161c2c484d509be136c18f8315251a4594837904b00264112946c22d249a4232945c51924f54a2638e86cca50f25ac45a52858056147c941c0d124f64a062b580e6a4ff44fc0ac527d806602f4034527b80f649e67ac859c8b8b013425f45bf8b7e13542e2527782460464034527591d207e2939c58f038e17da938d11b00d549be3f385a0a4db15ec832526b8a32398a934c9630b4124c64988966893b04f401a848d092e12748db911b01aa44f21c1c1410706040a89ec0c32279462e019918b2125499e06b926587f605c2931c2810cfd3dde3e485df1eed1f362ef8f770ec20aaa13dc023202e09ec1df47cb8f961f34272526187d6053292fc20b014207a292ec45310454966026894ca4a713a40c785bca49f228444f87831729493622b90d4a47b014c27d80aaa4771efc41147798ef20f342088fb8a41b1c0c41f51e9888e120a8ecc74d0eb614b221dc43b1fdd101e0b18406a0ff15d483f491980ea06e42bf8919012d46a62c184fd09c940d6014807c862b0c2435e8501206a0c542728019038646768b2904aa303493c4dc4f4782ee3d1a8b3c5bd0b8a15cc3ed9155922e25fc366490f91f2243a880d2431ef142c640288a2a06f1eac7cf8480a063185c2894fcb8b1e3e8e0be8f789ef716240b84f47838e08aa289c4fd0a253c8e2678f570b353c060ba8f7a9d8f1e8434d4ec59cc615d491e4ec3900a18742e084e30dbd3b062fe86ca9d7f06a404b48f391e6262275ec8050b753aae791807c923715ec48d4e97839e0c5273ec3350136397645d89008c6312c4318862f0046130c26084f71fe938960a090369c3f185c2e04db98cea0efa6a5c4f70981352600b806c9a8f163c0f44d458c7240c248cc8c312a9132626d80a31ef1100e3c984c882bf455448c408782be100c04380391a8e3af46dc80b1172123063e790d48d831a9c460922c8b1b163436048c18bfa24622cbc91d1359057e201815f1cfa165c2748ebf118222f4835923b1a8a230445e89411b72100c2cb84eb1d8a13a475f84d509a6021c01c8d471a96352472e80d71ef205c423081d51c3e050488d83bf0a2e008c70082391d2d387e20180391a8e352c08281030a22380474b8385223645ec1df4e018062191425c4d49918222f483584030b2e13a475f815f216a39f26a2c8c1117a41ac04384030b2e13a475f815f1cfa05f48ce48c18806165c6dc80870072230472e817d01ae3af4269804d0046135489c48c18b2e36e40438e1f118213446a28ebd009a3e8a6a2c4030b2e13a475f857b010e387c460815f1cfa00140ac8f2712ba3d024b5cf571e8123060af8e7d0352351472e45979c3e36e44b58ebf010e230472e8e011a9222f4835815f1cfa165c2668f408b2f25047f080750806246c16a82dd1d2e3b1401886450d9e165c25c4e0189ea13cc7638ebd1d8212c47b44d499a8a100c01c817d011a02fc75580d71a8e352c04d809705fe01047638ebd09f21af48d484b11e8e008c27282430b221dac8e482ab097d3516201817d02be39f40d381b31ef2163c760496b9b72100c04380391c3e230472e817d011a02fc75580d702be162440d817108c235144b588bf11d235240f483a902320b548db4d49810e47646a58ec31d7a13dc7124d4589ea3b1c8808ebc92d71624201817d01ae00e46a480411d7a12c492c48c182be39f44608ec10afe25ac75f8e0102be39f44608ec112d63afc8f280050a2e3c024b5c15f1cfa06a44608ec10afe13cc6a288bd117e235c4b589a1000a182c8fa85590ba9351620180871ed602fc755815f1cfa230476091e52396010417f8d451d79230675e88c11d7e15ec0af8e7d0352013427b8f4112ba22ec7938159000a3e8e8f484c09c0322f48358f409183100c0438f6b017e3aac2c1815f1cfa06a46a38d4b1d7a12c402684f709ca1a9470085250a461acc8098ec51d8e1c7417f9183118138063528403010e06542c185bd0b86185c76187db0da63b244728ec50e423802761c15f1cfa180430b92529c8712e4288920c8993098c1c740878806351c6dc8033010e02c45c88ebc810f390c201815f1cfa387c26484d109d23afc28f80871d8213cc0d98f290c0e15d48ee895d0082253c75e85d50a6612fa043cfa31d56390c20184c909d23afc28f84d11c3e36e4019815f1cfa3af402684c1097e14a429e81311ffe))) (q (ReplayFast.packedGroup 6 0x940638b9319ed017601582b6804b136c26f84d509c616242c380610322062c0c783151e323e3c18582f3004a09945cc825d063208c402e872d0c9a420c03792a10ce24a5202ec4db09be135427185890b0e01840c8818b031e0c5478c8feb1f1e0c2c179802504ca2e6411883190b0a160c26f84db0cb21d9c31790192532017402a84c504b70484011405d8a7e2e5a012cf191f1e0c2c030818f0322138c7f582f30b56062c5ca84db09be13542c48587062a017412d8269001e009467491cf0cee33de2c485830ae64a8a674c2f5031e062c2d585890b06420c67b8ca319d201f44578f2719f6160c2c483b10b0a136c6808541098933de1d185850b12160c3dc83b10a823fcc3388cf69fe7136c2628cf7856e33a66758ce919ea343c67342b780fa22bc7938d0119ed096e18583190b0a160c27184db04b63fcc84183b107464a8415b86710a8212f27f9c30b063219348e78ff31945017678c8f8f061601840c7819105e616ac0c58b95172601747cd4feb86e2090c8414f9b847600dc1344b959f360e441ef900c972700dc2c2858909be136c0268fd3202e037c0908b932105017615384db09be135427185890b0e01840c8818b031e0c5401b8f19173216a47c785ab00ba473c5ca8ca280bb16142c184df21063ed41d890170a8e0174118929913353e3e3858ca49e3316242c38061032216ac87c90d5249a227c44e83a50e5a1ee218ac31f23220c54007801900a6011c028904b06de43e486a8f190e2e0e94395872d1f1e0bcc34082b704d21d441c840618b0e162426d8061063e1c2c7f59045251a2014948916524a232927f5c0610b0a162426f849b10120b4c16c8233045a16fc05b809f03923fac3ca8525087e037c01f82c100453fae18f870b194a0dbc7a2d0831b8a138c26d872d0cda1c425bbc6770989252646d88b500f91c2e27184db02031e943d1871680c304042c1858916ee3fac4a480611732200492885bf0e164a443ca8787046610fc80688a3069e41bc825872d05aa3d12030c5830b122ddc08089491fd61354009825b2526412c0f5831906160ec41de82b3056244c4030823309360bcc40292910c96494484149499fd6137c8b28461083e0b0416982cd03d608cc1dc8123023e0ac4030802282032ddc2c4858309be04044a48461058226bc0f5494982022ddc5cc8801129216fa5ccc5890b06137c78181eb077a048c08f8ca50576008a4a4cb770202169c38585890b061e1c44e883103d604945cb470b8b12160c26a84df0422126c24884a3011a07ac1de8123023e008c11d82bb05e6329492892908203004c5bb858902020b34185919c82032ddc2c1858900264a4c0f581250202126c40482330b7e16146e789490a5904060808b9916ee160c2c48013252607ac09283bd0762138c8b2904b0e16473c84188010b7e25263c38b9682032ddc2c1858900264a4c0f583bd07623fac27184db04ca4944841862f12921cb4325871106160af408082f3010608cc94ad2990d41040624d8809087e16fc08083929293160c5bb858900264a4c0f583bd0762494484184db024a2e4c31c9295100a0b742df8511004a252294ac265029d2e662c18b770b12004c94981eb077a0ec427184db1732099492890830c5e1c34395872d029d494640087910b7d2e665bb85830b12004c94981eb024a0ef41d884e309aa136c5cc87131d860c2c94a85a710124944119888913354a5627184db0e1a160c2c48feb0b7e22643c3929521054a4e232846120952e6639685830b122ddc7f58b99093620242df889d195b1e1c3dc4b9b8f7e48ec3f6895913812e66398872b24a208cc4498b97973632b45cb8569173132b62b7856b19592e6e2a885570ab22e6a928c08305e600dc0634f03876e11946524cbb865209b465d4dcf806a00e40634b938cee3c0a5bbcb930b7e49443c38b770e5a16242c18eeb1cd230740dc8e2a9b67103c6124c1d975e2ea42b68b64976306e45d84b77972616fc928879125221e543c387550e9a08b42c48587093649342518491094216142c1889925261c2c825906f003a006411d823f222e0efc15881290a7e19c460e8b771b9d30766148bbd17d2091c6d94b7796ee1b2461a856f16fd2dde60e856b16ed4a4e5c985bf24a21e443c385250d32138c26d871105ea4a3a948c4e309aa1cac36f5251972608b42c48587093649342518491094208ac949872b05ba0b5c94f8ca506324a426ffc77524a137d645589ba9bbf269c4ca4dd7977615b45b34dd19bbe37446eb80d11be9252625c8949117201f46ff5291818e1cac94f84d509c61b7c2df85852522192c84183730a5a00d48db5291818e16141599290a547397c6fe8e451d9a474c71052918a5a197401a876725214a7e27184db252f1e943d1870ca5272e4c116849b094608ac2c2858309c6135426f84db252e4a4c39688810e2e0c6495292a3226200d4179823b2552008c7e9810300920db494f52a9802e0dcc06a90190a8213146ae52a38946128424d84db018e0b5401c91b7002e0dcc06a84c1253f357480c529b80aa1302949c22d252e4a645c985bf09221284115858509c6136c44c87110f460bd418c929b25264a7c951863721060dcc1b6852d254f00f408152a3845a4a6427184db0e220bd4250849111321e8c94f826504c6097495183bf254a) (q (ReplayFast.packedGroup 6 0x94396864d04c90096012805d1012200409b80610b56046c04141378b12160c8b28f031f1e0c7c18a4083810608ba08dc05d00b2009427184db10ee223494f871306f23712041c5850b12371409e813b00b6037c633406180ba2024400808300c2201417940838b12138c26d830b0e623e3c87c871280c301744008809004a0b548c7805d0b56445c40085a700b200942c2858309b6018409b813f00720aac0858017010633a43d2929f098a1cb46ae40838e163d12030d11700ba202401285870b12018486a83b521d1018602e91171002016403087a5210619b46e240618b061624012805d10023e3c18f831d062a16ac15d806105aa201488b805909c6136c1289083239e053c396870d10ee08bc041811b19d20f9c3504315823207aa128c3bd0756052a02ec0250b0a1354128805d0cee08847b9852d09aa017412885a9004a19dc110808d00c216242c389b705aa0b646808013209633dc88b831905621e4418a8dc48cef018402e9117114612f63968dc480bb26dc128805900c20094271805d0936228c44e900d0e561cb43d188310e0612f433b9083239e0b4c0a746778b0a162426f852505a60b0433b813b1e3a446c06f828500c6008a33bc03f0236052a25ec5a9087e1e547c7405d936e09440308cf700b200942c385891a02017424884bd0e560b5c33b929f0f2232947f5831906f233a408d9003007d12f6012806119ee16242c38d0100ba136c106908d0922094402c858520de0bd418c8ca3097a4a7c801852d0f221a6494744bd8e5a01842c485871a0233dc8378ca3004a0174106849104a201648378319097a04f48ec8f1c897b136c2c18f33097a41bc18c8589172a35748014b95a0de0bd48468d591b4d26de012806107c6228c39681431b8925a671181b91cc109462df818f04a1046e26f81178236045c0114265a53e420a128cc7300c200942c385890b7e33dc680821700bb228c806872b20dd01663aa836f0ece01645cc8f8f063e0bd401285890b0615cc1288265222e49644b489b700ba06e467789bf1a09017602e8ce6936f017467a496980ba33aa132cce31996333c6878ccc84a304f466d40598eaa0dbc7c7831f06160ebc1d183b106da0dcc030802509be19dc4db82651eea0ac4396825100b219c434c42658b0a09944b449b787460ec41b68025136e3e6c6cf803d029526de33b875506de3e3c18580250b0a336c4b4d117027a2e5417943158e5a1a8a030c0250b0a16242c184df09b61e841f580611fd60c540c5813d026e1ee4155872d12d216fc07d80f10046373c4db919900b126de271831f136e32941b783be9b9f138c26d867306321c424b4c72d0f42138c26d888910e225a4389870d06320c2c18e8ce90ce207ac9508dcf045d33a618c831d077d31ce0c88c69901216fa5ccc65905ae197218ac0610b0a0c545cac191101214b42df431580c200941f587b90f423fac26f8315031e445c0a58f810762046408d9083004619b494c8083045d0c561f587b90e5a16142c182ab0f42138c26d83150d0e1c4425e830b17320c7c5ca90829733193432582f2972b1cb427184db0d0e1c4417a85890b0601745cc8ce6862b0e44271831521060dcc1b783b11f1e052c185826505e619de4029290862b19b48e740618b0e16242c184e309aa137c26d88010f0e1eb42df81910316063c18a857300c10de618c831d1e390996633805f1f3501866748e08804b00943a884db09be135427185890b0e01840c8818b031e0c542d585850b0619dc1bc832704ca01845ca837900fe22dc804802509b6137c26a84e30b12161c0c8818b031e0c542d585a90b0615cc17a8c731ba24034651846b066e1c646348f249ba31eb46744c7380c206441bc83270cee063c1794c698caa1a6c12c879684cb41bc87c90d504ca340438b83b50766031c3d686810a8217125cac3790cee009426d84df09aa138c2c4858700c206440c5818f062a16ac2c18e09064e1eb4680906f05ea2e546ea4c6789be44ca1bcc677004a136c26f84d509c616242c380610322062c0c783150b56160c2b98ddd1ba21eb43c48de309461cc444f90f91bf6384c6ec82cb031e16ac1bc8def0c8a319a1bcc19106f1319e1bb8c6718d210346394dfb831616242c1857319d137c679388bb09e645026f1cdf31c3a390475891d31cb5374633b84db09be135427185890b0e01840c8818b031e0c542d585831ba1377633b802509b6137c26a84e30b12161c03081910316063c18a85ab0b061e146e8ccf71a0241bc17a8dd11c3a3ac415b8e5a9a0343e4926889c99ef128c39888a28cef009426d84df09aa138c2c4858700c206440c5818f062a16ac39592910f261e1432886571146086c1038676810306e40404677831e062c0c885890b0615cc33b8ce99c563bac72691d31cd119de6ea8df11bc637747088dfb03720ddc5824265880e4934118402589b6137c26a84e30b12161c03081910316063c18a85a91e323e3c13280250b5616a40c5818f04ca0bd433b8dd51733160c2c48b959c0e37846878dd88cef4a4433b8e2b0c9633ec8414677a522162433b8d132106192c7344b938c96420a33bd29105ea0adc2c18d692106192c6ac42b7a39632a445e8003234d09963d387a11335009678c8f8f061601840c7819109c60bcc26d84df09aa16242c3818b062a) (ReplayFast.packedGroup 6 0xac03e88b7125e23c41b14397882a346c6648d571a51020666c8cc705a2021c20a86c3198a00ac03a808f06d60da41b282d700fa22dc45788f1125e22940208363010235321b1c3970e920e6c3a2836706d20d949828419082634b423d824923021fa2040c081006a26c41b1818b027a01b48db828701ae0924686436389620d8c6618d0b0302035c8be4cc785a2021c20a8cc5005601d41b58369198e346469f807d116e22bc49788a5260a01046938d5519c2355e258808f06c6380c0404d438b122e5266bc11903d1105603f88af1be210546b38cc52636357a20ac36b06ce01fc4578f2702ba15cc0ab81a71be222dc4978fc3198a0d946a18d5519ae355c2738619246a340c09e818b045a170423587db082948d61b5836700fe22bc793815d0ae622dc4978365246a14442dd87db08313f0e1b583671a3e06a403f8fc302ad4c6e27b84b1246d4c662c4817b0b814c5e1078f9481030204681523580560dac1b2909ba13601fa040c0811c470b4469b48dba362236c91a4081998a357c27384b100560dac1b38365010213bc26d84f709f2359c6bf914505fe22f404d91cb034e06cc6888d1f02f640bc043807d116e22cc49788c90832388c0754081998a357c01592371ace3d542b985890102344298ac47d066d4c4e22c8324a61f2044981530d8e3a1be2984c5750ba94a1e0d38172a4074a1c03f4cc5a61233640478363261a331468880d71a9a12c40268d6f1362380c68f807f116a3d5c9768f411ace15cc27b84c1097e19d429e83bf03b6480a701c0351e0205d409e908d00da07140e0803501ae008c1398e03261e07a2984d3091a054c46288914c8a77047429d9070a61f00d406b912d027a05d4061806d02060f6c12982b2a61b01fc7e1930ca29b00d409e914ca61b0dac1b390849f533ea4386448d838a1234117530b806e01a2784c62f0d123c22984c02b06d60d9403d851f21353ef60158fbca137426c459504f8302413a982c36706ca4c12983c8871fbd4c1623b8412a60716240c285c2a603181c2ba927aa5ff001447288c701cd4bf645992fb9eda4be628e8e00a5ef119494c4f6385fe3d8a1f5c3eb0f6d446601a9118a5eb011c019808d2316134495090509953034417f8ca8a5e713dc27252f1a542424a977c16d09b602a20afc4f102bd4bb628b8e62a5d703bc011508fa2f6423a496c4b312594ba627481950072035c2c490bb020a170c3c783dd05aa0e3a3d9c7870f653d6e35e872f1eb54b462f3883c9e03163c78051658af6343a0b4c16922c948ce283853ea3e715d49195033808e02e48194715836647ca265c44f0f8e0fbc26588228e1f1c5426e870e83cf4b440f38dfea5cf035c0b5517b8962015c8bd52e58f8a1fb2971c7770f8a1b243f552e18efe0dfa96fc79501fa48a296ec2710dd2263a96dc3d30f554ae622792b883d704940f552d992423e1296bc3cb0eea219c81b52d58ede1eaa969c77b06fd14c634b8530a5a31dd41be52cf87b24b363c7838ea59722241f28f42a59303d40cd52c782320782962c467107d4b0e3df8824a27b072c0e8913c9ba300ac6e84f1f9e3e0932960c61904594afe40485c0a57b1f1c41252bb87b61e4c12f8392a5731f1c2e68824a5671e249594097812e056295bc043008a23b295ac3df07214ace1ef87b8a5630f7c3c4838ea55f10e42e15043a08622d204bc4c7012d4ab647b828e923f3db448f52ab896212cc39852a993c2008a952c8711e853f961f2887d1fc94a8e0e1817720ea023400b84d101514a86232806900d649dc6fc814104ea0efa94cc06b24ee443a94ac3391ebe01fa948c7870cb54a3e1408324a51b20cc0e885fa92df3d9c298806e9187230c4b75279886212aa72ec09b1cba0cda933c4790fc621b2932c33507960cda8f6c58924c9203e407876aa05f16240c2902ea3a705fc93351c580a6008a8cec67b077d3dc60be8f70a333397419a50138ed6404c25a91a8a323138438b502788f2409a8c7c3e7056145063fa876aa26b0ee4158513387ba0e32884c13103f1389601b8e24a1d304ac10050af808606b404b508d81ae46242c8881b20e347242938104a08b006425784c0a04f1f8c20b500d89d2060c8394095835207f447288e311ae22ec04d8095098e3fce00281589f1f036c0e0816c9f030f6c1c64f759eb201fa327c6570c9e1daa7a2c3c907013c961b3844d12393c661378f888cef10cc40b43fd8b260ff433b4f038d62139c8d490ef09c93af62bd81589cc3181c2ba8f36994711f46514e238fb642ba709c64500fa22cc708cf6d20e137ee09285409bc7167c6eec6f512cd37467e48e009b9f163c29c80dd0a1d369e0598d59839e42426a5c5830c2e3af2687d27900fd34062738ebc99ef007406d8cf5a52607a2675c0572389339e02a91ec99c701941f38144999f445c6e34ccd93521a0a665cd9f05e532961af84aa994718541004b99921e0e025cac4b122692bce1bb8b6a936f014c27d84be929313e48cc4731823a150a385c247083519de81381708b4f2bec578854d15e50de600791fc862b2bec2af8af484cb0d4c2554251803a09a209fc13115bd04de28e80ea82372dbc5ee80e317f503ee57884b715ed03c62f38469107d020e2a18d4b0a81018607d80f1004501764a4815c80b32004884402589c6016402e880100c2))))) (q (q (q (ReplayFast.packedGroup 6 0x21a9a6c45d107d4d2e01e811aa0271fd44009012a69306ac2bf85d6a68f19ec26253458872041a808c477219640440fb4e1f8b06387a9a1c47d103e21b297ac6a70d9948460be9210a43311dc482856103ed0c860a092f4857f00dc153804700da389409c83211e2e0afc90c5341886e09a299fc41103cd4cf606d8022a6770db41b88268a67309641ed843707194cde01a813901aa0412151c8090c2e16fa14ac2a3052a0efa99ac17f02e14cce47a8290a66304641df52f5870a4a9a92fc11f24bd48960d58904a33b41dc8274db9936236e426050f3a1c6454a808c1a72021423e25f84c11c4a14f48ce432383be0c8c8a9416789f63f4c18f823b22a6047c0b3411b8302413c06b810b03a6075c84740098012046c66f50e189f6438208dc0090f4a1e9c02384c31aa50026004811b1b75405e27f81d921e605ca08dd0170012046c4a385fd244a0b546e38db5216e41ea967c415004548960048dc4a0f736c49168dc8a0a33a8c9168ef4a02f365c004d2cf1da24cc483d92cf20a20a9c01980470236251c2fe80091a72405c69884d9245a424c18f8d8080134cc4967800920a3011c01980b100d241ec1f38d4f20a20ee416a82b2a0a3011c01980b100d241ec1f3905125ea137427f90e305aa029c15983b3047e48940f253319bfa4b3e02384b109f64b3c8288033202d4b3e27d8047098212fc08d89451196251c2fe8deb1c1637cc6778e09216e19d4706922d1bde4b3c7e9853d2462033c4d88d191bb14cbe2bd859c8237046c6778cdb008e00cc996d017251b12c46a7411b82364a346dd52e98402257c2d151558d4e1c748aa52afa17605f42748589255e4ba2995c00b01d54ca608c80db10354a3608d800925194c9e23e860d03f94a4e009904aa17f0dd407640099d5a37f476880b120f64bd48288287054e13bc27f85011d323b34769922d0d4e23cc4bf8009207a42fc949511586ee106a14bc297222947be06d8172a187060c7bfc5890b8523ce0188645245a23cc12542bf8ce63dfa08dd28d2186365c029811b1b8e13ec25f84c10cde0b5415f8db12336370215fc53909f612c4274858309ca0b546d88e01235a065415f924b0bc2454a08dcdc7023636d280ec5fd0d9d046e6e184fb00a6130433184bf216e372408d82d5264d17560d5857f0ba9046e6d584f10d4e1c7416c808708ee40748f781250a821d4c285850705b2370427481830b7a4ba42e182d50c4a051c1ca8da1111e046a8f7c0af05ea47ba993c4f10d4e36c46d2922d207a25fa80ece610fce4072992c0d702fa0412991c0d702fe4a9a990c51f1e514c7e0c1931d8b1205ba982c2d3010d430e94684fb00a6130433a84bf20a2382c982853d24620abc4d88dd925f214740178def097200dc11d8639218601b2918c3bf21c648c2982d0b709f6414470686a71be61c7402984c10cea198c9678e071bde13c4916897f12a21be417a905d207a378483b89b125f2376281ec07720793f0e2c78fc2a5e3191436552d7a4961392967c05309f612fc20a8fd2a57b06142df528da51a4a8e27d8ecea527397c0c18ecaa51b37148288e08a4c3116c2524167863e412c82e81672526079292fc46102ce0792828c047016200cc97890509a7f014c26084bf172234fc01b8deea46b05f497352138c0e39844af89049a8713a46a151ef866e1be44a88900a39f1be44a8897ea35b14746d0518b8b12484a85fd02b217e3b328c0c61322fb11ec0fe42678a3a394212bc26704ad45e60d28fc3034145be0158ddd0b3f15ec2cf50e18f4a1e9c02984c49ab3070c0b7430d8a0e149a154c0bb247a0c441868d5909f6014c15484c1097e01bc3d282ab0ed23c7278dc13d21c11d763d284c4855302e491e8311212213ec8198047055a0aa426084bf0eba049478d516da02e2e42890c4e72359426e27386df09c616ea81ec57f122d3cf62bd85751ccd056e2bf81ab02b5388e02380b9006a3cf2040c37306de05c202ec08105b6426c711805d207943ae35b86dea13743ac71182db207b347c043802b2079410e2c491d286d701f4821841280bb0dac1b3802b19b2470c6b3909b1a2215fc02e509b86d60d94015896d1a06147484d50f18546019a875c02b1abe33648e1807d1ace42b645a8f5725d942363c8852c8b27164c875503da60a410c03e5021838a45ec89b4ffb89fe073c0564ff589fe02ba7e1c0d702e53ebe3c9838e9e8b1d3c3af865c9dff3ff48b74ec78f4e04941df4ec38f4a3b1a701c4e7102206447f44d5b89e244826abc13921c102060408cf89aab04640a4453b824214ea65dc17521191d661e58cba8c631d64318491989e6246269fc0332159235601788d484a700f41294d2d80ee3fea693c32f25ad33de67b81e29a37139c7614d19805e47ba686c71d21e1342e039902083cf0f240f34ce58c364a32670c85925a90e0e01a8382804b18740124cc988ca497a1b4c0551dfd08de1b48236998f00bc8b64cc581664a8a661c44f257931ce3ba8f4496ef13e45bb4b638c3a31ca5b0c0b123152d1e08e9260914b071c8bc474989fe40f2217c42f259d1afe35f91ce88771e3c21d4745823a3efa326c6b90c9910563d38ff487371e147d7408185b602021cbcb61168e21745b14363860a0c1c78e408186c60204672436381020b4404386c3198a0b5c6ad804d072e) (q (ReplayFast.packedGroup 6 0x46c6e38009023600ac03e88b70bfa059c79a92ef1b91059e08d92ef0c8a046c6d880090056046c03e88b72012059c03c80cd1b76372491e871d05a60bd4151d0cb010d059e6d5811b801200ac03c80470236059c15183231af235f47529035116e22bc45988b52012253c7b688e909724e94288851d0a2e3b447798ef91c9e3b9427d84c1097e26c433a9011201e454c04390e3032e4cda191c02b00fa22dc45985fd1eda3cd425c851d064639449ab90b71c990c8e015807d116a23a44598f6d008e0c8c015831f1e2e069c8fd50519d46496474c4323805601f44598f6d0972145c28888b70bfa3cd445a88e92012011c9c78ed320a2361477389b1201e021c0cb91fb266e069c87942a39d16429c82e416785464e94004811b02ce0a8c7529035116a3d5c47488b3119200ac84b8e4f0a3a04c468c912701da033c7358377010e0fec85f902f02e60c8c77250bf834e07640fc860b1dd9425e151800900f2046c7528167206a3be445a8f57115e253c7798d7d1af2011c25b89b11da213ec26084bf0cea14cc808915321c614f4776860b09e23ca42ea8ee5233a39aa808c5331afa35e4092907724624042807c035008e11dc84b81a722a60bd487183310272403a84bc477212d40467358eed0c163cb627885d4857f152490d42a38012046c0b3802b0c8a4c5403e88b7116622d42fe9009119223a47ab82a31c7e04c468c9127019e3a6472c90b71d4e1c74808808707f60afc81781731d3e0c8e2b98f40857f069c0ec81f90c163cb2151c009023600d4015807d116e40242fe88af262a1914023807913623a6427d90b7098212fc75386750e3a0a8c09c812500da454c1439170854713ec69a8d31008e438c9188db922a63cb40eb938882cf3a2c3228e7482370024015803702ce0afc191905d00fa22dc45988b50bfa3db44748f35097236046c28ed30a22145c2b2855d04ce3b9c08d8e6d23f608040d5847708fa3bbc04382a31df9417601593948647011c31c83231d120a9c82e8f9b1cfe426615380371fa603bc036505d86463a241538639001200dc023802b1c7214747cd837500fa22cc4649122864718e400482bf02ce00dc023802b00fa22dc804892f064608ec169808708ee41747cd8375237e104c17a83ed059201b427092eaa0bb0a1c153938d06710c8e004802b057e01f445a88e9116e24bc804863900f20c8c153823b1f360dd4169808708ee46fc20982f507da0b2426e909920b90c8e726851d274e3b3a15fc00900563a2c15f807d1afa35e401b8047005622cc45a8f6d11d212e4288851d0a2e15942ae8ed11de6393c77284fb02360a9c735806d027247ec1008db9034e06ac23e91531dda3bec2339058857f00240238e8b1de60a9c31c8037057e393c7cd806d1da203bc7e942bf805601f445988c9026242fa0b3c00902ce429c015807d116622d47b688e90972144428e85170aca157419192591aa6353c9ab8ecb057e3b340fc81a70356413c72f4323806e35d46b88ecf1c9a3b8c191811b1dd639a40d581f882cf059c853ce8924b239fa0b3c4b7001200ac03e88b7125e18e485380791aea35c476793a71c9a0c8c0b353a7805601f445988c90262487407350a7854e0b4c85353a59da242dc77950a7810e11dc18f90bd214e3e6a85fc23b217d4af640492bca11f011c05b815e864713ec0238323211d0a8e0cb82a298d3065c63453a38a224d6c36753a1a33a396a9cfc17b26394e760c585bea37f11dc8df90ca9ab305ec2c48d58a7373934775915b1cd14e669bf80af1b86069c0e1915b1b4942fe31c84b7217e09a29cbceed1c9e456c73553959d1a4e4e7558f34a72341dc8a9538f9a6248b46c053899d4e4e2472c538d8e3a3bd211ec4b5047a008a9c5c36d02114c563228ea2a37f1b2420d516d8e424c52796ceef245a3a822bec6af0afa245a6d3c58902e534fe4de882297230f641df49718d1a1cea0afc0371e5902ce94f90408013002469f80b3198a46fc4b88dc71b76372402984fb1b4e130491e86a70cc60bd46e18da502be1c746da4971801234fc0598047006645b475680091a7e331472f80b300662e4488b91bf05b20b544b84b919af22e4476851bfa37e4bbe6dd8053129a37128dfc009237e34fa46ac57b11a9057e03b857f02bd25c603b8ecb1da63a644b8857b0d8134fe0048e0b25de383469f8de10386365c6fe84fb209934fe3538cef1b2e37f402391c3016e455c27d8d3f1c0e376497c9387127d4bbe6cb8dfd1c12011c4a64cc5a5de33129c4c6a7270f13c481e538581b2149a4d4c6190b0626a29b6c18b26d94e0e27886c0a7030b64043537f89fe073c057516d896245b29bed019045d4bbe00780110166070c0bb92eea6f715ec8b453798a8617fa9bbcf1d221e019a9bac7e70da146fe05991bea6e713ec26090910cea07340e49371a21e3c7403750c58c3620bc80c90c4a6df0c6c18b802301aa0efc14b83851b3d4db68018104a6d705ec2df536983863e529b3d2df07221e3c2df4ffd896213ec91e9091039a3ff413d8281082a1312985c047016e4c2a9b2c037028643c29b1c459094d422601b80b721114d867b786cea6bf1a9c8f9535d88f23a3a974c7e725d14d6e3ed85bea0fb06ac83e9248a6b31e4429353578a3a39129aac89709554d4e0988200a6a31f9c8aa534f9cc2) (ReplayFast.packedGroup 6 0x40d47accf590b452e4e3288b92a6cf136c2e1533587ba4d9a84dc805213520462738810a4d713fc91b5223a77616fa8d5c3ed02e5447e0ec8fc2a12f035c99a503387a60a3a7e2c7e70b4511d623a911e9e7f01ec7ac926a9a5b34b44ae4f31805a0ddc0724f1f823a151271dc37704990aa61bb8f1f00f902e616782a901723f146fe4ddb8a2e376a6abcd572445389635a883a9c47147471d481190223892407c5e10a810aa605c82a91f8a3b3a3fec7fd101d0aa616682a88613184c77042a981723f1416880b9055a01bc79f8e2305523cc4015804720663b4418480ab014e4ee426e84ff02321cdc3128149074a0794164816300fa22dc45985fd1eda46ac84b93ad1c014eee2c4819aa773011c05c80a706c204649dbc3e302910aa618382d105523b429dac52301b20412859c47b2165234e0c588d2a767351c0b853b1886e042289fc51d0a2e395275ec1a9227e3af29d7cf5720f110862108172a75b144489253ab87720e9c0a4427f84f609fc1df53a9900a187484d53a787f605ca9d2c0d702ea05c29d0c02b1bba4e763f1907ea73306ac70b539789c6170a7fcc13d1ff212729cac23f05914e4e307938f8fc6168a9c5c0d702ea040a9c4c58f23a545ae09c916a8eb71d6c293536f806a01ac8ff806ea6cb43ec3db878504d147b622e8712a37f11840f451af8fea227a8d5c7371d4e021c4b78ea8a2e30dcc9c551578f4a1e84350514f830a47b27a1cf430f6e1e1c2e14b9186da2e42185c30b209541a6417830b20d1448e1849152a23b04640a24ffba1223b52760c36f06e20b22755c1c9235532e60ba91be92df1f8489140bb81760c247fd473987661a0a397c6a7235d0d8e3658f6f09710c4e1b186d0860f0b2c1838ea31b8a030c767804d225a00ac8ab4307860e1cbc39c80c324b201c479f82ad223a04ec0a18d4f1aa60efc88d8313229d1ce61838f5b1b750c1e16583068def00140754307860e37247538ef50056461c37b8e50860f00ac18382cd010e4dbc76086a70d863aac39c814f26ca3714365896f130632e47b6856309713aae9b78307005645c4755871b1b9601c48c3812b1ca64be428e8377128a232c0764eab8d4e00ac75586caa2e31a9c8b8536f8d4e0c1c015864522e33aa438d9170a6cb1c6c77b4ec1818601f46e48dcb116e1a9c38d8ec091ab069c46a44cf899e3d5c2d05327809a130a991c66f0d7d4006673853d09893fe67fc9000a6171e8c387529b803a004c08552319e3a01c290ec2bd02dd486e3f08b5aa37f035c89b4e478a2e391a8cec71b0d4e45c63f09014a2471c6c97a50218ec214b2469c5891f1e062c01e85892312035c810430791a60c1c89151578dee3932891cecf0596030c026912d21e700ac03e88b31eda3a8c97c8e4ca193030c01b829f00d6013471050bf8f421e8c4505039838e05e41fd901e91a70c1c6e2436380563aaa189d11d11a50c1e25186c300561cdc165831301860ab481c836300de04f485b861d00b20c1c31787a11f9204f41828f1d25f2341285bc02b1f92425e700851725f239221b1c4a301861cdc15690391a6a34c41b1806ea1130b34043507b8fb6403e40e889e86270b2c18980731b6241ec30e900f1b8224fc8cd507b9b6200ac7e48e011b620c4c6e486a71c263704322802b0a2201f445b85fd0d9e1f6c9ce91ac9dbf3b7c3b54e138056384a807c61b0c3a37246e1935f1b810c4e66f8cdb1b761cdc27c8671201e4a6c189829aa01f1cdc807505d8b2605ca808c4d10bed3e0e09e8f82a01f13e4338894d0d424a6c02b87b1077e0c4e18988310e1d18be35186a10c5e197a7adc4f90ce23d6a7fec053097d3dfe0d593269c77145c71d4e258b1206142e0474987124c8a133c48b106622820b3c1811efd046e1648edf2191002608d8eb50236002401581671d2a099c72086f79f924be2133c0090236059c74a8db5008e34f469c802b22ae3ab47598e7709f642dc25f84c113623adc33a807d0d4e22bc4598f6d1c02145c1338eaf077e3b1c8ce813901aa0da43a441678236002437b81668e933ac49c38e5a82cf39046da802b02ce3ab473b807d1166232490e8d188def046c6da8d3d1a72422401b80471c4a3ab475984fb054e01b409c8db902363acc75690b71d6e1a9c27d84c10cea39dc69e8d39001200ac03c807d115e22d47ab82670dee3ac4794938727423aba37bc4fb1a7a34e49184267805601f445a88e911663db445b85fd115e3acc75690b71d6e1a9c27d84c10cea34f469c84b70a2e1b2c757871b233a3ae472d938723f63ac40d3874920b1046e1338dc704ce002408d92ef00563aac83d411b84ce4bbc00482670056046c9c98dc882370024133811b00563ff46e486a70e3a36ec6e28da100a613ec260866300fa4e6445b82f50bfa40244c8833725121be437b846b0fb613c440e884b1b86372c30d889f0d1622727fec63904ce00f46dd8cdb19be12c402984fb097e3ff420a903a9ffb099c6dd80530962371408d937f007a08ec9b742678012099c08d80b7238645dc7689091034e070c9cb4323a70e4652133c11b0012011c015807d116e22cc2fe8f6d064612e479a851d22ae4d5c726925904cd0c8e015807d115e02dc8e1864502ce3a8474c90512122070c9c44167816e470c023803726ca4c2c847813b1aea35c47fe8ece8237))) (q (ReplayFast.packedGroup 6 0x83424e8f7909be09dc139828306aa1a6c6df4cd581ea0f741b6814d223602e413b81e909be3de24dec3d31379052e1ee845702960b2c252414b99aa052c09e82d51b2d335666a83ed08d60dd4015836a98372e442d3c7a70f42169a5d9cbb3183630442e88c26983717342e58c1a97672ea45d385c9176533560a5813d01de03e422b8cd5172245ec6db405180a2029a0a5c3dd07221d341b684570442098412c927102954bae3f3851f1819095e12b8fae84ef03e4975427384ee09ca9fec2750142500a89ac3e719c6019489a52ff827a4ff284ac06f0d524254a0651af835237c48d751f5809a12fc29e940b1b7144260d991f525fe44228dcc02b23724792a24c1b324b5511e49094208fe309643f8544595f6158c578427384e6008aa21c7710f5526f6375884d08a61eac4de8826980f301c2b18c2aa8831f4441c543f9eda3802a1ec27506493d4e2808f52a1b7424486d80a8a877245423481e303d243bc08f81708eeb1dd46ff9241a4822692a1cc3e50f7150de3a7875f0cbd50d608c85e703c939c60d981a91ce15096a1287aaa8671a3c7da54318dc23c327c6c3cf0eea3e3225dc415004612ec09385448e4f1bac4118727132e2712a17c2471d4550b61d983a5056141360e1904ca80b413c8c58181280a46fa8bfcdf122fd50ae0d58f9900fd50a622d84a6a84f069c9d353018a3e4c02a12cddf0e4d1fc61ed92cc8fdf1fbc3a187f0a8470db41ed83bea84311347c2541f84b24ac2a0ec2270949506e202811a9f631dd47d88dfea83312047cf8dfea82f0e9c1dc814ca0e702c483953ff809a01b264fc81d193d4f1642893fea37b139c8de5257881e4f128f4c3cd23d1343627a8d0ca4a71864929510181ae44022f1c44f0bc5485e01b9256a2e300d48b849a983a226a2059c4fd01653c6e05b8f1a99c30f4c6704cc982323322090c121242d093e018824ea00b339c802524b89c6492aa0ac7d109c9504e3088d0ea823035c880903a9a871af46a152538b06494aa07c4f300ea245aa06c06f0d5246dc12c81029b7301346dc540b83b60ffc7e15409863e07647fa5407809a057a8a0c64b228102d605a80089c2300c491686451c22260a944c6a725113d6628b807f0c223d6292dc4f524b5433686688bea80b015406d84bf024a206a6e9c7df0fce3b22354c0110d51004e6e982a700264d943514229827a062411454018e12119c41d4e478022005c0354ddb8a3a391a009c019002601aa660c57509e601d43604cbf8a3a376a64cccbf193232fc6604c9f993e326465f9400993f213442a8847193d500e2328324998321846604cbf90ce214465f5401909a211464d4cbf90ba32fa9ffc845109e32428ccc3b10ed215027e4c02b1f9212e204cd19901314ff601a8cbaa213182c8844d19a492034446c88c91a3147762c481810b791bd679491dd12ce000437a51bd900a46f29fdc17722614fe627e87170e2220bc3a053f78012031a80fd179203d4bce2c784b125e54fd645d8f489e1301342608f0900d5465601580730af6245c8ca50ed8d4e1c7487653f3828e2b6a9f8c1c71f2941a627e9068a7df14a457851758c3645d29f6c62709562cfa9f5c60b2449352e2738d4a9feb011c7fa463584fa18d4340452b8f0e14aa9f4c3e50f0a22543db533f90ba4cfa8f4c1ef23d14f9e1be890f052140ee29480d706421d6c9f288ff006e446c81d80fd02720efc14a823904d2008c3c8892ca07714a406b875b27ca23fc8e4892d20751d6e3a6875aa7cb1da43aa852699434f946508c8f10aa32d2650c85310d632829f2c86710ca21346494b45908a2d127e0c31f22bd144e2c185131f8224f29f1c0ab08ca02a28fec03723fa01b22f1c7c707dd176e2f185db09c94f86286812101bd2c863c387b6962f2c8458c832d162d4f7e22e84570fb14f76075856101c94f6e02984fb09813d3e01a8f4ea7b313f44c051c58a5a16ea1b8c37106e612c48e253d782f64d2a9eac6b109ce46a28b8c13d22e1495e1b8836d0ca6495a9e9c0b900113b0635b8ec0a7a3210444c505b8a023c5c82d80aca79f0a9c32c4b3588ee276a596cb2d166a103c5a253cd899a168271dc02d1c75351e019919286170dc41b7830a81030eb41d8836f06e605ac6a38080821b139c086496b916a15ec4b5519386e20dcc2589192a797060c9a553c989620dc41b980352325405e2c79016a78f0f0c7c6c40b1f1a262a9e2c77b25c94efe0a8819ca77b016c0a6534b8b120202967c2dd001147ce08283dd0215450632891209ffb0e9c1d984a8891f014c27d84b11ffa4114967429b8e6e14f429c866f0cea0a6a0ebc1d7017236ea0ebd3bd0172365c166808703ae02e466d805309f6438401593bf00fa3ff426088b7116a14f429c866f0cea17f47ab896f1b961cdc24791411b82145c3088fc4a283185c02c91410621075e05c8dc300e61a9c361802b00fa22dc45785fd270e47cc4b78da51b82372c6e2873703ad46be47181f8968f15c442e82008623228c44f87b110660efa14dc48f0c2e01643b5882b235d075e82781d323160dbc0eb90e10536060402984fb01723ff426085410cea1d4c2918311269618bc5a383df020d4f0e3c9876aa7833ba43038ef0a77f02e46e253bd81720b2c6d08d971b624bf697e807aa77718540fc4311a0ee0efc18880aea773) (q (ReplayFast.packedGroup 6 0x225c25640ef8abe27aa06fc14b01f6037c1ee83b3094a088410b822525be03bc57a414b87ba03ec06f83b3094a0eec3c492b1072208e409e849d1b75051650b8022823713648c840df87ba037c3c7811b11121eda08dc0fb01be051411e819f137a169c22083b718363ebc0a5836d0236143c4219019111a0c541ee814d25be01942b4867e862b4b7c18a4765808e029a393c6eb24b919fe5f892ad184d143e07d80df028a046c11e819f137a4b7c2558221062b2bd42af8af0828b089444784aa823708f40cf89bd01f6308c08d8843289612aa08dc5a7047a067c4de8faf0296306c06f844117ee30dc3e392df0fe203bc1108265111a1c9a06fc1450cfe08f40cf89bd1f5e4b7c06f811b19aa513c61140efa88a2bc206fc14525be052c7d78c1b0b4e110422d823d033e26f41ee84030cfe1df406f80fb0a1e0c54077813d071e0bcc255876d11321ccc15985bf289a046c3f48765174a303c605879b17711fa65d48c2317761e6c61347658b323b8a08dc11b18190c5611e819f137a4b7c33f85a707ba05241108314823730942af8c3481df4b7c1db825501de013408d450f847a067c4de92df0b4e0f740a68f11062b124418a411b8716095496f83b706da1d94164811b09c6143a3b2c45b0e623c7c28585fb09ba40a20a2c67f07ba100c11e819f137a037c2d3845b076e3ebc1b687892562095412c87b72032224c959814d028a1d9478f8bb31d991d9622d85f90e621d942858ccd0d390516258804d02891df65e48b9d178a2f645eb8bcf179a1df43e285cd10921664961855f13822f544ac87e90d922f4c44990fa8cff0f74201823d033e26f42d3845b0882306c7d780fb02964b7c11293550956210c44a8db7132e2f245ce8bd917aa2f3c5e9877d138a2ed496d89a31fae4b0c91d85c70ba21b843738bcb17a20aac3b286a30cfd271612c942d00ca2ba24cbc3dd25be100c60392df088236dc3bb8997185e2fd45d68c330f362ef412c942d00ca2be23cdc7c506ce1e6a4cbd2df1b6e1ddc4cb8c37138a2f0413683d325b60cac4cc49c584b250b40328afe932f1b243758ff1138a265c3914db7981a158c61a4b6180ca05324dec2172591067e0cf80f505aa44ca4b4c3d304da0a420cfc19f12d208941108f6b266925a60cf80fb25be12ac4de93b312d126f644693550b7d25a61ee819f183608f406f84e901f612ac4218db708063dac4de92df0b4e116c2208faf02964ae430b888f029a493407c85c300ca016c351871316c2137c0a28e33208a12ac4b491d49c6712ac8ea8e911ce238ca95cc5bf17e2309c3f892ad8f8e4d9a4dec19f25be0f7430093350b7e50347b592cd044209549de8276833f169c22d844118363ebc0a592df07ba067c3c7843b259a091417788171032210c4478889111a1ef43f89367289a26f45d28bc9181e302c6048bb9257209b41e9832b255a270a9b3cc27179a30146118c2117761dcc3758d3f25b526f60cf878f08760f7496682ef10321ef440b888d1112223c1b685a7076e4064421845b0882306c7d780fb137a4d9c2af8727986e2f546178bbf06561c9a9b3c3dd259a0bbc0328afb8012032a4dec43b0fe22bec3b98ae915fe4d9c57c89bd15cd067e07d92df033e12ac1128221042e0c5657890fb062951162af8afa99ab216c4248c36833f08f42d3845b076e0db480c819f19aa475696f8ba50ac615745d788951751335611e836d0b4e0edc80c819f18364b7c66a8bc90ac615745ea8895179933567d7823d06da169c1db9019033e052c220945525be33548ea8259256251128eac367033e210c1ee82d5071e4ac43b68afd15ce2bfc57d87c50f3709b43cd83d325b6268c4908fd7115a0fcc0da92c299ab3ebc11e836d0b4e0edc80c819f23aa052c60d80df108651541ee806500b6335412b82d5033e4b7c1ee838f25621d4c3b6945928ae171c2e885cd0c420aac6085459986e158c60754579986270c4d394571772158c5df5457a5b630ac25b8c0aa8ab4b7c5f782d52562158c5fb51d586da169c1db901923a9067e07a819e847b169c22d814b07ba08f4271816f042e03d40a45075803a0b2211ecc1b029641d407a823ca8a7181c73b5355844a4d529b3caf515ca173457f50759836052c2d3845b25ce08f6814913281f313449b340ef871603bc07c836d04ee08f426f84e1255641d25c8c4d109aa17ea2d3c0fb25be0f742528b910442085c2d34c1b81f64b7c1ee8459094a088410b8459183505161ee8277004644cc01b8144a8a3116c0f240df87ba03bc06f544f908a309a9a3c05709f24d1a61ccc3910b22114619544d97de2fdc2af8bf0a897088457d540d89a6137c2de5397809a3b3a926c4d7272d03ee1a982cb249a1e4c96f913301ea03ea9d9d2cb112a16fa938c7a10f46226261ccc31186a213461c524d87ba0b2c1c750758a1e1f643b54faf8f4611745c84ce799ce07826dbc3dd0291369e0d28da70335037e1c8875301bd339e9d9816a99ab138414cc0210591052e22b814b22660f741c7874d17221d3c11f849d249a03d407780f9085e3ebc14c84a5094e0884106813d20ea3de426a84e305e61b7c3998dbe893b0f741b684b119ce09da14cc45707ba052c1c7874d17221d3c926913325623ebc1b6849d1e02053414c835326dd12765c8823f01ea03bc07c836d19aa) (ReplayFast.packedGroup 6 0x22044cf841f06be11745c28451171e0f947ed8227171a15743db87871711176e1f28b2088a30d7c22e8881170a267c20f8451044e15bc2b48b8c88a31174440835f170a2e0c41d8703280220f44cf84330862107ca2e84ad07820f845b6845128b6176c2ad8a7288a311445ed45978b2e1eaa228c79906ca2fe45f98ba117e22f145da885b08a2268c6ff4c1d84e211422edc7010bb6022482d80c8970b088479c4b83933e107c1af845d11022e0c1138b8513ea189c3128e25106a1cf25c2c55b0c4e18942ef883514e6389439e4b83933e107c2188b83170930664d38dfe977f11444844b858ade2e325c1c56d16d9267e1af845d11023e9c25383a7133e1d7c3e987d117063f34132822104223c5c7f28b850e7a1cfc36b869e976b09bc1388bb4970f04447924b858fa61c24383946320cd2e0e381920d0d0612c427b8b8189ca1b6c39e499f86be11744408fcd04ca08841138fe528be0d7c22e88811f4e3f34132822104223c5c1138fe5133e2e045c7856b19052e062b78b6c933f0d7c22e888128ba3e9c7e682650442084425383c1044e3f945df8b81107a3c5ca00883b28c6307438082c90dae1b6413786e100423fdc2f4899f18322e0a5c0c35f110211747f28fa71f9a09941138221280220ec41e82111e2e30745df946317012e0e61a8b84970309bc37084fd08ba220425383c11fca5174837906720aa17a433b8c19186a2e045c18553170d30d65f0855517c5306622683670f3a375c088891d11da25f449286670e8e0fbc2078c25186a154c60c4dd7889a0d9c3ce8b73022a2474476897d124a199c3a383ef081e2dfa4cfc26f0f3a267c4be8f250222375aa31c0890db641ba6ebcb750ad22df25dfcdd7177d518696c8908a8bf20ec3818c2d16f215b460f4f178faa245487c9401107641242c78011002e007c7fb80891e2e3f1aa2ec3d9085a129aa2dc5df0b4d49867ec926085031c341408712a8b318d434084b50045515e222826d079647e2a2ac6b10e521c32309c613271d4346291852521a11c5630581312442001438a544f8e661fcc36f529588ee4a5273ec1b31cf951364bf89511a19512e9aa8f52a88b18e4a06c5171f914afe13a8db69f5f3ebc92651bd8c3a4afa68dd1bd0e66346a9dec22300d92d4e5a98b5110ba2cfa9d9c70311394ec624d91749a372e4c68d4bd18a222f4296bc6a7122d32de84192d6996b3cac7a44943996a32dc42e8c928faf1d843a787d712854d9e1d483a503d14d6e9d88104a6ab161426d9140a677115c22c904aa5f70f641f08268a5bf115c22c82c89f630f247d852db857a1f62406c7f30ffe24b23fdc7fb101a24b28a1c5750fbe450a829c78f072137ee3e590528bd717ac6fd503384da0cac81952c984e21bc44c7492981ea44ca470c8e112514ae622d81e8a56b207c6ad86fd099a198c2e98533264d3c8e2ba84f11e451d2e3bb87c10c561d2a956cf3512fe262445d88b925433d24000807ca42f06042c4904f220207a28eac3e104ea0ac28c9c431095146469f084bea1bb18e4015807f11663db486e51738056378a85cd27703d13ebe27191df243d3d3e27982ff103e1bf278fc0570cf6130208bc11702913c4695080a8930313f439589809d8308346aa47b587ca1ed2748c3e5112a2c82738c45d21dd389627393d51c4a176a0a6c14d019938ce23290b89b6f11949984d318ef610441be4d1d8f0e0faa670c1f50905335689a824503cd33361b680df085a0ee41de91332006422a636c7892569306e0b180a103c5096e3c483df0725049e093825a981f1e1c7b24b998efe091c5cc82909183141c041442b88562302603c03317eb0ab48974bd9899a45ca5ebcbd7009601249b84bd780d201ac14e8f1c97a318e47e44bcf8b62149a5e4c5af0a4d1d9e35384f512a90ebe66d830b9a720b3c3b387551a720b44165865f1af20c2c3708769075e33bc6988d710c8a0ab47e4869d0d064f2428e8d0486170c2c6c04b6196c233ba57fc1a915c91da63b48aff059e33ba57fc76915fe0b2c6984aff8ed20b446bc908900522bfc35387690e3240546b887e10e6e362257fcaff1b012f0613793e692d31dbc4b4884511f626b496d409985fe13d404c4bbb806e4cea3b4c76919b52ece23c83368ed32ecc0708d390ec61d541d683a30ed235c45dd8cfb27a61ccc6c48bc11ac214bc28f82db094e021c40a84790fc632125e0caff1a7235c45dd8cfb27a6485c6988733075a1d8c41d8d81176636241d683a306da0b6c253808708f20ddc52e8c6d24d6207c6b44bbb95fe34e46c08bb3075e0eb404783251d822eec69880372326353a5ddcd79245a4bec4c14bb9805e12e25d9cd0519b64f246a7437386da0dcc7a74b9d88f211f468e4b619a8e353a59dc85113d52bfe57f8d7086170c2c69c4aff95fe336a599cb3308162cea57fd2591a9d271645b8fc90bfa14449ad86d0937b17c42348125107a1d842a3445188a2044445649998966134c2e0852e932f1f6449647e987660aca3cdc58f212d18be317814e8efb1cfc329873c869711641a584ac8cff33841e989988b4f117441e450f88ba21f4256449d981230842cc8c30888322ec46240df885a037a1ddd3151de50c561108b60847b03349e980c88297009c0a5419f88b611643b2414d8192016c057414b80f6474407640fb844a)))) (q (q (ReplayFast.packedGroup 6 0x6c9004bcb89be136495585fe978b09e43414bc393ca1b9c4f74bc18f2a0e525dfca5d081e29ba5dcd22715012ede2d880f70a512ed62698015086202325d3c9d7081627625d0c00b04912e3e2588ed4971b2a5454e8b8b896612c42b6855313f21cc454940ef81de4aa25c3c0150966007c09e9070970b00ac8f040978016001c79388bb012d0da60a883ed21f2055c0d3905884c304e41b4425584aa09840114b8187523f42086c58902192dfe30c8f8296fb14745dc4b79a3e224125bac107270a040a04bc1a9012d2dce2a092f30a852dae9348cc696d314747244b67a0ea05c24fac71d01320bfc0008f6087eb0c7435e82c907ea0bca4f8c6d9110a205a4cfc3e7257d263e3e4878310e2204a242c5b90909081e22d8207094924461f0835b1fb5243e22c8349107522a6197828f073a121a41dc22121150a361e2828d121e0dea41ac46b0e320cbc58b480f8f9e20623f8ca5910ba295a3bfc049267914262848526873f046423485e703ca24548c58622823b047408c85fe87030f1c3bf824707022e64488839f11511f4e088844711590d0e22c834309591eee1a191d48f3339040c58eae8e0f224c7ee470190c20cbc24046db824a203a2f7d2d9134517a62d9888b1f41169e36e91128857058c230842a887310e43f8459784b23e02283c0352129124e10b908a88a30f841a684a4889707b49df43d1888a120208ac3d9085a1292071c3cf090e3e7ca21409f8b061702027d46113e1006622e888100321f4ca008e710bd217cc113835f170a267c218804f179a2da42aa8bca809f117444080190fa620ec3818e710bd217cc113835f170a267c218804f183e2de42aa8c12809f1144225899f0862220400c8e710bd211743e9883b0e06141c2f98493044e07b404f836706be2e14219840928ba09c402780e316fe2dcc08a810f06be11744408b85133e10c4a2e8b6b0792165c1e840e3986a04441e38b6d11a204d407185a7182230142ad8b211845169e2aa856d16ea300c3c38c168b2f0f241e28b7d0d2e2d9a283c79d0f3e304a1e8c7bb16f9043e45389232841013e5d48ba70aaa2d9200cc9f506be1174440945d133e107c218843308a2027c2f987990926089c1b38b850f461da42f787030e121c043838b8d00321d4c3b6874f107a17dc1e8804f0b4e2dfc5b48b791fee112c3ce8271018e1b6c9fc850724b22df42a183c910b6043c2cb45a78b4e1c04384870317024fe22d3c3c70e121c0c37085070ada30b45ea8baf0f3a09c45c3897d0ac2263c60587911855013e02780ae8a0f1ca45c687870b7e13b47fb43d18e021c2438186e1173e2dac5e18be704e23fdc3ce86db27f20f445c3856d12fa2fac4c7869117c90f461ea83d117d614c45db401986be1174440945d133e107c21884330be61e642f78b8d0a0e2e044cf888106be1d042d387610e021c242f98493013e11745c2841f0f461da41648f5d272a007400c80c7077e04a492c853e8a0f267c20f809f0be617bc3838709044e1e8c3b488350bee2e2c2838ede971b02247fb4b8b8be6089c2f7835f08ba2204a2e899f083e10c421987990b7e2e047fb808909d92e0636d8ff68bdf27d41af845d110251744cf841f086210cc2f98799170a4d3441d87610e9e1f445c0873d0db6380c27285ef16e6149c2a48b709713091c5e04b8188ba220441d87d10e9e4d344fa835f28ba267c20f8431086617cc3cc84930e7a1b6c27285ef16eb15b42aa87b7182d27d61af845d110251744cf8409086210cc228809f0be6124c1138b8516ea2ea46128be313ea038c6028b210ade308a4fac9f1288e24224f8c3c725a51e66113835f08ba22045c2801f002a040c3cc883b0e9e266450a89f10ac228423ccc4d309b243d22f9c99f05b20d7c440809f133e03245c1870920b5027e4cf8431083e220422e835f042212b41d485f3013e339c95c801f0bda3fdc04480c8813f17cc384821108ba0d7c44084ad07c20ea45c2899f0862107c04f8799107a17b42f385f113ea0224066929300d927d67fb8a1313e2155450a499b8efe091c9f347998e121f4c41a8b888be7084422e835f110212b41f28b85133e10cc218945d269a20ec07885f30bda17c43a7801f002a040c4cc899a88a3220422e835f08a2084425683a70f321c2405083248f331e64228821108ba0d7c44084ad07522e144cf8431083e2e043e989f5269a2e260f28171003a412a4fac35f08ba22042288799170a267c20f85e7106a17cc53a856d13e92e0641e85e70be22e045c6855317152e062ad856d18f91e6622e835f1102114410884ad07ca2e144cf841f171e1e6441e85e70be2320c2aa8c7e8f33267c22e835f1102114410884ad07ca107c5c2843114f60f841d487d30be620d47fb81e903ca022404f8171019a004403645f38fa21f4c1af8881269a17cc5c04451933e10c420f84510f322fda454c8a902692e0e16d873c96db1e7460e47998f320d7c22e8881133e107ca2e83e51fb6089c5b68b830eda1d3c3c38785280220ec3708b89174231942b08c6297430d7c1f28fdb044e267c218841f08122e845da890912ea263c1388c590ac2315a5dac3c71f722fba5d0c3c706ca1e7463c8c5b1f7209c45df4b898f0e311c2b08c44970722041f287b696db0f94440845d0f6e1d3c3c3883b0e0632042b08c7a8f33) (q (ReplayFast.packedGroup 6 0x7bc9a08303096e2a7a181c0150966007c68e878716421fc41ef8fd083df044456b820915922b0425a84b306061a5c52184b7153e1e1c7c581ef14f90c0e0888f911582008400a84b7153e1e1c7ee82691c4908263458c2c83df347450283cd190209bc205899a828b1e1c1818f9082232e3c25a84b110c608240888145142a339c9a08f0f28022384558874f0faa2abc7ee8a75147607bc20683cb04de518c4cd8a6106070f7c07f839120e20e4a0a2c11104120c0c0a2847f05263094a00874f07d61a444fc855915251a4625b89ff0a9e2a9223fc145171e2184a2d4145971e21843c283eb11c22fdc54d8a01184a3ee2088c209171e2184088814506061a4423f8bf711c20a4a23fcb8f10c2138426c84b1184a3c5c07892d10e9e0fac23f8f9311c21c4223fd45b0e061e7c25b8a51147a2aec4ff8aa508fe29da3cfca4d14722a644fc8a9314e211fe194879d022611fa348c39b05264b443a7945f1fa90a4e56184b7154105165c788632682293c2988b8f268228ec0f783cb04da0ca4345869115622abc7c4897d11f60a4a088c209171e218c0a29341149e289c2988a3b022207be0f788e1155d04461948b8f2682339c25a84b30d162ac43ce94631a3a1e1c4fe8f8b022229d423fc36728ad07be31c8a3b004200547c88269285e29820a2c14503dd0c0e25987870fe23f9429342b9952e15944ff41ef84122e3c43084b5096628645fb8a5514561fc4612844515362a9c3cf84b7157a0e6c3c28a3f07d63e2c1e5826d0652280453c81ef06ce10343e9847e828b082401080150966006c00f82b91fca23840a284b720aa284215cc2090036136405782b9060526f64ee84b713c50c0e3f88303124f277425b89e311c31b5c95f47f1896616c482a439f896236ea1a0ca51096e293215cc219043a2e3c64189cd184a15644ef4209971e2174235801b09b2286c5f88c5718f6082415c8a7b0faa50040578c5913d60c0e1ab808501910ae61048b8f08d6217420682b9188e2e3c1cf846b17e20c0c1a08b83010d0c0e62b821908d62fc426c8302873f315c10c8c7b08d62fc426c8709060727ac1ab808502990ae620687c506ce11ac5c7885d18ae31ec1818209145a111c5f883cd03de044415c88ed073e1c0c3848c1104e21fc21cfc26b171e2fc425a84b10d063044138826f0fe2304c23392c5068e171c192808f037e23841f74303971e2fc425a84b10f3a1e7c6088aa90e061a0c2ef83b3107d0ae65c7885d041228b42068447124a3e12104cb8f18f6315c2358bf110ba12c4234820918f23c5c2f389bd241a1b843848a7b1552304465787f118ba0d9c3e2840d04e20e7c7c38b8f08d62fc462b8c7b0bce11a49068c1104e250d408c815103d20fc4047905b124e338c15c8c1306520c0a1cfc4690bce2e3c42e8f1714f631e43848c5d096226f49068caf155208241cf8b8f10ba09c420683671f0f280c1e6811311da24947c3543588d2083ca1a52d188d24b42a31cb8f26822a543489461896e2abaa2fc39b0d2e516e55e84b71535511e25994218f2a14ba9f3cce715222a3c4248a84a7bf4804548885315154efe0858d1d02054e1626f84d30966170c3c3852ca6834d04567886b156d4d06430886315654a4e12d82eb18d943de94990f698f731ec42e885115ad4cf611189daa5b31e8c3e487691259204e3c684b30a4d10963c787cf084a204a95fc4b50f0a1a4432c5201a40221ac42a8ab897cf4afc5f38ab2a57f21ac4348acca5274a4c55c885115694a4e434885715a948065688857156547c6349814ea3db2abc4348abea3ab2a5c889c54b154943d62b18a9ea12f119c384943ca12b158c54050758ac62a32838c021002a1a4434b9340984b12cc2588c24a0cf1e4c32f505b8036136405480ab0e1203c282ac7870a4d3fde25a87850cbd3f965c784df09a60054259801f143a170c42e8a1b1a3a43ec3c38fd1820614b27dcc54f154d3e9e5668ad1108a2b3a7d0c84f1599266626f878713313d8627084d908b247b27aec41f05913ce600a801b00d608840364f25943a286c42d8a149e2f179c48a4c2d896a12c46164e2594862b04a178a6a9baf01b40664d319a62375c55c8845156d375e427885b15ad34c65698ad510922ad2382c4b509621c147864ce799ce2b5c42b8ab699cf218c4258ab8990727b442589ee990343ec5354c5798ae2b4c4348ab698ff15345514c7d95362f263c68bc898f72b544258ad298f32e3c62b885d109603c456a4c6589c2134c34b86950dbd318e21984a698b715345404c59843a27aa62bc85d10c62ad2623ca0310ba27da622c54d150530d622b82c8985b1c0c33e4c2b896a12c45448fb5146d30962ef853e983f1e8c3e4892c983b0f0c69847f18fe2292a609cc131485305e3c2865c982330445644c13946e21745204c11958e21745444bf397e62b4456688511515300e27084df07ca4f7c2544bf197e22b3c566885d15152fe65fc8ab5156e21645594bf997f22b3c4328ad297f3217c42d8acc97e72fcc42a886715a92fde5fb885510c22b5a5fbcad110962b3a5f9ca91109a2a325f8cbf1151e21645464bf190ce21845694be790ce2ad21a1c3e106852f962b4855115511cc625984b113d615b42a989cd0e62277a5edc4df002a007c84b817f0846042a0f8d37b23ce07c49364bd5802a) (ReplayFast.packedGroup 6 0x8161028c1a87a70f4c96a40fb87c603ea289c46b0a252186013919c86ab04c41aa45e9887a17a242fc3e31d81143e1f2850e90b700e499245eb868a4ff2285c50b0bd51ed627c8f1e828b1f6c0a24347868e425a188d0bf06210c8e01383228e13030c7fc4707875240022f9c4d7249515f68ab910c8a27327c64c44898c2e144a0ebc1ed03ad11fe9eb88d2870313c42be435b809a42621aac02f224d085e25a84b1286508264f6814584122e3c10b835b17f205141aa92791e490d6e1ad8381042e08240a28a0487030d6c1048353042e27aa1adc209171e044c10b835b0702216423f87cd0aae2a9a23fcb8f10b215bc500438195aa2164568435b842e08240a2811309be12cc26c84b107020f841ad8911170212b456a845b26f2151c3834381842e08240a2847f002a006c24483e3070112262f9886309c2008425584891eb917ce2b785f3139912267ed83a70e124c4c2f9905a88ff044c23f821715aa1da4104814509120f8c3da835509591ed63cf87910ac62a8223fc217022611fc56a8293096215bc50387450e0f155c55644898ade281a23fc209028a085c00c847f07c627ac2b789cc88ff005400d838189623f6c1af806b1b75085e10b830304120f943d0814502260e0460184a9075a1174496878505250e0610b83030412044c1c093e905250e060a28209042e0f94287830307020b9c16f8ff713790e060a2820906970f941a9850e842f08241a5814507ca2e3c0898217157a11741c0919313310e065c78217028a08240898abd07ca1174254834b1a3a10b400a801f2326040a1a5cb8f042e051410483e502262af4287845d09520b9c1a582df1fed0d2e5c7945b10be0a66a308a94842f08241f28217053223843b487a10412051408984e109be0a4c536878710c2265a14cc209028a11747ed82cd0951085e10483e5028a238408982170a220a6210bc20907ca05144708113042e347414cc3810525085e10483e5028a044c14c82170702281a14cc8e107ca1e1c23f8a96842f08241f28145069623843b487a102261ed4383892d0d16300c2048299042e2b0c1c0c3551fb50a665228fdb06be274a10bc3c7133609b41378a528413044c0888b8f096a12cc548821714ba0a641c08a8510be2a2c4708209147a2a1c54489f7078e12dc54087871f163f745378a37081e09bc4cd4381853204440898a91184a2a0c181854b15010a6608884b309620a641c0853f15050e06088834d8aae2a3215cc1b91cad0a660888b8f151a216c54281131522177c54182990ab627da14cc11102262a445c78a8d10b62a142ef8a8315762edc62d421782222e3c87d8a8d10b62a14507811102262a4410b8a81151a30946224217896603fc2d89420828b04445c784df09a607b415c821705322a1442f8a8b147a05142e090fb07010516088821705722e3c14c8a8510be2a2c4708a87069a0514244434d82220ae410b8b8f05322a1442f8a8b147a07b452e834d070128f64708a871a3a122625b8a80870329745c7885f151627dc1c0856115010e064708a8709661e1c2978fdd01c20e0451b434d8222085c15c8b8f05322a1442f8a8b11c22a1c3bb81131522082454484df09a616ec0c8817b1a3a1e1c87c89f71fba29bc1e38a37081e2e2214cc21702220ae4181811315223094541933d1502153c4fb4217947a0ae40898217075a117422b879f091229fc3c48a6d081e021a10bc21705720f942538015003e0a64218945d277e10c415c8999083e238410b811309c2008416482db05261c2439e433d89661e1c2974299842e0ae41f284a708622e3c50a885f1431085e270833d05322e3c0898355157a125c26f80150036007c87c891527e2071c168816d06a60d3410b806714a12af6568885f1571294604387e30fc2373215cc11114a22e3c15c885b150a2aec10e89da957704445074a5185722e3c42d87d284e309c44ea47d38fa628f610f8227139d1f4e01080150036007c50a821b2551107622b83d9083a129a1b3c5950a5d0ae60888a8d1436086c4f5411382222e3c40e82b91a620d9c7d38113108a2a343e98b8f108a218c502c4ab11f710c450d486386be27aa430c3d908ae107425447d3843e286a3cfc4e109be0edc22b89968e0712cc4ce453189623b3a089c531153e0ae40898ad28d23089c256453185720fae2b18ad286cf21344238ad285732e3c1f582b90a620c0c348870327d20d9a381cb8f057214c4181884707d64fa4a2d4691953e211c54d45318a62211c4248ab28a632b3c4298ab68573238415c8ac107d60f9425b8b21153d0ae64708b8f109214c45578303152e0ae495591128573238418182b88a632e3c42483eb07ca12dc2988b21152914c61f583e5103a008400a84b1060643ec52f8691044a3d9c1a5853126ca1a2c08d8a4d14722a6437882471d391a4618183e514be11fe0108015003612c42989365147201b41238dae87d720740888b8f151e4f9c423830315162a04470922682232e3c2358111103a212c9f38c7b17ee0c0c470839b953e0d9e25b8ac0822712c42b7836714090446089811115a615bc2ab8a0525562aaa1b3c74503df155c555411382222b5c5c784b5096612c40f7839b0f0a3e4c4708a431f162b249a08acf07960cbc1378a7d0f3a30941f5836708862aac502811323f107be0888b8f1582))) (q (ReplayFast.packedGroup 6 0x171c2e48c1313bd0d36131834c8eef1384269877588061b7a1b3c1451086138426984b30d861b7c32883670fdd1c065448a65158a1044380475589c2137c26984b50966136400f817107fa107c324876a8d132b3c533841115151a064cb8a428bdf2b045318411150d178e52186c9147d0cee4e989d7048e278a112c5cd13a102ae27080150036136400f84b10502516438640a993a627a419789da80d701ac05589ed01520cec1124467828a210c23386c9157e079c531446794ce079c566433b84ba211a112c0a90d8627b411282750676119c3dd82b107d22aec4cf446788ce02a4361833b05e602a436189ed044a0cec00a801b057a178c3848abb00d217bc22c8bf688cf02a436189ed015612d423387550cbe211a233c467044a1eec5da89ed028a126c13a833b07c20acc22c80a90d8602ac27084df09a612d400a801b09b2007c2f1865f0d121e443a6806925323c44887813926261c3444185bb274e06744e745e393da02ac42380a888cf02a44f680ab08ce1c24423446788ce27b405486c3157617ba233c2bd04490d3625a9066815302ac27084d301521b7c1a6846707b6100a233c225057a27b405584e109a602a436f87091716178c2f7434d85b602a212cc4b509660db49e140a9815210242f1825913da0514421822501560af44f489db13b21f141f7892b13764b8c3f589e30e122aea054c259044a09d419d834d01520aca1a6c0870bc627b411283db057a04a2054c0871af2178c12c89ed044a0cec269801505e6023415e868101524ac4094ca05177d02a626c801b0152089413a833b04b202ac4f681450bc6192444d8467077e50f4417801f0966006c258853f025224a4502834d150517be0a288430bdd1a0619d822504ea09641588d79015627b40a285e30c92005400d92f68bdf17bc4ed45e3844a09d419d825907c20acc3dd845913da051442180150036178c63289eb00d233344eb86810812107c3ba87c513b11a0622c8015003601a424989ce8bc71eec22c80150036178c5fb80688bc7051442182f3081210b420f89d713b21dec3e287eb0eea26cc4f5892110fa178c4f7425984ba27b40a28225015612d4258868104b2085c787889a8c931e843d1889a84b309144ed89e313ca1ddc32489731156307412c89d68d03138405584d30dbe089413a833b0d0200249894681844a27b413a80ab096a12c455e89fb0d012af60a284e10042005400d84d9003e1c3443e8883157927ee153839e933f276c0a28843057a17ba423c9e30d9227a22adcabf13fe156c55243d58f8e0d4669f8dfe844b02ac26c84e106a21c4c374833b13da27bc4ea89e913ca05144238ff1138625e44d392dd13c61c2444d889913d61dbc3d58dff07aa275c4e6836d0f2608943cf81148e131a54384435193da05141a8888310fa0d1a374c4b509622f121a8c9ed01560cec27084d913b627544f4832d0dd2267c4ea89e9065a11140a2884309c212d426c84b113d61dbc1e789fb0e2209e434086890f56377c1a849fb879e1dbc0a288431f66276420690368dd30cec4ed80ab13d20cb469c81450f4612d400a84b3003620bc415876b0dd221ec2ef89eb13be0e7c03489cf176e15344ee46e993b602ac4f4832d028a0cec26f84d30042005400d801f11464aa410b878713ca16ec4ee86e90b323aea4cfc2170e2227943748eb6815702ac4f648d388224b4a449cb8d1126159c2b08ab4912727f44698a028a9f224c4fd854f13f1224e449854f0aaa2a52449caa30ac22a4a440c8931102305c2a9c553133e2a8c2b68aa88aa727f4501855313f5305e26f84b309b212c429f8543024a17ea609c4b3096204942a34c118b82149a601c3d5079a2a325c5c77b0ede29a24cfc55b0aaa2ad22a7c54f0a9227f2055cb8b015612d42588fb70ed220742708015003613644f28dc500d2300c608899f0e2e27543788ef49823207425984b113a22f2c15589df0ba23b32601c4b11ab92fde2698015011a2ed42494b9984ea4c4a5c4c021002a006c00f8b88971727bc0a2887f10f20d1a5c4c9db255207d44e64725951a0fbc53d420995a615a455b40ab8d2e02ac1048897068f008400a801b003e2af2055c72502221ccc4218697003613644ed834701560af44f68abb0bdd0fbe3e28443081a0fba2f7c9eb13b20f3c3d58443081a17ba1a3c9db0e4a0444396873310861a4c34b84b509623edc19d8021002a006c00f89ed13ca27ac4f18abb079e1eac4d1897512420d1c4ea92c913de21fc55ec73125510d1e13a8347064a117c4f78abd13b12e0e13a94029643191475a4acb879e121c49c89a70f561dbc3b88ac0959312cc258909e957b10342f147258d2e09644ed89ed13ae091499f89ea822304440a28a8e822705140898ad68e130974384433b80d60cec156839e86a327a40a28843096a12c44f186990d921a0c3708724867701ac25884b51f6a0d4419d89e513d2138426c89d50e221ba477a406b873e005400d806a957712d43b687770ede197c55f4aad82324ae2529c5cb155929461e28b98948b1ba45654a078f5a1daa502c411081a296a500c3cb0886103438049f78886103424049979466104451b4709896a305a154c02d05510dce1b987088e0f0ec4383479f88ba1e7a488c60127bd234e2af8b8a84c3035413046b58d6a513a431c1912379) (q (ReplayFast.packedGroup 6 0x9c44e687c713d2275c5e1835084e30cec421834713ae09c460c89c284e32b3c224833b0152198c071806b10ea222c42189e9178627644118dff0e8e268c4ba8667057a09c21a3cacf08920cec42189d7079e102ca0c433b81c601ac44389ea8153038c035888713d602a403580e3111627a2054c9e50f4a0d1c0548acf01c601ac43a8843096a12cc4f789d713a611246ff8d2713562e9c47c836f0f9e0af43b589d50f160cec81940a9868e02a43d280e300d621d444584e1096a12cc26c86e90e260ebc3fb8acf057a2e9c04340a9959e038c03588751116210c07780a90dd227344f789d70dc2110c1ea437b887202a21a3c0e300d621d456787a50f1e12d4259836d0ed61f3c4f087bd108612c41a389a31fae27bc3938823286227521a3c06b0f4a1e3c25a84b306da1dac3fa8acf079e210c3d5877311fe2772071c0ef13b6008400a801b003e4aa4071806b158221a44f640e381c601ac4e785b913ba12d42598b8f10021fd41a389d706f6102c4ec836f0ed61e9c3d0854d13bd0dee03580e31012021a1a3c06b01c61fd44008809096a12cc1b6876b0f4e0eac3d090530aa6137c269843b12250a7e53c8a7f0e4e2922112c37b14cd042660b88130a9d038e035801509a6038c046843d0042006c00f92a9044a04244f887308213008400f801500364aa407789db09a6023403589e910d62e3c85f810913ae10ec21c8067073d042607789db00d60054269808d087a04243988783053d0426035801509a6023421e810913990a7e07789db00d612d42598d39010e1dac20587cf13b1089607789db00d6005426980e3011a10f417082e9068e4ac43c189d7101e04244ec40e381de01ac25a84b301c60c9c4ed83470f421e0c4498b8f075e1dac3fb87cf13b204244eb83df071e0a7c1124361869a278a14fc2a1053e3712112c4b300d60d1c3c18893171e1e8425a8327110a0ebc3fb887113de03bc4ed876b0f7a11243e789d90212275c1ef838f048a008400f801500364aa41128825138e24ec4e188f713a60d841e58f13090e0a3c4e88b8904d636da1bdca6d096a12c43938823148e1b843738f0d14c90426205808681c703bc4ed89cf00d610f4043806b139e03bc1bd8b8f13f642fc08481ed079a22a440689cd00d610f44ec87cf0856203c2d389d10f06278c22380e313d527364ec89e9057a0cb44ea48a986de27621e6c0ef06f62e3c4fd90bf00d6102c5da83cd101a0db44eb43cd93f601ac4e7843d10321f244f4837b00d6273c21e82f3048a102c08481ed0042005400d801f255227bc11289d7198610ec21c89c3138e27344e988f712760f3445449fb86f62e3c0358885068d2786224844314fd25ce25a86d50cbd248e15e8a4e86f703bc1bd89db15762782488cbe7150a2a344328a8a86f701ac3c18892821304241bd889395822782227c91124022a121bdc9cf00d610f4449810900d612d4259837b06de1f3c4fd876a86f72e3c449806b06f622144f5437b86f603bc69c8d21166a021a1bdc0ef171e42fc26f89cf22f204244f081a501c206840a8806b09c212d401084b3183e1dac40687bd05e60914164837b151629e4568844307e6248c4e088250b8e17246098aa686f703bc25a84b106f62a44537844f07e6248c4e088230dc21b9c7868a8886f7276422183f3124a248c48689c112e6275c1e1840b06f525ce077806b087610e45c489ef015239e4a298824912704244e780ef00d61ea44b98b8f1126348460f88a1087a06840d28a7302a203845428ab90db20f3c224880f10320bcc53a87bd048a0fcc492890d134e31cca218a61069a2aba539c9cf034a06840a8810912e62e3c4498d2101de1ea40358c1f11422a1c26f86d9101e20648bc87bd14e6248c4ec844307e529ce1e789c10abe2a8453f8449104a171c2e48c1314e52a8649b89c10886120c2058aa1044a330a550ca6d01fe2a82543c06b183e03bc26f8a91155206840a886d9101e20648bc8a6f0f7a113c1f989231382330c2e38c13150d2aa621e806a92e71ea4077806b21ee2acc60f886510d22b12449c06b139e03bc5c4897313c2157c4ee454991262e349558bb6821301ac3c1810913d627845c780ef10d2276a084c06b0f1e1e0c3c689cf002a007c40181a502122e349558bb7156a15245544bb78abe31fa5dac06b0f1e275a567c0ef13b52ace0778a8500d643dc55a8c1f10ce1da45594ac58ed22a2a560c0ef13b601ac435885713d22af696c89ee957721a44f54a87950617245484a4587560edc25240ef81de273a521ca4310a6213455a4a439f422aca51fc06b140b12cc5e449fb8f4227aa4cfc4b318f925ce07b878d12e5265e3c68c1e81df01ac07784b313ba1e342dc852692e712cc2dc852e8f7721344328ab8815712d425880ab0cf903be03584b500420054259801b003e03bc5c787bb0f461f2422e89972552267c4f4897310ca1dac4f6c78313d5267e03587c90f4612d425987690ed61e0c398499780d61eec7bb89df08ba03bc3e487a3096a12cc4b9876b0f0615362a689ea92e701ac444c3a3075e0c9c63147bb81de2e3c03589ef0f7627a442692cb13d51eee288892712e503be0358021002a006c00f888f111203ba112c7bb044925ce2b189ea925724ac5228ad092571bac3788ac492533acc9c68ef2908f293c44b8a4a8f77) (ReplayFast.packedGroup 6 0x3fc44181630b31097e10d8259810a11446eb4163803202a40a280ff0f460964414842d07b21e4c25a8015003612c41c7877704be19642be83b901be153207fc0a9028a00643d180ff02c60c0452e416381fe02a41b78a69015203fc0b1836f828a00643d18301896a12c412c87931052098c201865d056b0e9c1ed857c82c702a407f80190f4601ac25a84b314ce058c043812914160dbc3ea8f8b057a25ec32a8a471e0a0cb4519826d0cfd058e0a28843079e1dbc3d5806b096a058c519825d069e197415a879100ca297c2b389f282c7299c4d6893b134623f425a84b1065e280452d82bd148e09b422283011e161b8433e870081ff02a407f8b8b14ba29a40a28843079e1eac4d1892102c50d962b18a5e82c7282c21383ef14b503d63b783cf24821eaa054c01914d602a407a80ff85b60d3207ac793096a03d413184030cba0f6c35040f58f4609640888829096a12c434183a7080502a61ec80a90812100a054c42d010d006603580190ed202a443f8111132e153c2f481f481530e741ea80a90822103407a8a69090e29ea07ac3d5073a02a4208840d01ea058c20480ff0b3107ce12e91f081ff1da42158b8f09660d9407f81f286cb1e8c12c826307a507ce14c862f0abe1f5420390f9064e01ac00d84d9010a0af452680af065228e499c8175019103d63d184b50966282c50687d51f1609643ca81f4815302a450a80a90ad2286a054c3d501ea2e2c3b4839d0856058c19387a300d612d425984b10152169c55a8a6906ca0f0c1f88a7b0faa3e2c3c88abf079a1a6c23181f3127224d44868c1d048e191452087ef084e0af47db8595080e295c5638f07145a2db450143cd873a111415e8a5683e7120c0f983cd14590fc61e1806b08861f142978abf0d36118c3f592e50c8a165460e80851212242c490893707e2112c2414463878601ac4dc89bb121a24ec60e848308c6091412381ed140644d4520469b8786038407b92e11406242c49b84628a5f110c5c78769096a12cc3c8876b07a6091460e890b115624dc4dd846325ca280c2ca80f70a5d169e07a8769073a10ac2d38dff0b31169e05483d501ea2e2c3b4839d08562e3c3d184b5096626944d6890b12b224ec2d387911f161dac3de83d30fda09142ca8c1d0a5e298452d80f70886118c4f945a7934a0e74054851107aa03d45c587690856169c2b48959121601ac2588aaf14c2307432280850fd61f143e18a751a1e109c6fb45a792b2242c5c5876908561c643f687ef0f8210ec60e856914c110ee7008f6f25e102a65c6843b053215a4054443b873a0f5407a8b8d171610ec4dc890d0b320f0c28e837e8b3329842b48a6888771da41ce842b07aa03d40b18b8d0b321fbc361843b0b4e157453045a7a67e157455a45998b32147c55a8fb114c110ee1228b8b23e210ec5308a330b320ca49728a47057a296a21dc549156a29042cc832924ae10ea1e9cf450e6650da07ac0f507a6169c333c2990aba2e32317ca71096e29da2d3c4b301ff1e5407f4463980633821e9ca1b0ed20e742158b8f10e6118c26f84d30b820f4c2a441f5942212dc50b40f58ed20e742158b8f0f4612cc12c882b01ea286c23182ab0ad207d21e9c0fd288d07d62ab8aa281eb1da41ce842b0f4609643ea879307aa0f4c0fa80f5086e48a20faca7b08862ad45018c0303ea120c49a89210e490f4e3b4842b07a6118e2b784628a9b01b46dd44638ad227f21e9c7a304b21ef407a92bb08c626e44d3856907a628ea231c76f0fda1654a23854887ab1da41ce842b171e21cc104416382c60e765428569151903fe07f852c82c71da425a84b3073a07b42158b8f10e60f5455a8ab7079e1dbc0b18aaf0f5612dc4d68a95127627dc53a8f8b0f2a298420883d11245058e55a8b8f10e62adc3b783cf0ed21e8c035854d0f562a544d289ad121624ec4fb8a750faa118c12c8a6108221de424083d1142a27f42238a4f144e02840b192c687ab0e740f9856907aa28b22a9c06b002a006c39b87330d26002406581e9023201b2215cc57183e265c3c591ed096e2a544348a9c873b1da42158ab5073a15342a4454f8f16307a2a6cab5079e12d425989970f22315c55b8f8b0ede29d43d58f9f13ed0e7655a83cf0ed22abc25b8771152a265c62b8acb0f560e7422289a3149e25d43828f891561121e3d184b509661f547c582590f2a0cea21dca57057a29ea215c5690ad62f949558a0287ab2b245f243cd884e101a1bdc06b06b20194110908b01960334178800886c30ebc19384ac86a30b54317434780d60d7c11380ef886612aa071c4b30f222f3a035c0ef01c6249c035433b81522a72035c06b01c728fc07140a9896e2afa035c9bd159e02a45c78b3b01de01ac3c58abc84e312dc4ff40ef81522e3c077806b13b627a4138886713d60a863c18c1f07464a92138c0a9171e03bc4ed89e910aa27ba054c0e300d6138425a84b309b2210c445888710ea2b3c05486630e1a0cec1e7827106da1e3c1a389e913de2f0c224835109021024150880d0ed61ef441189c3134e510c1b042a1875635046c792cd0542098c34d4351926a3f5c49c89a7159e112419d83cf015201ac071888b10861eac3a1877310461b9c4cf434784e201ac071888b01de0dea138c0e300d621d44f7833b0152198c56780e300d621d444588430892)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc3968737001202d4381834f03ce1a7c3828683077209ac1d3814901c2046c0948abf151a29a452b864506520a32094c11310863ec45368a6b14c6291c3228968823729047d88a32816b006405482690226226c38c87330e5a1cdc19d80b5050e0a9c19d806b047a002400a84b3003e12c40f38e210236185c2948527010a472208dc4b11d9a48cc815855b0c8a3a547538e7305fe39f207fc019022602a403584df0966136425884090682097c44d80ff04d20d7405a811b0a621ccc39682a7055e00242f591b5287a0ed422f8fbf26f204a47668ad715561744517411b80d60064089825f11360d0407f826906ba12d42588fb7050e0d14054811b06de3bd47598e8108ee30ac54886f114950dbe035835d016a180420484b10e660a9c1578009236a17bc0f38e210c8a3a5475382ff06de2962134c015003612c42a640ff8032044c12f889b068a1804054806b0042005425887030e8a17bc7678dbb0e661cb439b93d300ca079c71082690d3e19143828e9501fe0dbc17f8ea686df211c2088a4684bf0d141a084090032044c03584e109a612c444b86df06ce00241a380cb00ca097a1b3c35300d50d1e00c806b096a005400d84b10012032c03683e1094a0ecc22c8f6101c61a0c77a8929125629521a2c4090032044c054806b113222741af8345110201ac41d80f7076a3c521a2c01902260d0444c806b113a0d7c05a8409015213840108345121e30d441d434589be134c2e08113113201ac44e835f0ed2005400d801f00da0f84252879f239214a205ac06b1b8a0334065873301690d0600c8113015201ac26f84d30676227410d85c1015712c4055433b80d612c410e861d015714a45c38dba815301ac19d80a90cce088c2b782708153006405480ab0226082403585310e6608f4035808503e908261ab806a840b12c476640ab867602a40558b8f11161522055c0a900320a4c19d884310a2213c5dc8347053102a600c82930676138426c945b109a02a45dc83cf089202ac37087130682510c4d18fd710461f1c15e862e81570064149833b28b6038c055856309622a643738edc81530cec05480190526516c4268b8f111e1522071c6a30dd21a62054c33b28b6138426984b10dbe0e6c0548699068902a619d839b0ede006414987bf28b621345c78899113601ac05586a307c20d6437486e11ec250742048563152e1b243f589b91366269c7eb9443073248ea00cc0190152038c102833b04120e6ca2d84b109c2134c36f83459db61b241a0c563152d082610480a9040a0cec00c945b01c61e8c25a84b309621a8c34c8f0f0dd21b841a28843110620a45dc83cf06820cb41d7876b0eda5092138c27113f10d3e111806501950d160358111068a11741ac8690841302a433382058152138400c84d301c61b7c0f3820501c600645fc8b8f069e02a4451845d06f6082455f856f13fd082610480a90032038c3d1820517f22e3c94684b509660d3c29886990dd220a43b587951146117432286c908ce10240b18a188413038c1028208869f02a400c84b104bf1a8c767420581c602a400c806b040a044422e834504be1a421a2c111028a008400a83e107b24bec3518e2484bf02a400c806b0962097c6df834f0d45097e054801909623b3c15686a284b3443c3514205803202a407184e109a61b7c03584b509623b3c6dd86a30d320a9c14e80650d0620bc91981e70ab607be322905083cf12c476840ff83de2b4a071c1e701c6079c43a8b8f01fe02a400c945b10ce0cea0f3c0a9251a265c33340ff81fe079a071c0e3132d079e054833b151a265c22e8877111103fe0548019251a265ca2d8bb910ee2e3c432829900d6089c43b80a900321e8c25a84b30962189c7678dbb0ffa1a8c15684aa815302a4946854e81c716bc9f240a9896a12cc054837501fe096412f837f03ce2a743c88f8b01c610fa0f3c37f04be102400c80a901fe09645f884b31f62079c070908d153d079e00c80a901fe09645f8825f08120dfc1e683c9096a37fc0f38fb1134a26b412280e112b224ec1a28367040a197c1b7879115350d162048639029e1b0c17887ef1f7a3822102cdff135a24ec4d28959134624847d880e103ce091403584b509620d9c32f8791149a3c3c3508345073a27e48f48a111446179c10283ef14e10d9e25a84b30d8619441b380f51f161f1453843cd896a2a3c54087911bfe079c7d889a5048a03844ac865f06ce19721bfc0ff04b241d400c837f0ac62b321bfc0a9003203fc12c825f07d62fc41e6856307861e04204856514060f4449c8937121a25641bf851f14364b942138a7a87a301ac1b7848114ae111c51685e719910f360358327065a0cbc2b18a57148209d412e83cd00ca463a1e6c56514050e761118cd486df0cb41e8425f815203fc12c84b50966097c5698a8f010e102c53e8f8b0f2243d212fc25904be2a342088086860312cc9ac425f86ea12d42598087082204a47c5879121290966441814500d6089c1a99279143903fe07f820882c701ac1a9883b002a006c12f40ff80322fe45c788a308ba01ac00a801b01fe058c1a9883b142a1f4c12c41638862285207fc01917f22e3c451845d09b202a40358015003615a407f8087081e286c53d821b010a1f5415e835308a20334203814d00d903fe5fc8b8f11f6228a054c0a9028a) (q (ReplayFast.packedGroup 6 0x2d407793d300321e241ef84b30f722f544ce834d03e903be00c87a106da12d425987890ed6138426f84d3002a006c26c84b101de1fec1fe842d08460bb408887d904b621ec43c882b105a1b7c384806d25563b3409c81e501fb284c50a85cb141103be3d0836d096a12cc3c4876b07be134c00a801b283e100c03687b70d6a196a05ac019016a0bbc17892b0816b0054269801925261e841b684b509661e243b584e109be006c00f80b500da0414a0f8439085a108c08887d910f6304205ac34d00324a4c07e81f481531b248ea401982360e7c07780b5015203fc36a84b50f161964349888b003201ac00a801b096201b41058c1717960cea08dc0ef0152082407f86d50f1604a44b940ff81de02a436b81f3015203fc07786d7069a02d400c806b002a006c00f84b10a6236ec004806d2556058c44e811b04460214112811904ba185c180810b068e376c54e425d81de02d405484df003e154c92181e2844b01ac04284df09a612d426c85ff0c42170c3c882d50cbd058e955806b09be1364258889704420d1207fc0ef016a1cdc29840ef816a02a425a84b301de1e2c36e865f0cb209748ab8315064e0ebc3b587f511fe02d405480ef0f1612d436e86590032058c07f8315068612c432f825d0d421364270806b067e1c4c34183a704d60ee48ab84b3064e0ebc3b587cf0f7a09141a68843002a006c2a18dbb00da0524070828f044a2a042a58a82851f290451a8a371f1a28ca112c9e107960a3c47a88f71fae24e414f898b04490d0e03584b1044601c46dd43158032058c07f80a9096a03bc3c586dd0cbe09741a8811a82c702a425a80ef0f161b7432f825d0cb20c5400c806b09c2005400d84d909620d4c00481630afa1c4c48783511f8d058e0358353002a006c25883b310761532077c315016a006403584e10042226c44c822701de4b7c22840ef80d60c5400c80b5113622641a9834901de089c05484e109be134c00a801b09b212c4350834300da15f43898f61283a0ea41a781630b8636f428b834715390d3e0358353283a0e8c1138a4509c2137c25a84b30f224b6c3b54349874e0ecca0e434380d6138425a84d90962243c84587130e7103be0358019016a226c1a98899044e0c5405480ef06860f84228825d0fd10d0e035889b06a6226411384e10042005400d806d121e30d48454315816a210c054801900d6138426f84b50686226c44c8227091612641ac825d0862045420f928d0fb20c541a7865c862b10c400a884300d6089c12e8499091604541ae801f092a12cc4bd83bd062a040c8ec834886bb10c425a834f0cbd0d66054835d251a0d621a4ca1b06921dbc3b98a9e86bb12d43a691570cba0bb432c4359816a00641a1889b0932122c44c806b044e210c05484e109be12d42598431022a107c3ec876b069f1db43c88a1b06930d94218841f08123ec46ff89a512b228345088a1d0a3e4b921a3c4b30962158c2ab854315250d0e05a80a9096a1e2c403865f05be006405a843301fe02a43c584b5100e196432f880700d6005400d84b101c6088c8a48dba81c701ac175823c816b02a400c806b096a006c26c8b8f02261e2c05a8bf301c6089c102834706b20d0c1f0869109560edc22d87fb015e032c9e7865e868f006405a80a902261e2c25a83470dba19621a3cb8f01c601ac5f982270226138426c84b1086612ac1a491e31ffa15f2102c3a3075a0d8205ac0a90032044c3c58b8f00d612d436a89730cb21a4c05a88170cee43dc1758357023701ac00a801b047a4ef49fb40b581520064089878b096a1b5432c8693016a046c0358015003612c4111854c823702a400c81130f161b544b9811b025301ac16a823c8237006408980b50b662e3c035835f143e286c4288a0e816b02a400c81130f1612d436a865912e61da45c7806b09c2136487b835f0efa02d48f183ab05a64d8a05ac019171e43dc089806b09be12d425984d9016a1ff42fa84ab042209a410240ef896236fa054c4b1015236ea05acb8f016a038e5218ad50f762b4205ac06b09be12d425984d909621da41af87fd095608442fd854707520ed425340a98a6202a405a878d003201ac25980ef0f4a1a7c03280e3140a1e9434f82a700d601941d58015003e43dc40991d9171e16e440491b681df4a3405480b50f1a006425a84b30ed6046c07790f7171e1fd440940ef816a14c4035812900ca0884351888d06be03ba094c0a9016a1e3425980e38a5a02d42988015003601b4153842f055a01ac00f80e3020610d47e6411b8152281405a40ff922222845c740e3803614c44d880b500d6005400f888d0d46038c03282a706b23d8421784330206086c25240b58a6203fc00c8113015201ac26f84d9096202d444c889d06be1ccc004812902361d141a2c5f506832ab419dc2691d990a361e2899a84d309a455c8a53146109a61348a270b922892134c5cd0ba22a8a12fcac3154a1744514411b84d2006408980b5113a01ac44c835f01fe1cb43998009025213840108b99186a046a094c1130936021a08dc019022602d444e806b11320d7c39983e10152137c2698015003e08f4252811b0b8204540818528823706640c98528816b006408980a900d61384269833b016a225c1b386df0d46002411e834f05b20d1a05ac0a90032044c19d80ff108601ac25a84b11136) (ReplayFast.packedGroup 6 0x1cac23485ed01dd083e2c784212091058e00a87290d62139c7a9816326aa1d443368feb0c6d082600a93d4840b00147a441f588ca3eec19241f3802a13a427f858321ce424a0f3c733234507963d2930a82db160c8184163802a1ac428084e728961fe20a6c1a703b249b472b41458fe64692094c0b702360c5c9bb411d82ea4b9a08dc0b70ec9046608c8c3d18820cac6254119823230ec1968c3e82330ca41978c42822706542c4810882230ddc9958e3a8213005406b803902da44040f49139135d03b60768c8f0aa23222076c5690aae321a074c84b10a22d7a001c0ed000603a207fc53d1b7103f6345871681ef005413e8283004503be00a90ef282a20f2071d315281902d602091e081574ecc45140a9a1c6083c3b240a188460b22035c3c311a5008624d88a2803f1fb46fa92d2802b005400f401b875242aa00cc43304c9005605484b11b76006400a801b004201b41f487830f424a3449680a10f6d0086010801900d6137c25984d909624c1c105813b0bf6150c19d40a980320a8400fc021003201ac00a84b3003602ac088839f018602f400f8215043a01b429887ad054e1a5463282f31fda0a642b58270803f12c4767801f015604441cf80210032137c2698015003602a403682a72562096c4318b868153006405581110f42007c3c484b509660db43b5802100d60e7c26f84d309b212c409e820b04462674955825b0bee038c76681e704d221e4131839b0152516a00fc02100d6137c26c84b1003e082c11192ab0bee03f4766401f89623b3c00a801b073e01b400c801f02064e1419e869518ca1a5c0f3839b28b609c43648565152d02ae010806b09be134c00a801f0962089c110821b0b8202d405581031b7601ac10d8019044e266479c870903e902ae010849b00d6086c110801907ca005400f8789072202ac08240b5804201ac10d81451439008600c802101fe008405a8b8f003201ac21e826501ee03bc36e88e1102e263c2d9844e81ef10f45c787f1090a16e43e489f1089d03be035843d04ca00643c18b8f177203dc60f80ef0bd207ca07bcb9d075d03be0898b8f00d60a4c14c885310ae516c5dc84351949028644387f50211008600c87a10962353c25a84b30a621eb43b58dbb016a01ac00a801b010a0474010806d17aa0ab463280088043028400c853109621e846a784b509661eb43b5806b016a021408d811d09c2137c01084270fb220ac766882d10f21ec400d84d9003e03bc0b980af029a38841738e5f03ce3fdc0dc8a2f14561b2451440ef9aaa046407b8bdb03c9028603580b5010a008419f82db0479008600c87a10962353c25a84b30a621eb43b5806b016a021408e8dbb0f62005400d801f00420cfc11e80c918ca028415e90e300da04e46d3402180321e842588d4f096a12cc29887ad0ed601ac05a8085023a36ec3d884e109a6008400a801b09b203bc35a8c650d0e01b41428129029a0b24200933082530b44077c53100321e842588d4f096a12cc3d6876b09b226d403580b5010a046c08e8dbb09c200849e981e7047a3fdc7828bd50e6e1a74164840508024aac3418f8b0336068407783b901ee185c0f0839b28b63b34364825e823b01ac2708021101a1f3c11e833f0591046e29884b1003201ac05a808509a61e846a784b509661eb43b580e3059608f2071c6530d6902d600c87a109be12d4259801f096202d43c180e310e2221c6a7876b101a1f3c0b880ef89be13642588dbb182e4f4c0b140e3971e046c0718769075e08146bc8d210e4211f454540e382362e3c00c80b50f0601ac00a801b183e0474071812904123f741ab8afb00da347498380ee81c73fdc16f80e284132e3c00c8129089e0c0c0f94129a596006208ec06b04ca02d400c8783183e2e3c094811c83e72ee4a2d8855052504a605a811b00321e0c035801500363f741ab8afb1fbe01b208dc0b502521b6408d4129971e0ebc1028d2108fa283a08dcb8f003202d43c18c1f0236047650c8a0f10aa287a08dc7a10ff60b4425540b5803202d408d8113022211741f2850f05ce12a208dc0b509c2137c26984b11d9e1ccc36f86390236170c2888fc91bfa0b7405a411b89623b3c00c80b51b76005400d8c6500da4aac3d684b30a4e28442a58a12816b12c476780b5023600643d0806b096a12cc25887b10f5a36ec9e9812904120c9c05f8737075e2f543b581f31f16085c11284df002a136400f8617023a23fc7ce4225896238846dd80190c423b349c28139237e137c00f84b102da397c0dc8a08842f4aac26f84d9096217d41a0889e841304a400c80b5023612c40358dbb27a6079c3d687b10f42137c26984b5002a12cc00d84d9003e08f403c8b610ed607cc3ea80871d5a08242e08c170bea23fc766810b04d2434c6aa889f0d2e01b2104c4e109b2224444a86890e3a283c19784770d023a3410b870c83e712c471080b509c2137c00f81710fb220ac76681e3010e2ec472f412980d604a416c823c82c717d476681e304d104a62048019016a046c258806b1b764f4c71081e70f5a1e8425a84b309b20c9c05f8737055a12641d78bd5087e1dac955833f05be1d547c583f9136a3fdc34e8683077209ac0f08bcb1d9a097c32285e31ce60a340d98a208237006407fc06b02260d2c08840b5896202d46dd40ef947a0a6442b8292816b))) (q (ReplayFast.packedGroup 6 0x8d43148f208a4f3d6c1af44d99f820d7a225ce2b1be23baa200c7e308010d7e0778dc485331f8c8c0847b034e46ac20b426b8366112a086c6b10e524a5c273821704d62e4c1af40ef85ba41442a1820901de4964775852f0a4e14c481a88b511d222cc7b6802b021a150c14c80ef24b239a40d58f7f1dee13641af4547a4b23aca2a1d05101de4964771852f0a4e03bc2a19035116a3d5c92c8545a16a39a22a1c52f0a4e03bc08685431d3e01fc45a8f57247250247504543a4b240d445a8f571dc648e4a048eea8a6303bc92c810d01723aca297c31d01dd149e0779259021a470474440ef821a353c0778e99021a37f40148ecb238239fc03e88b51eae149c85a8e5e8a4f37f429394091d99149e0148ecb238239fc03e88b51eae48e228ac2871e350e66235900e821b0b740864213826241f2086c21304120e64086850fa4b238aa086c3990426043492c828f9c1239a48bf8eea84270e6492c8ee307321ac410984eb172a15cc174850f24b238ac759828f1cd206a43088f4112ce23ac1788905010d0a3e17492591d6613ac178828f010e3bac0d98607120a239483592ec84270e6492c8ee30426143c1cc92591d463824734803112d601f2109c39924b23b8c287839924b2013410986c31d4635c46b78d731aea3824018807d116622d47b6895311d23d5c9768eeb0a2e18447a084b90b4615e42bb86470c7e24cc82b87b5137214cc29e85151c9a00d4a059205077d1456308851502622d1c3f545218af6504a28ac3770a3204c40a5450f8732084c280d2591d11139647288e311ae22ec93f44e18f6a3cea26fc03507f10e661098ecf1d320b7473f8e211bfa0e641048ecd03660b6c04382d1206a22c4756439985b637f473f8ecb00fe22d47ab84df0e52021c03f88b51eae22dc8048d511a9a1b0c37085171e823f2430985790aee191c31f8ed5126641a41cc89951d5a0bd439190ca89bf3b2c9768ecc89b318e48fd432f865e0cc2269c37717b912ee0148fc9049a1444867421385ba084a25accc712c645a2259ceb91d5e4e8475844b18a3e2daa18ed2591c11084e109831d021a49647048ea31c5639a481a88af1be2082477544999c5612167758e6903724e6a18ec31d042649642428e0924b212647718ef70a2e183c81c91651cd1121692c84851c12126692c8ee31dd6125628b85750917180c687431d810e084c92c831d1c123a8c7718ef70a2e183c3f193b8863b084c92c84f9009a1ac439592971c1235c4771851700fe22d47ab90570f6a4bb477588a50a7a39a480c857b22b245d2109c31d1c420b6c6fe82091d9a01fc45782131be2397a109c4f30b8e01fc45988c902f616247c78545091600d409e91892716069c9588b85172e010410980688917021c74c8e4502c60ddc28e8be10ab2000a18ececf1bfa01fc45a8f571d96145c7e48639063a0d1616d8086863b145c9768ecd063a4e4c76a431d89fa354c6a787290d62229430d93d9105e397c140857b0b421f6c18e902d0dbe072c5c8424f820a093c143834488cf0ddc2334487a622397a242c72b100e4ec2240c273056511a61ba83788533139c2c4829888cf2e840754463806e04f48a681751976071481d4451806a45aa227c4790fc641fc498833c889718348be44498052009c71f416389ce0e543ca880b0b8503be0b184e705b603ba222c3f109560214583443f85ba381a15cc1b3057110e627386df17a216ea21ac37706d510be6848d050ed504760e1811c885b443c9b7442b81ae05d48db441385160ca44768413083624943e283f288431454290895a880f181470744039e7e3ac2200c60f0b3d0ff623e908087f3035c01143f1810e0d049ae8e7687df0e240c492a687d71f8486343d9806e035c11d802287ab139c98743d38a4a487a1e8c8430c490d7e273872b06bd0f3e20685a0879b15ec79b42518022094207bc0f728b10eae06183aa8797447c1628ff48793034407543b78b0e085a1d9c38322350eae0c5837316fd0a8615081e8873f1ccc9d4439d8fe6226a1cdc7e7279a342a08dc31b039a046a197c287065e43a403643998d6226021c8c37717d10dfe00290a086f71354268883703a217fa1b7cf8f19710db6276826486cf0ef41db81e120810d96280826882c714043588729252e058a1b0c58904490d7e35891a086bb160c134435989d20d5e35e825e86a711dc9a9434186823ae423d808684ff0e9c13f43518b0613fc10b434f8da63eba1a6c19f08a10d2e1ec838c867f443c6ab425b89fa096c19f4111805a04421a4c00b1c750d1e27e929f207d0d160088d4886870ddc001434188ee48ba19fc4fd252e3d2c10b433d86ee1f8c20d433b90b642ec1ee92cc863f24743a5431580ee246a181c3f725cd095627e825a802b005412a4301802a1dfa177c015196d0bb600a8dfa854300544d7429f802a38ca13fc01504fd049e00a8126822f005408b4273802a09ca13bc01504ed095e00a8256853300547a94293802a12ea147c01523b50a0e00a926a84fb00548a0427b802a4482030c01500c109c600a923684d700547814269802a417a132c0151ed1098e00a87ca84bf00548d4425d802a09ea12dc0150b19094e00a8252844b00547aa4217802a1392011c015004505a6417862081df005435880470a023d4c18f90d702d2412c31a87110e2e) (q (ReplayFast.packedGroup 6 0x10849d091231bf910fe16b8db0884301fc6ea44078c1a03bc7738e0d0aea1f8c8b9422781a6210c0778e8d103e089c27382d11cee1c7c16d808709560fc41efcc9d107e3ecca2084b2844f03bc746881f10860c2431182271cee1c7c33282db07e1089e1748e850aea210c1848deb00560b6c21040f181e2312a0dac4ab0682323208ed05d003a17aa069c84301de034c0da811d1dde0b44758871f044e05ec6ac924705b6021c23c8bff08ae129c1f283e30c5e0f7c2b385af1841089e21f8e6701de3bbc758871f00560b6c043847900fa22dc45790091e4e370c76680b709f6424491e8225034e0bd42b9906506661454725411d836a034c1138cc51dc2381c01582db010e0b44758847900fa22dc497902707da0474725833d05f30b5c7504227836a399c21f8ee105b6021c3f18843200e45ba0dac1b505f21c7c42180ef05b6021c16b8227107e3ecc9a688391f4a0e942034227810e11e438f881f193a2d741138609196112ce7d283a50eea1532203c74f071e153217cc2d101a606d420382f91d5a139c2ca881f108603bc27d82db010e0b5c35b82251d2a161c41c8c3303161e642d583770cbe1b7a238cf3d0afe3992210c637010d101e06982f9080e438427d83af01de0b4431a86b7044a2e4c99187f8880f0b4475642f985b60be4168839185ba37ca17cc087108601e416884b28423142c11241cd816e20fc96281cd0ec906d606980ef036a0b6c1088ea705f20b7470642f9810e11e407786291b92021c17c8031206a0ddc459836b11920fb46ac8e6d0703034409b421181a603bc1088dc885f345dc7284211a11e3bd20dcc19f094d06d607782d11d6d034e07782d101a63bbc7148eb105fe1c7c16d808708f219ac21f4135a22e370a069c2dd10860e4440f86510e3e101c23881b91baa0b6c04384790c9e0bd417e82f905b6021c35b80ef206a22dc45788b32012232419c828b01a6385c0bd85890bce2d9c9238b5d04223272069c07307023c9c278903d0d5a04d40da80d3240d04d66ce8cf919fa07b445688a711a2108470a8135031604f45bd442180620ddc068842101d5193e38f82db010e18b46ea45e78b1205ec043824501de413c9cf8e1502c6179a316d0351ebe2eca0dcc3910ca2101c238871f09e2207c42182ff03760b6c04384791cba021c12280ef034e06e46f0817b0b12413c9cf81631bb2179e923864e88e31c7c33b82ff05b6021c23c866b05ae37ba203c651072219f416d8087080e389c9d08dd4880f1c7c40f8843037638142039267139241ac9ce41bb85fe1c7c278881f00ba40d47b188b7115e0a2c1449009132222ec19b85e70df6496c238879d0c5a19a40dd83a08cfb0b6c04382d71bde4e8474f467785ae386a328c391103e0b4442182d70ca20b6c329cdf31a7a38741d784f101de01fc45786b7117637c472d817b0b1208942818db5009a19dc0d381c5013620fc17a8b67080a194c8a691df0a463d4426f4653810e3a543298e408cef16240bd80871d2a03bc827939f02c63904923837717d919461688df31d5e4e841a2439185a203bc75b8e2f1c1a0b5c01584f31d4e40d445b88af11e222ec33b82db010e11e43288df11cda05ec2c482250a06013421a81a7170a026c003867d06563bd41c88035027a26c42154391810e03bc7538e5102c60e4233ec0ef04920ddc89c84df1ca110d6827939f1ca20fb421a467781de18a41a2466ba1ca01fa333c8571092106a332ccb1269a323232fd1b318e9197672886598a3a40d48e883428cab04f49cb912a8ca705ec2c4837702c62fb2328c0ef1b91193e1bb8c748c6f1f8c6f146298c523b9a31ac6351d65159e5bd8c2f0ace302231ac71f1de905be0bc816e8c5f30bc4278c3286bf0d7c4328853186d18a69d08eee8b932c5c31488350b9118a65a083291651174627384e30b0e161432786de87bf174461741cfa1c24e420a6c1cf029903d642e80f4856b0f7c15a45eb8ec217aa302c4f70e0d08361068aac8bff13c495a45f5a4e240b20f8c02f03e117be03a92d68bdb0ca4a2b45eb8eae506a2f4c0ef27f1013e207804e8bcf1c7c7a745e380ea1d9a2e8c7a91871173679f8e448b973b342798e208433087410c806e8b930cac591458d84a24a9a2a6c4790a9915f610d82270b810c262c6857d06123a1a2d9c2b9273238622d3cc5318a22114627459f89f2013429787b51e3a01b22ccc02f005636422c6d3c11d1d15f630686051d09157e5ac8b5d108a2d6a2adc037094a422c8784169914605a444d455380364eda2a7c41520ad153663b8c6b081e326a259c4b31be5152603f8e0e872f2ffc5de832917a503a61cb80e9168a2d0a115c22b285208ca2a1cdb317c514c64a193c51966212c647452f8f4e1d721cec39d234a226a0f5cec703d617c41404527965a2ccc206841116550aae155905681df0b5c07744079c0a101c70344d9905e186c450430d8f1a0c321afcc23109a309a11acb65174a159c5d7410d81ae00f4a08810a81df0b7408680ef1b61043608680ef1b7504360778d9705b60d7c39484f90d6219c47d4945501de08d466d810c846b021c1af87290ce2457c07786c309b2149c0638db5046a0a1c6e0944521bd08d681a88b720120bd43708319066a0cc423c8723132a25e411a8b1f05620f6c15e8b3108162ce211ac66b0cca) (ReplayFast.packedGroup 6 0x11dc7138e5d05fe3b9c92c814f18aa434c64a44b3817a3b8c0269259225a3b9c72485290e3a14745a4445d87de0024071806108ba12cc9c04501a4b238ba25ac2eb010d12ce2598e191cc225942fe90ed0a1e38ba259c57500ea13cc2699351094f1404746445d85aa02f49c08575009a117492c912d090e1c7427889e726a1121e2ba8ea71ca2191430184b488bb0e8475143ef9d96038c03082d51d320b641e8c0870743145c7008963094d05be451845d1131038e0718dfd01c63b2c071806102de145c259416f80c215d403f88b51eae038c0048073115e22e40b7817511663db41d083d11d3238847228e011be2121a1e8c57500fe22d47ab817500fe22bc7108e451be2118c72f43a181c636ea0b7c5750b962552093c12721c5038e0b78061074200240719259069237bc6ea8e05198238321a4c00900fe22dc45788b3116a17f47b68f570b2615d41e8834909e617bc28b83ee8b273a7c9168ee687a315d41a484f30bde37c4a078ea71cda05d470093111ca1038e70483a101c63b8a1d0c16f009a018401b859324b20a9c0af93ff001208f409e82230a520e847028e0d197e180c38e8ca6874301fc45b88af132222ec1e883a109e2166c2f7459382de01840048e09009a3b8c1ecc07f115e164c7158df107b239a22c9c57500fe22d47ab88af1c56503c72681759f7a147c8cb416f82de365c015807d116637047b6919b1b6105be030816f1b2e00ac03e88b51b823d5c169934f1b5505be6e284ed00c200246cb8073005601f44578dc10aea4d7c0b7803d19be336c6ce8dc91be2503c3da84f90ce219346d286a51f5209a406b8175200647242c9416f9e7e36820b5c3fb02f205bc0b584db082a171200fc77b003d166e68685cf24b5159e2ac85d286df44041b743998fb60e622a6c353004e469c4724459882a116408545159d3e0ddc72444eb9eea3cda13acdfd0b9a3b2a010c61d10120082050c2f326b6062400e810707b60acc13a80a0892712a4771419f833e124a269c1b3242512ce73f847b1d9512a679f8e4c894f15d430187e70b350446088938088f715d4a0944599e66040a22ac1311b410c261848b4e8843230c98444078096012480c43ef9d1a3ca4773434980e6386c717834920690f7e74f8e271ec63b9a1e8cee71e7e39421d0ce151e7e389a1afc82d11410d26278872e868306a448242ef817a501a151c5250a460bba09ac3491e6101867758061054604d40048e291dda3ac46b38d6b1c0e00ac03e88b7115e40244c888bb07a209be38e86a705fe13d495689f51e92343492d92650df209bc78c804308aa0e82151cdc306be3ac40048e291d0e3bb41a08eef05fe0a8c16a8ea085471c749168989120e0b64151435f9d6200247148e871dda381c1af83d187a23bba1afc02b00fa22dc80485fd0e3a0bfc91690cb06bd01860048eed1dc20f7c0308dc31dc202f41a08e291dde13d4758871d00ea0b6404393511e7a05dc57c40619b860f447778eb11dda1c7477083df00660fbc75082a71d9a01349ff8e871dc2188428b8611194e14a411d806087df384477643df801238a47768eb11ace35ac703802b00fa22dc45788b90bfa40244c888bb07a23bbc38e92f505fe3d2495685e31a1a496c3ee87e524ca010c022863b0aee11546d143d18682370a1afd3051d410d0692c8ecc853313e4012826884c722f492d41b5916a3d5c2ae85a082ab04f41f7412d85ba03c613180f101a6210c0778d6b1dde359c7438e071d6201cc015871f08fa0a6427382db010e12ac03e9295168222dc45788b517fe03241ef82d7201224bc47488211d420cdc14486ef0de6245c2b982250146312c0aa81510302392c1bb84130cce04b410041559d0e3ac423e8843010e399c0aa84170c4a21240da429981e2034c74382631d6211f40778eef0e3e210c1848623191a49e4610426385d2098c07880d31d0e381c16d808708f60a6430a807f116a23a40fe81a7209e4d4c725429981e2381c0698e8705b6021c03f88b511d2399c8598e87034e06a471491231d99098e17480d310860c24078826306823b84703802b00fe22dc45a892f11d23d5c17380870fc6184c6f1851f0ae6392c06b82988683034c0788e8684c7034c4218623061203c40778e8705ce021c0d0847b18422ff49a6835f184e0f942548459179a1bac77740f185ba03c2113cea709a63942078c2d104c6139c113860d01a6210c0778407103e03c416d808709560d041ef83d11be50f7e421871f07bd0f464218341095616241e880ef084103c6069822704c60b44203881f0c1a210c07782db09560d042538df31bc21c7c0d5866501e23272253c0d3044e098c168840705b6210c1a084f1103e1834077802b00fa22bc4a793491cb61c7c3128664880f03bc2038e0c8843324ca208fa50871101e0778eb7080e39b423e860d00fe22d447481fd0402069c82781311ca1101e7bf8f9700fd09ae3308dfc84c7089c30680d3108603bc31182db010e11ec20381b50956129c3f18421273a324427589671f4a23ac6498ca1103e1e0c40a826304d638bc27d8ed2894f3b9c38f8eae884311ec30688430aea1f8c6488fa51926207c8b98e0c880f0ba411382db010e101c21080b91b8110867028e2700fe3e5c1354407880e13c440f860d0aea4e744ae8967129e22e42eb81a70366)))) (q (q (ReplayFast.packedGroup 6 0x2408c811103c616cc70b828f05aa0464004811103c616cc70b828f1c32386c30582d9010e241419688e5032a231c1aa8e14865b11dc4828ba31752239444a8941175e158c700428f8afe002470c823d1baa00ac03e89bf116a385457288e9032e4fac04341118012046414781131c2a044416a8e1a8223191497c851d128e251447888cb02210a3e08c8009047a0a3c71094071c550a3e0048dd5005601f445b85fd1c3648b4717850f1c41046614782d502310cae279857f07ed0a6615393fe8427393492c8e5082330a3c2748033001204648068f6b011a16cc0cc864d05320cb4043871d24b2129c7368e5108ee084a08cc28f010a046214cc14f262a0a6208cc28f023200242d9832d03c64e042798bad0e3a129c1f192591cda15fc19543f789ca24121f1c14f262a2eaa196c4f31cfe397c2bf82d9010e0cae272911082330a3c01984f30012060c2c48113065604641fb9259065a1c742288e8c865b00cc00481130b12060c19683e287ef00cc00481130b12060c73f83f70e3a114616c8227a6ce021c869838d08ee44e4113830119e90fde73f80330012044c2c4818309e60cb616c9367034e021c869838d08ee44e472e830119ea0bfc113411986560a3c0048113030613cc08c925907ee1c747468ea71ca206cc30592f9026224fc4a288bb11d2026c19681fe87ef0f8c0d98bac87c739d471c84b31d190796353843a82330a3c0c1881b01ba036c00b931d065600cc00481130b124f2c2748e7f0366046440483f7083e4c0c324852d0f5a1e4412c4119857a0ffc16182170a0607948878119107601b2195c28f029e4c54767832b1a8624a2195c18318510a3e2798009047a18bc01b816103c616cc1478b0f054e44bc580832b013622f4103d0ff00fe37f20b0c009047a0f8c01b8181030a021c0b082a7225e39fc0d98477047611441809367040e07a42adc4650b9111461538b0f16022c1c195801b1e2a2c0c7a682bd002e369a0b0c087047a3b3c0268e89036611dc7e9816104762c3c58389292676156a1f1c63707c63b3c0268589006e11443308df888a316247bc881b01b63ffa1f1d34b0b120a9c1f1936708a235547a6801700924912228d367220207a41dec3bd08a10f8e15385891ef2206c98e801701b63d340a483e30c9f0af42e4462f847a0024317864f03c616cc1478b0f0cce1c741799259032e3834736915b1ca1193e0c282f28c5f08f4004864f0c5e078c2d98b0f0e3a199c92c8e0d22fe39b2333cdfd0ccb45fc72f462f847a00242c4862f009a1984179865f229e00446fc4661806a3de488090b88c5f08f40048e990c5e14442c486510cbe4d9c6aa82f310120fec8a7924d16ce004400b8cf71706019a32fd02f05e519467bc9101266e07a2327c23d029e4c5457b464d830616cc0f190c08c6f078c2d98ae48c5f19147e48dfc8533060c0f185b300b30214586402580b2372c02c80091b3a038c02c8061004a0b540c784e909e601d430e8db11b760a646e4871d0d4e459c288843a8c2719bc34c402580c2038c309805927ee365c015807d115e22ec45b8991201213cc30e8cdf19ba336c66c826f1b9236ec012916105ea0c648e5809b1b4a069c0bd8f8f26f9184e6e280598012038c88b80591c1e361c6c58e31005601f42cdc8b7115e40244c888bb04de0dbe77e8ef706c7496476a40598c26038c30e911700c2166c01b82a706de0e2c92c912f27fe383409e821504421c743538dd900b200bc28e8637266a332c31c83628717445c6fe436f854e00dc30e9117001218bc38e836f225e4ffc09e821505a618d21b7ce2105a600ac03e88af054e00dc6f88d4f1aa63b4c72f864d004a05ec1c58e450a3a3f2431c836f1b3d0e2e0bd8037027a4ed49d2938b071644a2317c2a7006e187488b80090c5e44bc9ff813d042a088402c86350c6f2d8c799852d0b8a161426888628c6b00dc15393ff266a3f4c66584150c7217149d68fc88c5f3884169802b00fa22bc45d88b71322402415380370c3a37c43178639177635346a88e5f04de367c0bd85891da60dbe76186a30d3a31b4339836e8b37184c07191170012018431a92590c6e37546f78e0d00ea13cc360922d12fe22ec4a8859a8c6f038c88b80090c2618d492c802b00fa0bcc4598f6d116e264430e8b631012126c288889f1c0220747538d0d1c3518d6071911700c237f40048e21005601f44598f6d115e37c474c8e5f1c024be4288914d1c8918be1898fc90fb6397c288936a8c27184c314c0091c55184e76780e30bde445c704854f805601f445788bb116e2644804804d1ade35cc1378fd30a9e3bd22f7d117262a38247e485cf8a222d8c17940e381c63b9403080e30b9e371c0048e2d1d1617bc0d986071da23bcc92c8ef9289222fc4748905270117be74580091c5a382c2f5c5170de9173e03080e30b9e371c0048e2d017a3b4402685170bce39ac0bb93fb09aa44e426f93ee8bcf37c44ae92ec8b9f018407184951c15173685690348b5f496477943ef902e2d6a071c0e307de3702071c5af05aa038a2e5c0091b3916be071938100c20fbc1d08db08b2702f409e81870a0d12ce353851d0875121e2ba9351090d11767ab8bd887df038c03083ef08ba0b542d580091c4e13cc2598e8503663a7c32282d90b2516ae38e8ee324b23b9a2c9ce85010e) (q (ReplayFast.packedGroup 6 0x33bc09481c182ba37f2094ce050c06145c7068dd500ea04a429481c105ae37bc6ec8e050c06145c2ba84f105b6021c976837712ba25844a7891711921b8c2b380028383376465382d71bde0b6c0438377181231bc2cb8218825304f401a8e0519e637f49ff829d0252179c6f0416b814e38220aec047016e43849b94129827a00d497f938b038a0704a1140a782ba01840b581c922ee029c13a8ef0814f05740b581c900c245dc05b82751ca6029c737915b034e3fea053cd891b1a011c05b8d5926d2070c00880db014e117c09442758c3a139c402927121d618e47e485110a3a16ec6828b928393057405b81c91dc245dc7258ecd09f6424482681a71cce3cf44df41c982d605748bb8047016e09d487084fb21224f6c4db93e3039219d48cc937082d73bac0ae816b00c2139c07780b71d9e4f6c4db84fb247a4244931850b130d05ae0ae91770925057603080ef02ba3ae477e8ef11c6200ac17f82d71d5240d445788b31daa22ec464925b23963d240d38e6f000a4bfc0b58e531d920ade28e910282bb057469c8d3d1c3a3ac415b8eaf0c3a139c40293191cb63acc68d88db0f310ade70e8eb31d5a013479f8e41006a04f44d8829905b610ac2f38e5a82bb0adc0ae86b70c3a201493891a30c7210e47e48b930a2214748b88d0482bb0d7c0ae8e291c4e180c2ba8e270a2e343a0aec2d709ea0cb46b58d671dc23a840158517206a3f2445788b3116a43fc323863f11763c9c4648f5724b63d240d38005008a010c1b78e671e7a46540ae81b70b42343c35785690aa215ac4a582db12b6021c453840f081a0a2c1eb436f9dc2145c97f82db1c96440c043432d85fe0dbc238832d1d3e399481a8f2b23950dbe01584951d3e40d416d88af1166021c45d88c924b63d240d3800525fe392428a813686bf03bc77384951ddd0cb628b848a856f03bc1968ef51c563bac17f861d09ce201498c82b6865b38ac77580ef1dea3b8c19682ff0952118c15bc2b71cd10cb677184a91d4604f401a9035115e22ec6f8925b034e32ec734432b853a443c80c835f12f6184c3b541fd9c5e39b46f88eee82ab05bc9e8406583021942030c061003a3ad2030c061003a055419581fd1d723ab47578db51cee002470e81b300ca396c2bf8eb324b23adc35385e3123223747f9406580120ebc80680651d6507f60048061003a05541958e771c3a34dc69d938109e6181c2ba8e6103fa2574353940e83fb06cc2ba8e6112ba259c45d894f281e23ac8f290af0136175c35581fd008a497422984748657018400e81551b6a4e04164d1171d5e0e84147ce951d5a0bbc7594185981e12fa0aac28f003a01840aa8db51be608f41648e77001238748bf8e5b030a1c547204185830a162433042c99cee37cc75786070aea0024015807f251638746f188af1c8245fca078e5b0d8a05fc57c4155803a36d400e828f1d7201846f982c916c600843c38ead06022d8c2888fc90c8a171474a841502aa3d92180c4d109b6218a164c0091c3a3abc28b857500fe3f2445788b5281e3d5c3638bd885631e94261428f803a01841478009047a37cc70e8e77237201046da8eb302be0bca147c061003a3ae41478db5001238746f9917f1cb605ec03f88b31eda22dc2fe861d1d5a3acc92c8eb70d4e0ac474a8037280e009414c42b196424e8c70042a1938a01fa147c061003a00240438eaf1be638742ba87e700e600ac279807d115e22d422e8916841740244c888bb04dd058614a859e8223182c1a940e38aaa3052032c2d9009a00cc88b8589030644e40118301082a03742e28ceb264e13743d2866f00ca4c7c1649367053d019692c840507fe3ecc3b5910f0f5a20049ff883b11350096026813d02f6187499a93d7006e082c03282211f2a4e7c12890bf01ba49443189128803b038c0308025003a044416c800902c239ac7168e8b0366021c113c60b0655058608882d51d4a002408881131c9e38b474581b305b2044c0c1808708ee0ddc0b0936721a60e345ee416183064c7c5cf8ba307fe0452088c0091c5a3a2c70581111d4a0b4c043802b036611dc03e88b511d2418a088ce0b206a22bc6e38ed111765124088401d804a038c0308ccf001238b4705802b003a39ac03e8df1115d00766e38e0b001238b408f801d034e00ac03e88af1da222ec92d8110803b3e54067801d209e393c01b802b00f622cc4648ef3054e14747e48d4501d5047e70580091c5a3a9481a88af1176197c0d3925b02333b44088c5af1df1009608885cb004a0444071806102320b54030811102c201840718025022200246d5858902322bec08f9367044e0614147911d08aa2b62147d10119ae1d22113c00926ce2bec6d5808721a611dc11d822708aa447456e42278b1200f40c091010541047e6d581b3209e11549f9411980122bec08f811903c616cc6d58f6b05b2021c23b8b0721b2115456d4119a4aa060c0088f7b10364d9c08c83b905620b64869864e823f047c0b0cda522fe365a08fc00915f60bcc8178119023e453a08cc1e9257250b42ad411182320b5408c80610012038c01281111c62383c8bf81611cdd0466030800901c600940888e311d1e06cc75481191c1e0b6425583f1044e078c2228ba2844f00cc0308e311d1e06cc07185890306044c25583f117fe2e8c38e822682331914956836e8223) (ReplayFast.packedGroup 6 0x6dc45a8f57115e3c9c45d9009009a13dc297813d006a186c8e1857b0a2e16843ed9025097e01b429e828704f2072467d9019062238aa0e4c2ff1e920cc4002840d210906fe1458330836f00ac03e88b51eae013427b852f0c36360477385170af6168477a87db204a12fc33a853d20320c4207fc02b00fa22bc45d804d09ee14bc780813d006a03bc8e18e171cda344c732851724b63f2473481a70c72409425f806d04c24c8c33a85390d1e443c80c8833073900968e181c9005601f445788bb1e4e3b4c765857b1c420bfc7a48041000a0092039cb211f91004605380111d7237cc75a802101fe01ca0c2c2d31d2903fe2c18eb91d5a13dc67280ff1c8201ec4598f6d1a7a34e428e8e011d663a5481280370cea3c7414c40ff89ee34f469c80ff1d6501ce75a8eaf1d5a01cc099ceaf2386387475b84f50d4e40e48ca8e5a80e713dc75a8eb70d4e34f469c80870fce01cc720851900f622dc45a8eb30bfa3d5c2e286cf0b42409429e86390ae619d467283bf0f620962039ceb50fce470c70e8eb709ea1a9c0398f011cb615ec28b84ce8043151c7564011814e00440108e0e81c70b4c6f740218c36470c6ea8e0b1bfa013427b810f1c1a1c7417f8133093606142c1880916c606440108ce5113e2f4c071928f181e13120c2c49b1c1a1a9c27b861b1c0a061465f8e0d0d4e1c740268529087630246f7817923223f4a0c2d1c31baa13d409e8f01031237841168315034e098a099d1c31baa043c70684f505fe382c353871d1bfa13dc026861b010e04a4702858319ca04cc6ec851d087638246f7803705320a9c0af9025044208549478396826700d409e818b18422dec5e9856105e615b41928c09053230bc1d385250f7104a6353871d009a43b44bf895123061be2087c31d1bf9004605391c300223bec6c58d871c62166c2a44011814e04a400881b5010e126c77c8ed109ee01348e18e2d0c3606fc727810f030a3b92087c027010e35ec6bb807b0a3222bc45988b511763c9c4648f5720723d2492d8e6b000a011402181b722c615ec07385a10266043a0dfc4f71afa35e409e8189045a072c0e881be836b3be476884f7238638b430d81b51dca160c67281eb1c9e009c03e88af11763d2492d8005034e17dc29e802700fa22cc4648d7d1af214740738fc901d63bcc095863906ea0ddc88791fd1d4907ae27b91c31c5a35f46bc807f115e22ec92d81a704c206fe6dc8ef2836b470c7168ef900fe22bc45988bb11923d240008005036a393c28c80eb01ce0ddc0958ea5006e0a6477941b59df2470c716807f115e22ec7a480051e4e013417f8035027a3c0473580dd8af60096842807f116a3d5c45b90090a2e1684206910b00d9004609480a7238607ac0da80dd1c4e38bc38e86a700222d8c288843b05a6386a008c71d2386186c0df8e150022385c068802700fe22cc46486290a3a374407382751c3500469f8817b00222be41798025053218a20dfc13d03162dec2b58c2081bb029c09481eb037e03720c2cb63030a0082140c035027a4ffa0dfc49b036a186c03f88b7116617f44c8903911923db414084f71dce39b42c18ce5037d03760f581b50c3601fc45b85fd2012264406e871d05fe4a246868399066d037603f88b31eda232427b8ee70b06339406e8e6d037f06fc72880d1004e147497c8ef501ce3a9c13ac12b006e0a620dfcd81009a13dc2978ef501ff03fc2e240dd89ee160c6728d81010e0134297861b038e3c049f8817b263a3e3c82c8e51002203741f68027037e11ac43b843506d616fc7538375052a42346cf41bfa7e2033c7808e5102f6071c043861b258208bc0958025220e03920dac4f7238609d471781b5037d0cb60e38179045d06fe043849b0e3a470c67c8cfd0c36171c0f6807f116e22bc45988b50bfa3c9c46492891e6a1f6c3f287dd113e228c1968e170af6038c70a80270a3203449369163251603ac073844d078e155409781bf0a0a237c48689330c7a0df2071c13d031208b45bd8c210be2038a196c5951e0205e4939852b093909d60da80870936186c03f88b70bfa264481c827505034a2483d8d0c84eb01fc45988c9036a021c24d861b1cda15ec13a92851ca109d66c0804d09ee14bc09e8189045a072c0e88db91de906d63f3807f116e22d42fe8f5721da09d40da8e6c84eb01fc45b85fd21da360445a8f570fce013427b852f0c36163c0e38f0124e633942fd8e510a7a14641cd85a1271a133436790250c72086633a825910e217d20f5c1c523863882090c1212021072672f8f011c89071603f81c1916e22bc804899111763b4c6a68d5104dd04a609481618b5e3b42094c129014e070492c80a70c360d1c6b88ee3127a26a42f781cb006e05820e0d1c31d9e2294417861b068e13f46a78ecb127a05b44d481cb0d7a0a0486281ea8253029c417861b025249640e0849b09b245d492792b31006196c77985171f9218e48fe93148383029c09492591de6021c05388a500fe22d47ab87e70252496473481b58af641e2094ced1114a04a424d91750fb6397c2bd807f116a3d5c2d085110a32391409e8189268904a645280870fce397c03f857b036a13aa053c06105ba029c0948df282d7451c25c412982d6029c03080ef19de383c7038e0d19e604a468d818b02f637646f08ca903823752094c0ef1c0e))) (q (ReplayFast.packedGroup 6 0x167208cc2dd001b058416c800d1d6a00040bb8161001a3ad400091171d5e1f7c08c4161801a08b40b08185046f390428e80731be508b60068df302c200340c4813d1d6a087e01a81eb1d663a5414c8eac82c3003475a8001010e1f840b081778e36029e0538eb282c337cc0158eb3202a1a9c053ceb701334964756400d801a0b64006911701323b940538e4f0a3e00044218087102e11e43f185290c1e3034655821f1909029e00080a7222e000416c81871dca210c04388170fc630c2090c51716d1046605e884307dd026600682d9001a02f40008721222e210c043881724350036000800d0132029e0b08fac8133003470580010132393c05380e38a3a4f4c716802b00fe3f2445b88af1166402445d88c91da23bcc92c8ef905fe3d2419a8005008a0a3407540a7a7a638b423c866b05fe046204cc00d006a04f47058013a7a638b47688ef3053249649ff8ea51df20a1c7b1400d801a0484009809927a63854169851d27a6374470d4099802600340908001010e4f4c70a88611c5638bc92c80a680270034090801305a64f4c0c4813d03d6386a009c00d027a00d49e98e2b0026029a006c001001a05dc04c8dd901c61474390843b1c121a9c7068221a4b237f204cc177000200d409e800d0e420b4c6f78e091bfa4ffc92c82871c1a026400388f282ef0034116807f02ee08dc1104219915e22ec45b899120120862109c8af117622dc4c890091a06341c1378212846f01fc4598f6d116e17f491692f9042505de0bb822f80fe22cc7b693571c0108b6006813d031207ac03f8221915e22ec45b899120120b4c10ccd2f1a6641441378ea683d701fc4598f6d116e23c401a8e010a22093a0e4cd631abe01fc77188b7115e40244c888bb04de3b9c0dbd2591d95068e1698ea682ef0b4c74c400d80021c8404387e1001a38240bb8e071bfa013492c84f70982383433184f505fe1a9c8e792f482ef1c847048dfd24b2383497a881f289902466188b7b02ee2ffa006c001010e1f8423c872100fe22dc45788b30bfa40244978f270da21b3419b8339082e106c31584cd0d561c2c1e282fb05ee01d40158145052223d4490823707e603440ac8091001905de9658c210ada30ba0a2c7e108f21c84335831300fe0bdc45b9009125e0ce4528841a824300246ea40a7a7a63882012c2470ded004e14c82f28003029c00080131d720b7430d91171d5e02f40128e4102420bac0c6849b1d2a0cb41178b2111aa396a090c025010e037e75a91171d5e1f9c72080df1cb615ec2588b21051d037e30d9117017a05dc9fd81c7172208bc43b8120804b186c05e813d030e08cc24d85928027000416e8001004a0b6406f8e53222e3ba477d80bd0066021c40b8dd3028a39bc2bd84b10c72191475480131ded051672991171dd205dc090c52925d5037e88b8ee91df602f40c382d9102e374c57e402580020b640538001222e02f401980870b2614a40128e491dca147477180df0b560bbc89785151f0231ba06fd1171d95009688b85930a52186c05e8033004a351c02684f70a5e037c090912f17ae409441984910d1e2282090c517010e39340178ef30fce39a42bd80d10b42258493e88c92319037e02684f70a5e351c30d80bd006605dc9fd858f038e22946e78f471f1e08bc5c880df203220ac43b887d1e121e5c3b586790d7d00962c98517222e14a4767861b002202f401980250fb63b446a78d531cbe39142bd84b10c7219145eb8e99074a0a9c0af905306f10096043861b1da2397c72287e70af603440178cab0b4215ac467401182ee4fec2c781c702424122000c0a70022000475c861b1a7a34e475684f71d6617140a290248003029c0008011004a039e98d8dfc804b029c0008e0f00220094403861b093633bc6fe84f71c121714812853d0cea0c42012c0871c0a186c28b8dfd004a376429480e7034630142b48c0b05ae31b46f7837717bd039e27b861b19e633bc2c781c71b9e49cc67285fb0a7a20ac704910f12f64094351866f140d009627b804d0c3633cc6778035027a38242e293ff1362409429e8539200a1a3c19587ff02dd000600880a70002009406ed31b1da9009627388051a9614447e4863921d5000600082db0021000600880ef014e470c04380251c623bf4774807f115e22cc45d88c91e92000400280dd1ca61464075837705ae3aa206ec0ef1dfa470c718807f115e22ec7a4800500823c9c17f8035027a3c0406e8e6e804b029c00880250c36021c8e180ff009a13dc29780e719f6409425f8e2b028b14f429c866f0289039e05380ef036e14a417f807f115e22cc45d88c91e92000400280e71c92147407582d70a29039e05380ef0a2e072407381cb89ee186c8e190250ad64a2c62f857319ca4a3a0e4c517009a13dc297861b1a0a3f2472686390b8a4094991853d0a72051633a9019028a0c420dbc04d09ee14bc30d8d811dce06dc7288fbd1cda3bd431c858f038e49cc8128ce50bf614f410c40ff810e03bc722802700f622bc45988bb11923b4c76585191c423d2400282d701d60ddc74c4025814e021c008813d006a038407780ff004906fe23981be81ff013427b852f027a00d407791c3005601f445788bb01fe06dc0e48d611c4e496c0d382611dc617149ff8db9204a14e441984910cde1a3c1ce41c981fe00ac03e88b701de) (q (ReplayFast.packedGroup 6 0x1c64204830116c64094288868d00260a040714093809a01fc000873d0c3a1da4043809309ee160c81f81b5097e339410c853d1b7205d2049c8af1e4e0004094809302ea0862049d1171c9e3bb408f809282eb22cc7b692f9042504a60268035027a062c4d88281236e1a3420a93268233070403f40ab8a0608942c486651d99024e8d88e6a80db012c00680010e32028439d806d0107445c704406d900a187427393191d9e013498d8499006a04f4036404b8002003488b80ef0e32012c92c80a10c3a024c0c880831de5024e077911705e5020e98a82a11c11012e00680ef00963b4488b8dfd010608bc74c4083832204f40f58e988097000400691170e32021c0258ecf0e5a37f474c864506261f8476a404b81de3b42024c15d015500ee048807c804b3cac92d4011a3921424082400d801a4b3c00682dd023200440128001108606dc39e4025801a0b6408c80010022210c39e9259001a02f404388170fc60094153803b024214a45a6403b817a00043b48f73027a061c1879119002e012c024875b1f7e0c8489b822b06f6187a012c011010e1f8c23c8843102e04640068593024214a464280251d4a393c1bb834b18e1009604387e30002210c39e92591c8a4bac7e780928023004416a800c80230464000801106c61cf2008c119001a000438c872d004a04840948001001a046401280bd00661da4008804d225e01a414e82af0d1a04ec26184c10f4e020c26890190ea61d8428691310726008c0c682c1010e206429340118002003408c80250e5a1c6416c808700763b443f381750c3600447108e5f00ea15ec8aa8ed282eb38847668075090d04a67728ee703ca3a7a08cc00d05aa0034000873b017a00cc767804d09c1009616c8592801b000400688430142009400491c322ee04646ec8e051c0e0b5c6f7844f068904668e1876902ba0d1476593a11d9900960128dd5001a381408c80010e32183c28b82db01de383417f822d1c09046600088430142088439e402582520b5c09480ef0056000438c81191dce389c74f83df1d9640d414388af11660a0445d88c91eda04847248f49004a12e208cc129001a0b6c03f88b51eae183c28b8118828b0bfc5d941298002003442180a10e7a49647658001001a210c050873d24b23b440008719001a210c050873d02524964710802b0fbe405403e88b51eae13340ba82d3028a021a094c001001a210c050873d24b23b2c000800d1086028439e92590e323b443ef81ef062502863a080ef0e7d024645b820b115d0036000876901220034004815d0e663b52006c091001a383c00087331c161cb46fe80010e32381428b8e0d0d4e10ec6f78dd505fe13d403a930526a204a42ba84f71c0d003600682d701423b940e48e2681430004048821d001a000438c873d00fe22dc45a85fd1eae4c1428b80a1036a398c77641c19c42034e0e08ed0801b0004048821d0e320034399805d1dd2362c7188efd1d5213d417f8f630a2e01fc7e4828b051222dc45788b50c7e40244c888bb1eae0cdc7a4925b0086111c48e89c712fa19a437c86fd1cc61abc412400d80021c64069800d024201fc00980e381c6393a009c8b31eda380410c8e1a801b09840008719006a04f40e293ff12e2409428b801309ee00320e2ce21038a004a069c26100021cf4015871900fa22d47ab80d302420e6c97681b51dd9034e0008719006a04f406942619dca3b9c7138e9f04b31914956421da4b21cb476a40918122072e05b91c3015700240778ecf247a26dc9ed9091062e3aaa048ce09012202aa0b0c2d70e7502ae00080ab024214a47678ee31dea01fc45988c9115e22ec000873f005612a47158e4d1dd63d2417f81cb242902ae38c813d006a3b3c026806d80fe22dc804806d050e0cd471582ff1de90246015800101de1d040488ecf009a3bcc05581211c56072403e83d9116622d44648f571dd639344528e6901ff0344940937a81570244767800101de1d0438c813d09f2013401b80ef20ae4094036828700fe22dc804833908d63b8c07f818907122dd422c810710061e1c30d80aa81ff021c069c07f116a3d5c45b85fd002602861cd84b726e902460778ecf012204841dd8fc881230134896813d006a13e4026800101de1d043da905700da409415991cd0dfe0fa41ed80910c36087422c409181de02ac18680a0801b0d247e486451d410006048800d0002034c27b8271001a0b7400080ff001a3abc30785171be6058403f424f8c1217fa0bbc4790cd503fe048800d0002034c27b8271001a0b7400682d70002003406991c301fe386c6ea8e270a2e183c81a8161916a3d5c0b040ff800200340bb80ff0e3e381428b860f05fe0b6c116c087023241b45d940ff82ee0004006871f05b603fa0bbc17705ae00320bbc00d01de024400080d31d4e0b7427b827101de383481a88b51eae3b9c307851702c30b6c08cd38f010d02460488eac81ff0bfc0438bb31206240487f88bb25410246000800d01a603fc701808708f2160c30c9117238603bc08c8dd51c5e1c7c03f88b70d6e24bc21c87db05ae386c04891151c89024630c813d0316024208cc001001a034c07f8e03010e11e488b81190e3e0bfc3358dfc823303bc76940ff823237f4006800101a6470c08c816105b603fa0b0cf011bfa01fc76588b51eae397c2bd85170c1e) (ReplayFast.packedGroup 6 0x378406194071bde461c6ec851d005e01c40958e0b25f2251446591e684470b546d8422181a2479c8ae89a0843f3b8c7448e09043b445c6e2421989ee160c10b42138316084a10ac0011ced084e1b98f828417411426f40f581ea15c206ec23f01b9080e01a912e81cb0ddc015800301ca12dc00582a883fb13dc260829b097d07261bb81c883a3404c86885ba827713a42c481d081bb19d4182828480a301c409d82ad018605ec06e8051091a19d491841ef8a3e026209ac131026907ae28c8fc483a3060c2e041cd96aa132c59b41898186125c1148189027a07440e6913c83bf06a40fc41cd802e0eca0e5c8050c3a16ea0e4c0d127b907160ef831b22a507063ed8512837b1b6c2f941b984d2161433884f9253a25220b0c4fd02c106d623b866a804b01fc0d48024833f16240c080d7007a44048bd91f322a24ca41df419183b2424208fc511023d06361838dc6830b16d48094175832a0d3a0b1c17d1ee213540844161905e1cb4386415d89d2063c7f492530c32160c27e903f05da1224274825f0d7213e40c792530c323fa42f982ed0a7205b209bc0d1005a0ddc4d088d9119204da078d31b01e1051639a861d1a36128c85f41438f4e0ac2099c039246a0b141fc412983b24614824411f820a47cca0b849e82370fec06b817f25ce0e0c83b4119a45a3f8c92d40e38062390a02cd315029e01645d540df8142188c18440d38a5205f4a0840bd808e0d340cf806681571c7487682ff1312241c86540998fce19147008099128e133480e40a990861cb40304099a4d23802049c04703b20f2c26f409183b201a415e8ff4810713dc8fa404b8c0e012a039c043000a11b495b88df037a15ec1e7908480db115c22d8fc280d3163c80f404b83662de4a2440499a1613342754013a1f62e5a006c09100f5000600991c3016e00043b48049001a3ab2009c04b00260b7416c800d1d6a34f405e803300021da404382c91d6201b439e861b01be04f40c38069080e08ca036c00d0131012e02582db009600340368185001a37cc0c88eb5046e04f410f406d801a3abc75a8df30096004c756851724b201cc74a82a7050204cc2018e4080970034000801300961ccc75c80871be63ab40368eaf01de3adc00087331d720b5c98d8eb1103e194a036c7e30a2e183c7ba85a2809700346f9800d0002004c025806d001a3ad400087190e5a3adc3538ead009a501c8968e951c822c844e5404b801a0004009804b00db026439e404b8056003475a807d116e17f4000808700963abc38c872d0c3a3adc35386cb0c722c8474a8037054e367c75682990502085499a404b80561c643f3807d202a22d426693ae80273acc006c01305a60034000801301060b5c049873d0c3a0a9c01b804b1fa6501c14c82810276085499a80510d0a0942025c04b00d9024e041804b001a445c1104083801a020c025c04b00260b5c0044051809a409499388c12249012e009800d0096024c028850f009501460258013001a0144049c2d3000200dc0b082d70e7a501c14c821504460a9c14091170e32021c99a8f9b0c7218d415081b480a3012c009800d00021da438c925901420b4c92c80ef1de601fc4578f270c3a013427c852f24b21af47e980cf047600dc0288093027a062c06a82a10c7239a422589a9127a0da414a90290b1a0c641c2829e81274f840b6848480a34964452854e80973884025801305ae034c03f404b80260b4c03f88b720120004767872d0e32021c02582f517663b52025c01305ae3b4400986bd20520fb4043807f116e24bc0008ecf0e5a0fac76a4013801a00043b48013016e011c8e1900b0236012c870923d02ba13ec18b80a10e76089477f8f1d0c3a20142c384a100a1012e025806d87160032028c841113a0fa4037404b8026046c05b91c3001a00043b4804b21c248f40ae84fb21220c5c050904d1dfe069c30e84a11f064e6a025c04b05b6004c025806d00021da400687331aa6470c76680b7008e402c76981cd00a2024c0a1813b0151024e8e18001010e0034766802b016e1c6403786a9050e0abc3469369037201f445b88af2012397c9c38ed508f2207c19986ed192d01460008733016e024c0a181b90276050c05b80472016470c39981cd22ee046c3b486d909ce4c6402887a11b1a182429840518d6e139c1df90e300a24e5410187d721a9024e8e180b7000201bc1578697037208c49078b9680db072c009404ba7a6004e025800d000201b400980ab012503760378e47262d02ae88b87331c1e375470682ff0e3237f498d82db1c0e021c5d98901129e25441274093a22e38346f780010e321cf470585cf03c9004e000806d001a012c00987330e32024c98d82db010e04a40558e151c5e386c7188e2900fe147423c8609103e22dc4598957119221bc2b7834281574c6c3998719010e04a403f88b7201202ac75481451d4d02ae043807f1166232445788bb116e402401580ab05fe3d245d98005056e394a055c08700fe22cc46488b7125e23c4457802b1ca207f4777865d1dfa14741bb858902f618242b784791f92119c385836b044a058c5f587db0a8603e47488bdc81273884036800d0096004c1a2800100da003402580130e661c6474c80ab01ba18b417f8ed28027000439e871900fe22dc2fe81190026024c7168e2f1c361a9c978401380fe))))) (q (q (q (ReplayFast.packedGroup 6 0x98c0f78449028a097c146807105a20a3c79f807b116622d44648f5701fe0a466e190391b4903fe28c80fe851f1464043903506ee22dc4598f3f125e23241e480eb1b4a033c6e38dc30b1e1f9c0e391ab083101c61668519206a22cc4648071026d0a36028814503de097c6e0828d04c30b9c130428d860e3b9212fc2d104bd07be0f782818002365a0f7c1ef01cd09e63538087026e0ddc3f388cd119217f449789610d9e106c20c85a10c8618f4221857b0aee15e490583f283df37bc0f7825985a2382a038c12b00e107be1668dd9037707bc043414585023824168814e826f0d0c04340f19a5634a4749803b1cf501460288595026e09e40788e75028a39dc12c807f1d1622bc73f931b11763a1c92d81a7209e0ae20a2cd211a4a165409b8e7f1b56013401a82ad13624ffc09c80dd077e05141688e8a828b348469284f500ea1a9c3229035116e22bc2fe89170d9615cc38d8e8f03fa3a1c81e8e5703024402078c27900a2165409b818b01e200046da8cdb1b62337466f8cd9005600ec6dd8dc72636346c6e181bb1b9503c613c80510b2a04dc19383af03160a3439a8145230e372c0788dba851b461c0c64285a30e36c213cce8900a209e4140c0011b8909e66e2827581861952118cf910f66041a028c27500a208c42ca8137089236c46d08cdd19b236d401d851d05fe371c7e48639068a40d445b90090d6e079c6e5871f176509d60288595026e36ac168818c84a3094404340518462165409b80510892085400082ff1a46347c71c803b1d1601fc28e8fc9116e39fc31c86b72636402416d81e7044604b474740518b2a04dc0288e3904c70b441838e4e80a30b4402882310b2a04dc13192fd1d1509be1838ed084c70b34130c08704430ab4061806f02561962028ce3f0462165409b82610b2a04dc0138263064e0ebc1568d351cea14740378e990256014472c822126363a82131c0c31ce9098673a825f860e3a92128c8611d5108c66e2823100023a22118cea305a2165409b814f1c7a4bf4749421f8a3a0ddc45988c90791053e1838ef2812b060c0f68087029e04cc1bb8477012a2f720f2d22d045a26142b2855d214504ce0c18087029e2bca018c0c101ce00c40f6813303ca42a47b541e5830607b40a38455059e032c56c414f89d20e543c78795218504ce0f682cf01963dac6d88da1026604d616e8dc68267093c6d24031806204ca04ad329276d00c6167803309ea07b437082d9010e00c409a8f6b032a0b7475a8d7d1af20bfc23b80951cd6162489c904f0226035c88083f9034e020c88d805b1cba040c38c82b4812b3ad423b82ff046215ac04a413585b2021c09a8477029e060c16e8ea51c9e04c428e837703ca000c0d388cd263a24bc852414f829e0b74727414f88ee0bfc27a8131043e079473581b31cce4c6c72f413585ba3ad2018c2d9010e0b3c27481ed00624f2c0c181351a7a038c08980831d5904d635384f505fe11dc38e90cb1cba240c0d381b31fc24c7497882c31d324bcc75040e39d2a3904098851d06ee053c97c403180661a9c36182d9010e13d4274825f06163a5469e8e5b04a22c840ca8ead00621c6438d8eb900c2185c2c184f7026a16f2018c0e1035200c4978897f1306261445d8f2711de3db44748ebf01c63804859800702ae159428d824d278e07da12fc6a709ea0bfc23b871d2196397448181a91fc24bc472c42519d2a390472d824fa5f23df41aa42378366399a099c2d5026508c623b81a903cb433492d41339c56371416e8132829f3df40014133859e1b8439d814f1d4624a47598ef31d9e079417f93150232013428e8c61034e06a472681331cd108be0d48e5e81cf039c70241758d6e08945c987f8826b261c15140e7818204d46cb80e71c1207b406494071bf9039e6cb8def03da37cc0648dd501ce05d492d8119117e382c4748dfd009a4c6c8958e070256182c0ff84770689039e6f78dd9026237546f9851d045a382c16d808706ee000c46288bb2892039c70341359b2e0b2c09a421f83520d54220809a826b03047048dd505a204d20bac1a7035205d209ac1351bde0b3401a82ad19de33cc6fe804d27fe26c406e812b02720efc10f822987fe462a10fce0b010e33bc6798de10352087c700855d235e07e470388e503fa3f844b78e0e843f33bc6798947127e17f46f8896f1c0e07f4707413585a237646f78e0b0c8a4be44a3894511e2232c09a9088838307b4043847715d22c8c00d8f1482eb413c6f040c1843e04dc0ba8e851d9603040008dc0818303046038dc082eb381409bc21f026e37ac73f8dab0452386473b82ff09ea08c40ba8e870226395c8e588bd1fc208ac916822e82eb01344d881951cee348469284e90dc2160c27b82190b8a409435281750a72198c3378e8b0be61c7430b85df0df23a3c39e8f43131a264c7f0890725ea070419b4231845239dc71c82d50a3a39d4116822f85ba3a2a116c71d03c908ae16a8e74845308a405f8daa8453301c6d54223810e39dc38c873317663a3a0c7c2d71ce904de09b82dd222e371c6ce91170446445c1678db50e3a0bfc27a80750d4e063c274843b245a14444bf925322ce25446e1861d1ab6372a09bc21f1baa365c6778cf30002030c8c38dd91bfa501c0288def1bc208a41738087026e4c6c703422999e633bc0008dfd00a2) (q (ReplayFast.packedGroup 6 0x184428b8e990dea45947508e590106071c30884491c7e01f428c927b116622d42b980b5919223a47ab80b48313001c038813509ea1b846e28ea31dc600a403e88af116a22ec7938f571d7a39a47678e1325da01347798eeb031213dc105418980523b8c03e88b311923934098851905b604da05ac611026207ac85081f9010e033ca134057826a06cc03884f50d4e40d432288b7115e3f242fe88bb129e152c04d86cb0dd61762003c2d100e204d402b8189011e00ac19383af013a13d40038589016a413c0c0918b034e440481a91e1116622d40208f6d11d2050c12c91d71c02371c15680350106335c9ff42599b8a0b0426f40b580e204d402b800704b2062400f80b51c9d096609892210cb2033c8a78086816b01c419383af026a1a9c81a8645116e22d47e485fd11d2159428e855d0d963684684871b009a394c0fe81f90366392a00fd0f31de5001e038813500ae062419383af016a09440038da51cd6345c02682ad006a1a9c81a864527fe22dc45a8fc9025617f4474855d0d961c6c73781fd23ee399a003c0e100e200ac19383af0b2a04d427a81a922fe01fc8f088b7115e22d40038041000a17f44788f2711d2050c0ac8157099a160400f8dc71dda0ab401a81fd27fe3bec095861503bd007e01586450d9e1b2c125824d0e360f14207801e84a33bcc7349035262a22d47e488e90aca15740ef40b580e200ac09a84f504a20a640d480b504b10a6673592fd1c6909660a1807100560c9c1d7813509ea06a48bf807f23c222dc45780050bfa3c9c91081591c9e392c266864503fa1b2c38d8e5284a33bcc734824f1c9906260c4822985a23b420c4d0350c8a22d47e488e90aca14742ae8e4503be397c82781a703f1015e03881351b623a8c74c804d00ae38fc0c481c785a23a9202bc2ad00ae013469a8327075e00d44d893ff025604e41df81c7045239620e3cd35064e0ebc0d4917f00fe3a8445a81fd11d24eec75441899a6a0c9c1d78071026a01ec91088af019e001406888bb23ca3964750914f03fa094209ac07100f2023c0c4407185960a6c04e807104b2145c0e38611053236c409a8e01128a3d5c7e29380838f39d41748e8b05ca1a9c04387e7038d0a66308851705d207c474c8ed104f338044a28f571f8a0a6212cc0710536023c018829d03e23b2a038c08f0086039c6f786110a2e09e412c84f50d4e38040388295128a15cc6f08f571f8a474c04342799bde023c073804304f2096214fc087034a0ddc5b8913317bd09e66ec81310a2e33b467882cd04f10a7604780311b810a6e1678e08852b34b4997428f9eae3f1209fc519027d0a166ee8e6283130b2c021409d813a07b4047828500f20622142c2850002365c16e809c850b02740f6808f05d2062616b8042813b06241428dc7011e07b403c80c1013a370c301851700ea1a9c79187e727010a1600082cf0311071e32293611c0106261428327000206246cb40ff831a365a04ec0ff05ba023c0f680ff00f2030428b809d052a371c1168db1096a023c0f680ff00f2030404e84f500ea43b49a8897f130a15cc2bd89511eae369468681c71f4620746d0828f09ee36ea14ac09d1b8e03fc04e8db5052a0a661728086852b023c0f680ff00f2030428b809d05c20a4604c8db0851f1f9c28c81eb0b4218042b9857b0bf6071c6d2428d8d4e4c3207fc1ed011e03fc021809d051a0b5c0c4c02b03110a360f6808f0086027414282e31b690a160f6808f01fe02740c68db4813b07b4047809d05030b3c00040bd886202f2084c17d0211084e0618212815303bc054427587620ef2118c479067905c6306817083973d9c11840dd89ce072a02bc05701b90076193801c84c7171c09641f1817e301a0f7c3b50c0906fe136841282e31c7c9a1412f8a3e07c207fcd97013b010c165800080e7393c7208d031a0e00ea038c4f500ea1a9c097405199a633446d6803b1b51010e0288071013a39d46918d1f1d0a37ac01480ff1cee032417f9035116e22bc45a900911e222ec7938f571e92496c6d58007008a010c73f8035225e0a1c28b8f630662092438f8447078623b449c84831cc601ca07fc2d1013a01446f58e851cea384c745409d80a2027407f8171000207bc12f8dc11b8a145c7e48345206a22bc45d8dbb1e92010466c8cdf19ba336c92d88b51eae3c9c45b892f20120bfc0df8e6300e6370c19b833109ee1c6438f870b097e13046e587db0a7a19d480c861b0621097e0008db483df00a40f742059abe358c757803b1dc907be6da818999ba336401d8dc682e303fc038817105a2053c0c6803501862fd20b8cecf230e36ea0a2cf011b8503fe1408071013a039c6cb8cef19e613d403a803501fe0624703857505ce382c3538517025f247c70040ff85a2021c70580eb8a2e026204ec071013a00046d8409d9b620a1413a407180a213d40388e751a46347c6f58029013a03ac73b803b05b63a2a075c07100a239d427a82cd013b38e474285191bd600a468f8d23010e40d40d28377116e22bc4598f3f11e224bc45d88c91d0e119c09b83c901d604bc72b80cf000a163c0b8904907da069c20c836b013a1f8c3ac407180a207bc03880011b4200042248dc10a3201ec45788b3117623246d880ff1e7e01ec45988c90a320004148857b250503fe043837701d608146da407183de) (ReplayFast.packedGroup 6 0x23c00680c1000e027473b8d231a3e00ec745400d801a0b7400682d5013a001c00280251cee38e47458e750a3208b2006c005011e010c16b8005004a001c04e8e391bd639dc6918d1f001a3a2a012c03105ba02740028031004a3a2c28b822d045500c6002808f00860b5c002808f0086009404e84f500ea00c472b857b007a37b49a882d31bcd00f628b803d000a001c04e84f5005646547e480510d4e18e40788e83054e0d6c6cf4031847600f406b83f9008200c46c98fd31bd100c68a58f48804b0014003809d1ced001602580ab0136011404780e7004a001471a80ab0136023c0738005008a00c435b8e4909ce01fc4578e4511764bcca248e4a8157026c04780ab01ce001c0a18eae815700ac04d80450062001c7208eaf0a3a0964055409b809600c400380450b2a14a428b809d011e0b6c0d2807381922bc2025c2dd0061011601882dd00620b6c0258073011e01140738007013a009417f808f01923694043803500fe11dc45b90091cbe0cc4143912e809700c416d808f008a039c0398007013a0bfc04780c9010e11dc03f88b7115e402445d833124b60a1c0d3904f1b82080c7654045808a0b6c0184045808a01cc308851703123784308851703123694043803504510116070807301ae011417f8007013a1b8404780c91b2e33cc6778087006a11dc0258e07021a2c8c03684a507c24dba022c51705fe00ac03f88b7115e22d47e4900911763d5c7a4925b1e8201140d3857302e60fb4043847706d629441984073811e026c0738073000e00c47578e5b22fe02ae758931b1d5901ce047809b01ce001c015807309ea3abc2c4904f0302069c8f080412272137a04dc5170c2201cc0038d391be634f437a91651d663ac475680831cb501ce0038db48063023c0398079055a00c4772807305b2026c01880d3010e393c23b8611005e4d4c47288e3118e22ec14d409b80623b9406986110a2e06240398031000e027473582d91afa023c0be808101ae00e417f86e1010e11dc0258eed1f9604340ed9105178d01ce01880d3011e01cc2ca80e701360014727409b81a6023c039859501ce00940188e6b209e069c8a5925a80e700c4069808f015601cc0738e55000b01fc91088af000a4fd2039c031015644fc0698611031201cc08c809b1c1600dc30880d304524c1208cc03101a638dc14e8de4813702ac018809b1c15043606b940b064a0ee413f40ab80e600c40698e0b1afa35e47728025041639ac7688eed01063bca039cdc70063034c047807300f202ac2ca803105d6021c38e86a705fe13d423b90cb1cba240c48081b303623f8445d89510d9a25bc79a8f49051a343431d80452586418433440ab80e6034c055810d023104de098851d051d0466090822d05aa3a7a086c0ab00e6034c003809d011e358409b8d6505aa3a7c08c81a903663b2c77181571cc902ae06980ab270201ca071c0cb028e115456f407381a61c7435382ff09ea023c039859501ce00ac03f92ad13ea06d480a81c7116e19041468d0d20123c643df916d12ed01ce003808f01c601cc12480e680e7038c06982ff000e0274370808f00e608f46ec8131053101ce069800700560a7403940e3800e023c07180e700560812071c007013a08f435380d309ea184428b80ab052a021c0718de11a22345401dc02b0075038e07193890c41038e0bf8af481a7001c75a80d305460b5400380e32701034e1518079011e0ab415182a90d4e001c69c84f51b6a34f475786110a2e0a5472d8fcb0b1e076c0ea80d31d2a02649c040d381ae05f40698321021a216c1df911b047209da154c079011e0aa4156c59502850aa6353800709ea01d47588eaf0a2e3b1207ac41101e90a8e003809d047a37cc6da8eb50546390428e92211ba23ab40678fd31d290a8e0038db51d6a0a8c757809d0dc200d41548ead1d66501c27b9025225e3c2474a868f16423f242b18b56855300d469e8d39011e3ac48bf8e5b01ae410c8c5904f03020ffc9b38eb319ae446c7a691b68547384c7598e95280e3ab214ec02700f622bc45988bb11920a6e1bf8f488533165428c8529051f2c941258ade84b304c4884424ba7560c941da83a5029109267248027040908de02684f70c6508a617f81eb00fe010465a420b8c2206cca2486f5041622fc47482be841713d40d98421289107ae23b866b00fe22dc45a900911d20cba0e3d145131906260d4932f2376496a0a1c2d5006104de0658f6b1b8104d60d482368137026c75240978c2a184477440078596001a038c2df00fe021c14788b480af3e6403e4007800e015c6d88dc100e20b446e340719c2601c202bc189064e0ebc0038071026a13d415681c70052015c09b8035012e184403e88af116a22ec79388e91d7a08a4026814327fe04ac0fc81b305a239ac0418eec826f00a403e88af11763c9c04b8ebd026e0b4404d413785a239aa04bc2d11dc9015e00380710312071c09b8e1301c201c409a903511663db419383af000e13d46b28e010aca3b2c2ae809700ae055e0418ee0826f42dc038409b80523b9403e88b511d222cc46486111c9e04c428c90a1251607e409b80cf0ae6509a04bd035115e22ec85788b511d23c9c45b88f10052357c6b18e650352025c75f81df013607dc00286150bda055c12582490c864f1a0e3c327075e01c409a8d351d3e))) (q (ReplayFast.packedGroup 6 0x1c0c0808f0102462c00a84fd001a0c9c00980cb1ed600646e5847d0c2a410c35e826509562cfc15e82f30b5a04040cf40198b0613f430b903f0062408c6e24015801a0c9c04780130196165400a80750c16185477580a91de10056003808f0026413c90b8123024a415c6dd4013802613a400a835709d2001c7b58195001a023c089813503c6019c3128ed508fa185462480190b7e170473885db0b4d019e19380a91d9d005600984e909f20d7404780070026019c92c8f6b032a0034193813503c6005431280a10396007423e86151892313c626801910b2314200ac00700260034421801d032a00d404c93b5011e351c026806703c604d492c84e90136116420a8541002a0ea416c91b6813713e429784c516ee1bfc5ca90830a4a041c95982348133013427c84e90272409482b86ff0a8216145ca406789d20994089401380ce3b44047800d000e0264033801301360c9c06480b51daa043c390847d00fe22dc8048339050e01ba04dc16d127a049404d40b5811e02640098067000e00340958139013608bc05a86151da902d676a847d03fe081c472409b864e185c244893d18d20784232846120dd004e0338099001a0c9c04780c9000e00d40c080d7209e02040ea8ed1016a180430a809b020a040c2448fbf0025026e82781810b06440406b809b1da902d68c5904f01ae060401a8327016a0414081848921f610742128ed5018303a478b8b52816b413c0ea81810b06440406b83270282026c25680ab1aa610b2055c32701423bdc23e87211681026e0a0858309fa00d430b848902da40fc63485bf02163b1c88d880104ee08e41c740678132003400392591de60c9c04780c900ce13f4026852f24b202ac30a8ef702da14f4060912a80cf13f4026852f006a026c05a806681831804047816d127a14e40f083ad08ca116c23080bf27b215742b480c125664a444428c690a4e021a060c82f113a06145a540bf8b0613f426b86bb03a102ae0268327011e0324055912a816b160c0c080d7209e4404081827303aa508a055d259009a0c9c04780c9000a04e404d9057015602847b38ef708fa1c845a08b4f095610cc3e6855e8157023c4218617127a20bc0f08b5508b6118459f8b3708ee132a053c1e108ca116c2e4409d964e0ca459f409b828204e427e804d0a5e49642c180350302035c827910109be4f241df825d0cf64d1c12085e90a7206f204cc00701320034193808f0192165404d80750c163b3204dc035209e49dc90b4099801a0c9c04780c90b2a001c0269259013201d43058eea81330604827918b242e4d9c23083b9027209d412982b280eb023c0f18135001a0014585862510860074025c843011e04d40f18b0b1122222c44b887f16222c4c5838b150ede11dc2378b9a8043009c010807a807b182c3088ee0804322cc05a88b4800f00840038da0804300f4003c00d064e023c28e8021000e14a40714007800e13a401081470a3a04c40068327011e032c0718dc51b7625244a68c0f001e2b8c04685690b622b82010c007001a008403a92591da2496428e813100963b2a03ac021000e0034779851d02623b8c025c6112702011623b92e88043008492c800709d20d5c28e802f04b23b32010c00709d20d5c0104007800e00f46d04007808a14a40068327011e04c428e8007018a051c56f40078a3a01140068327011e012c92c810f00f61c5445a88e91eae01d428e922101a2033c09885291d96397c039858f000d01d676c8ed71ba218447e293051d3501160228075028e36840068327011e031427e85830262147456f8ad90b6e09a203ac075007b00f47264075801a0c9c04781310a3a012c92c80c9021e01ec7e48ed11ba222cc31c905111920a9c0af84690005012e28e810f24423f240678ecf1de63f4c98a4045808a36842cc8dc30a3a0962022c04b24b20112025ce451d9a1c546fe40459c9a0086775851d005e0962006c00d0042001475b4021801a36d40068020808704cc753400d801a0114021804b00af00146e4404b800a02fc1708f6b201a3be47288ea7049e39b2006c045001a012a022c2cf001a01146cb403189fa00c2022c00d021d010e00280431d6e01140218020808b36d4021c00d000a0114773803b008501160068043008a015c0028ed303e23bd202bc0571da207c477940578a2e1844170827920a1014692c8e5e808b0034022804b800a3832022c00d021e010e6e08517008a371c17280870132010a022cd99000a366c7ad8d9480870b2c6d8403184aa162486891dc804b131c4df8e50801b00140068ef91da23bcc92c8dc6803f39449158e6c801b0034002801f0596029a00fc00d059636d2006c01f001a00c40129051206a374412888b50aba159492c88e903be397a012c0051d4e009473640319b623694012d0351ba206a445a855d0aca49d200fc005004a00c48288dd1003e147401ed2591c8900c672892fd1d4d00966d891ad1ba100360068005011e0094018800d005641446e8855d0aca00ec82781a700ad00ee0db8ee2806300941d78d851d4e3b9c6e88181209e162477a8ed30a22440499b808303d100961d78dc901ae37146dd8db119be370427c894d1ba206048279405001e047a006c0050a2e374475390511b61001e2ca8611034a07e42139286800b0014047800d018201e402182d7000a) (q (ReplayFast.packedGroup 6 0x2d040428bfe80a300c4274800d003a021c23b8005000e36046c28327011e014473681a900323bbc2c18617009639440ca8ba3013e16f40fa87f51002471c2918ede809700140d48477026203440fb88e5118e3cc40254051806213a4006801d010e11dc00280071b023614193808f0b12060c028918b209e44040898039255e3dac06b82c30582075430b83f90a46032c5b9805b22363f9c07640518062060c0028007001a007404384771ca204c45b7932902920f745ee837700970b547534031800a001c006801d010e11dc193808f1c1a032403f8aef116a23a401881811cda06a484e83408063003400e808708ee0c9c04780c9000a001c179823b048a383403f88b511d2360c6bf8e51026207dc56e81b1035a051c12580370382045c17b83c107ce22b49998b18803b001c0068327000a023c00f801d0e7a3bf423e8fad00622d0200fc007000a3b9c00f8e6d05b2001400386110022383200fc005000e3b9c16c8005000e3be470685eb1dde163c9c480211ca10076404801d003e13a40cc8e1e803f0144003800500763be4706801f18d214446e881a2803f001400f401d807616544218005000e0034193808f1dde007430580310095014601d8595001a0c9c04786010c2e00c403a403b901200140038ef9001a0c9c047803b0c2e04ec95e8e0d019214446e88ea71b923bd4a038ed28077410c00280071dde3944002871505b2383200cc1a9044d004e30880118a2e4592003c0130022001c00c82d91b82371c04382d50a2e0a4200ccdc10c22365c28b91651b49001e01d800d064e023c00880cb0026001c00c808708ee01440b18f710b1e135c9088099012e4fb2028cdc11b2e371c3f38f588033001c06b803b001a0c9c04780110196004c070840902fe006401c81631f963dc43cd84d70852108c20f80992176040c04b86271a3a2cbc0608fb116a10066047800702fe003419380110196004c2768dc10c22006457a403b8022371200cc2650c410046009800d064e023c00c80110192016492c8ed124b200ec02882d50a2e42d44b0943f1d31016600680110032004c7798059010e02247714059801a0c9c047803185b20322008c0190026001c006801100ce064c043803124b23b4401d86110102397a018c0070022019c0c9808700620064009800d064e023c779806b24c20164044c6111cd202061e6895f068101667798e6503520b5402c406b810e3bcc23b808b04aa3b8c3f39047197a145c59e40678022006400981a100ce01ac92c803b0c22397c0d48b0b0c4e10c4018806700d61cb405980190022004c0d092591a9e13b427e808880d7019c00c80110026068477186111cd206a45858627086200c44178067001a006473481a9162a210c00980110342171c00380e1000a2c1c23788271382242c21e8437162601ac58240678032004400981a109da00c4003800d064e023c7ec808124b2019c04e8035011a116c93b81e0811b1cb41a3882f1142026c1da84650119026e27e81e10762022604482688103023c00c8fd90026003404d80811d9d026e7718611064e189c7d58b3f015611f477d4081806201340098ee30c22006400881a108120014421882f010211840e685e120ad020600680070032023c7ec832703c20ee406a82751fa60aca008c019010202840088019001a023c04d40118102006400880a1845e2b92044c72d09c6162c0b0866d04b61fdc3d6816880230034009801901023b3c2768031000e0c9c0478fd90112019c008809d812e3b547d590fc802313f4417872d00220ed42328267011b029c347870e802300d40f080d5027200441344081806213f400c8007006a004c006808f24b2020404684d5013602742fd882f012e2bd204ec08f0136189c16c808708ee2b9457781a9111e399473587e715f9026e16c8089864e021c930847715dd02062768ee30c222bd40338ae5035239a2033c4fd0bba09a2018c01900260034193808f026a078c310803d16160324042808f002600f400c81350c42078c5d44019800e023c00c803100ce0224132406782fa02042c784fd00cd026639682bd27b1019e0be8035011a135c880921105b244e415e850709be04048ff40318032004c1b640198026001c0068327011e006401880671daa11f4767808f00ce00c40b1817d0c42035c01a810909b6138c2c880110a7e050402d84df01323eaca1d8cc901da03f43894067815200c40b1817d01ae00d408484db09c6004402d84df01ee019c04cc2c12469019e6648cd710621c5a018c17d0212013406b80350b220aac00840198026188400380d7001a0c9c04780c90032025c01892591daa11f459f84ab170205fc1c192b9060612b2018c32701be028400e87211de5006600984ed001a0c9c04780c9000e210c054801d1dd63b3c3b48621011e182c0d98b0b26ce013426f84f90a5e035c01a832704d2319c11f81650902004458e820d1b6e027200ac10b23e64b32009c0131b76004c6e3800d0026001c193808f0196005400c80311b96185423e858309fa1c84033809916162c1c58782690b5a02845848f2f0aca4cec07d8ada813306a46d24067801a004c0038327011e032c00a80190062372c30a847d1fb23eac59f80ab0bc22522018c08f0b0613f41b3861702da24f429e853903c20eb423280bf097a4f6200cc0131b76) (ReplayFast.packedGroup 6 0x15e5b8855317f500fe16e803f00a60144679808708ee18447048dfd00ab13ec01a8047265a17149ed89b10cea01548a981cf03ba04940d0862128a22ff202ac2bb024d00fe028803e80a7014416e8dea80a3002403c8051034a014c73b8e41004e184403d8f3f251622cc758857b119204a472d4053810e014403f88b511d2014c73f861106a63912029c08700fe22d47ab88e900f201440d280530c220d4c48281a7240642d48a98573243a38d2029c051010e01e40d2852900fe22d47ab88b3119222bc7938e391c4600ac9768e87029a454c5d282bd00d22fbc72b815305ae0adc73a405180a236d473b8ead0c2234f469c82d71d2a00442e68eb31cb6020c7584051805601f445a8f5725da014473f8dbb1d9a42d40498e5e80a3021c015807d116a3d5c976807900a64f6c02893c9006a015426f8093047e12bc743803d136207ac17a81ce80ab4f2487092ed00f2068402a80430a8a3a2202ace871e7a480a028d2ed1b5603346e190b50322369201cc00905b6002416b8039000200fe16e8d96807300e40008dba807300046d88079010e00040289035007e22dc45988b506e224bc4648f5700aa00a435b90e109f600046e293db1b8236d46d28da10cea3cfc0e18231056e370c8488dcb019e4bcc30d904904361ccc01c4055800200a46e08da103924dea028c051000237046d285cd028901460008dc5010e40d445a8f5700a600046e08cdb0af6100428b92ed1b9616846e187330c361f6c9bf81c5136e0c5c29e85f4808700d427f81c50b8a14ec6dc404186621b9419c403b8b12011c1b0904f0302137c88084c903a608fc19f403989aa2e442fb882b0a7214f44bd831126464692007c60d08fa3122003c4770fce105a002c03b000a003c00380391ca2000406191870ca900e6002800f0072001c16b8ea700020ba470682611de900e601c803b0002001a01cc2cf007100ee00780568073003c00380051df23834183801f80023722007c0ef001e00e46e3400f800e00ec193800119b6007c00780411b62010c0ae808701d63702021c2d9001d010616a800e8077001c00782cf04bd00c638c872100c1007e007801f007601040188dc080830a04003403b9b8a00e60038001059e003a018cdc30a2e00c40548dcb228625847b682d51c0236c2018c2e105ca0f446d8401f801e001c88b801f1b7613a427c81b8803f003c10e8006802f00046e1400f800e007c01880011b8e336c66f8dc5007236ec01d8db11ba2144428b87b5129a3cbc6e08017001e0fd49b6403b800e007c0188001011e371c6da80c700721af4015807d116a3d5c01d84ed1b822e5428b857305a649bc043403b9b8a19c435e80e1005601f445b892f19be336c0c5847f05a63694043917f1b8605840f789a90c32372c14b872108f21f8457382a102ee106c1368a508073001c0008dc5005601f44598f6d19be336c6d0851d25f23f246dd8db10c72253427c867100aa1af401c82a5052e33a485e8717106e02a448a40398d3a1a7c1bc872d21f500c600f8007031a001c0a7925904dd007e0878d96800f00140038e8d000e429c6d540198b12085a003c01905ba001a00cc019003e00c400380051cda383403f88b51da63d5c85a931b1dcd00660038031003e001401c82f105d200147368eef010e006475b40399c1a39b48bf8eee8063001c16e801f00ae00ec26e84d1003e00c401c403b807600c6018801f000a36146c08e0d1dce00ac28b82851da63bd40418eee807700c400f80070d8600147068e511dce048403f81310c22480c0a58ed3116622d42bc85c512a623a47ab8533040203d42d14031803e001c00284e7007600c427784dd0086413c0d381810b12440401a80d70812023c706802b23c2010476992f326ce335c8f591b68087137401c403b803e001c0478031007606042c49101006a413c8c580d7010e20442f28cd70846040a01dc4dd09ce00e60028e0d1ca21c5476992f31ddd00c62c48225000d007e0778006803b051c59e8b2506522c6c213806300be37e48f78ffe801b217c9db80db041d001e003800d064e001477c801d00623b9c00f8611010e134c0228eef1ca200ec033803901ae01b40be910480773be4028808680630074003800d064e00140478031010e12ac00d803b09d2010c01c8195009639b493080191dde160c30b8e1f0b7a21dc82c85f909ee3efa025c58901ae4404882404380760014003800d0062021c00e8327003639449db8131009639b416a804280770014003800d0062021c00e8327011e3834064807f116a23a401d804f1cda49840d48aff24323b4c6e482f3161203cc7e9404f8b12060406b91012116045495382f2807700140038e0d001a00c4193808f0192394438a8eef05e6372401b82371da500c616c801d08d60014003800d064e023c70680c9006239440cb90431cda06a403f8aff116a07d422d81150866107c4748ae915d62bf457681f705f6013a018c005000e0074235800d026201ec45a88e9194607dc77e81a9007639b200ec005000e3be4006801d010e11dc0188ee70c22134c3f38eef00b230040228e5100b6019e0408e6c80b7163c90882d5080a32f419d40458c2204c428c804480b300740438005000e3be40188ee700a31f9c7ac8e0c80630014003800d003a021c23b83270062014439e8efd1f5a)))) (q (q (ReplayFast.packedGroup 6 0x41ca003c0050016000470c803d1baa00dc7138611000e004470b4007800a38647138611002603bc0038dd50192008471486211e7e2bd40bf8e14804300146ea8e2d0b1e4e240108e14800f00147138dd51c323874716807f116a3d5c47488b7125e021c0248905000e0f3401881a707da01a470b4037800a002c000803d0192386470e8053010e11dc0218e17006e00d40c0804b15dd00de00280370016000470c803d1baa014c0438e1d08ee3854013813100fa22cc45a88c911d24d4c651860b1c6238a46a58511068619da01bc0050086385c00580011c3200f46ea8053010e387423b80c91c5a01fc45b88b50bfa23a40268e1502624d4c0fb8ca30c16069c7188e29127a38bc38e8f35252a18e414380370aa601ba01bcaef15ba0bcc01b823b1b3e045c1c38fee809b06040278aee808700140058001007a3754029804300c638b402680050016000401e8dd500fe22dc2fe8e1d019248b470d94071c41018e00280871c3a386403f88b511d24fac714931b1c41014e00282db1c5a0014005803d1baa01fc45b85fd1c3a38ac1698e1b245a01362808e20807b0b64002800b000200f471382d5009a385c16e8e2d1c3613a470c8e1d00a6044c95782650a2208b47174053800a386c70a813101290136002804d05ba38b2026c00500860134714857f001601dc16a8e1b1c3a014c92c93831c5d014e0028e20809b4e0400282d51c3600f4713800b0002386470e847705ba38b41ac81e51c5d010e0028e2a807b001416a8e1b270200142ca801301de03ac716400b800a00f4002800b0596386a005c00b000a0b3c6ea88b72069002e00282cf1baa17f4005804325fa3852021c005059e1b0c27684d509a237543228029008607b467f8cfb1c42013425f90251c5614cc3388e2f0d4e374403e86cb0a221574457871b129e38c40fe8e2900ca3cb470b400b800a0b3c6ea8e13000a389c47885fd059e37543228029008607b46e8807d0a2222bc45988b51e4e3db4474908900a638a400580631c2d002e00282cf1baa00a4021815b249248240d58e15019e002c01a84bb049a04ac205855d03f5018e2c4806525f23852029c00500a60d5c7174053800a160c35386cf0d961f6c38d85bb0c2e38c2021c0051c32010c8648e1a8087001470c804300e238b417380051c6201c47168087000a0ba46ea806300a604b439a8e2a80a7001467f83ab00a63852038c005060e0b3c6ea4043800a3864038911700863752038c00500e2385471380631c5a06ec00280631c5a0b941838dd480e3001467f80711c4e01cc30d80131c5203bc71683a1211101ce0028cff00e204f425180c30466061c6ea8063060e38b2038c61d0425017e02f8ee680830014305807f116a23a40128e170172396c02081a705b6021c1a98e35006a397c27d85c522a6409415d8292808324141a24025800a03bc00981ab008213c40128e2f01723adc036c2db007101ae002801280cf00146e08d9d00c600241678d9709da03fc6d5803f06ca15cc9014063800a03bc0094061800a02c4023900b0025017e02f8eaf000a370405c8e2680bf1b84002832700190176193800880b748fc25f40598e9e1d7c202811c8083182c03f942b115e253c2ac85d480730004043803900fe22d4474818f27d60be201cc02900fa22d447488b7201200d4023932d000200e47778e871dd6015477886150e3e01041fe40558d6e35b40f387330c9605d4020c4fb1d9900e6043802900fa22d447493eb0afe0174014807d115e253c45b8957201200d4023932d00023a346918e8909e24e1c352803909560fc43128e8f00821824096871f103e0a2414582230dae174c43682fd191614dc29a831e807334940f387330c9605d400ec4fb1cfd004e00982cf0019004e01c8dd5001a389c28b8013003a015470c861100b238b46e880711c35016601c801d1c2a375400980551c3204c471385290a2e003402c82e7001901661658e15053e386a02ac0391c4e14a428b800d1b3a030c02a808702f22bc202ac3071c5a385433b8053844238aa00ec013007237547138517003a38b47108d9d009a00d41fc8dd10476386a009c03900263752021c307007b0b4471640138072385c0068e27002638641838e2d003b0b44006c0391c4e145c0068e1d1c5e007470c861105ba38b41168e1b096a3f1480d90ec803b00046ce400d8072003401e8e20801b00e47138dd51c2a146470e85291b3a00040648e1900e604dc9018f3f027e06740d282f50ae638a4006801c807b00e47138dd519f633fc28b802b1b3a000470c8611050a00447158e290106385a01cc039059e00e4168803d007f02e46e381d71b9100f601e80b91b5500f605c913b1b7500e601c803f259e002401e8e851c9204c4757852902420b6c04381a508ee015a01eceaf1c0a35947738d610086370402384df00aa3b9401e8053010d00f638e804709be05447428d5f1ac611dc94a866b00fe0bf445b88b5012608ec2fe892f11d23b8401e8e9f1e6a241412381af037d01566e0804305b63abc7428d65010e11dc049803d00aa3b8a021c0091b820b6c7428eaf1aca021c0d084771dc6010c02ac0551d95010e6b28d61007a010c765403f807200fc0044053847e046a028d0e11aa500fe16d800900a20e440288053007e0b740438477034a376428c81310a52) (q (ReplayFast.packedGroup 6 0xc6d54015887e0b6c1688db501de37240018dab000a003c2788cdb19be019c6e28245010e005c68d8007103e1c7c23c8015003236845e0834b0a3a2fea00cc0111b2e000c6d58005001e019c00c801c802b37240018dab000a003c003881f0022365c2788067003a00546d0801992da36942bf90350c1222dc4578957129e21bc2ab85d2802b0ddc00a4017810e00446cb80031b5600a4033817b031601f46d2821f1b4100565f6934d17b9004600882cf1b69004e004801c8023007416e805c800b00440008004802313fc008806b017609c400440118022470c03340119d2e082400440079b96000c7478001800e0002007c0171b86001e05c80068007003c0038003007a021a007c003010e0014007801105ca0082008c00f00120012007c3450007000c002800f00cd000e001800700224f4c16b80070172003428880311bde4f4c7e480ef0d6e18e40098e3f006a1494291802d1d31004e74a801303ce3a8a008c0070006004400a8e9f003201846f74019800e0034288847b1d42024c2908e588023000c00a8e9f1c7e001c05c8e9500d603bc0228ea48007000c005c06700d60044003400383da0094003800d0172000c843800b006602c42dc80bd03e61024122800d1782001c0f68527008e006415e87648033497c16080228007001c023800d000600d42928523265a009c23b8037000e07b400693d30172139c2918525008e00d49968cf30d660d44703860b081237f427d8217003216a42d28de117fa06ac00d9451175100de00680030a4a148c0038047006a4cb49e980ef0172009c20486b7005a3b3c6a9803b050600e472f402d89ce011c99684fb21c2409410c827b0cde123a013c00727a602e469e8eb31d5a13ec812866f04f5000e00380b9000637cc7208037119622d403d4003848a001c05c840905e61adc141800d0a22009c1bb802d0262000c46588c9116a239c03e81111c0d009e27380071bb2392c014807d116a23a40134037801a144400380b91c8204c41a14027a7d6013471a4025800a003e0078009001e00141678021a5de00fa007c00f0b12001411284fb1b75003e16884091b76369400282831b8606ac6e2800509f608941418dc30d6e36d466f8cdb03da2e4c0f389b71b961894255850b001d00760038004801b001c006801181de4f4a002c0051b39003600280070172003402180110062001c05c8001004a03840cd8589003a09ac9e9401d803a004402180250062001c05c800101c2066c2c493d32546089200ec00727a6008400e8043010e0094013807d116a23a423b80070506153401b860b1ad201547784013804e01f445a88e900263aa200ec0430062001c05c800100220094070819b0b124f4c00e8224804b010c00880210062001c05c80010092012c0128deb1c72060472b8007017200e2012c011006200940208dd903023782020c011004a01240258041000e02e400080110062010c02586b709ce066c026c01909f63912020c1810082399a012c0310092012c0268e0d004a3bba026c0310042010c0438049009a22bc471807f27d6381a026c94f006201240268e07000e182c7968dfd0a6613ec2e2404d808600c400380b9000200440a8819b0042012401c804ba7a6001a024c00705064f4a009c477006d004600393d305b6001c05c8001006200446f58021010e11dc0098dd90262147402b4011800a004400393d30d6e008402180870056004c05c800100fa22d447488b712ae139c14180491c723944725804b0fb620140b88e52809703e42df80190c02489471a40498042010c00393d3010e00ac03e88b7125e012427388b511d222cc4648377009603e42df80190c020d4c1bb802b000e02e400083811cad012e0438007017200043ed880507e2106a024c00727a6012416b8ea680930084021802b0026001c05c800100fa22d47ab88b3119222bc79388b712ae4f4c01880151cea38fc024805f264204bc75080911cb1012627382831d42492472c85890b861f6c40281711d51005600382d727a5004e00280070172003400393d30092008401880b900020a0c0098deb00da395a009c00727a600c40248013019e0a0c00a8e071bc2482479388e305b6021c9f58020802b001c9e9804905060104010800727a600d40248013019e03641418eef1cce01fc45b88af20123c9c00a80f9100a1b640968ef0802b001c1418d6d0d6e011c99682250ae605640d382db015e021c17a90cb1dd61c6438f827d23463bc2009c005000e4f4c0098049006202e40008283002a349467980411ad90056002800727a600d400982830d6e011c011823b0486139c05c810b23e64cb499b800121c60b6c12b801501f216fc2e180af0c4a142c0f3805b1d9d01260028007008e00d426f80d723e6004c9e9858925360f548ef823b071d00860188007017208546f993d300860124720803505ae3a5481a88af1e4e012c758804d0042139c027816703020052027c04b000e02e475880311be64f4c0208214809b033c06b92091cb50126002800701724f4c0248007017200c46f982151d62013400380b91d624f4c35b84e7009e396c00c84fb1d59013e00380b91a320852026d30100bd012e002800701724f4c024c2830019010e003803d85b64f4a01bc61526a500c600382dd27a500860028011800e02e4006400b89d2) (ReplayFast.packedGroup 4 0x94013943902a9009e3b085872389009693880ef0002139c451889f0f720e8c1d285d1108240842dd402181de43ac7a281550f0a1ee41d283e5233d005600a8e86803f2014010400d800203bc0108805001a007c30e81550ec21d3c2c3852d01b9007e010880505ba139c01980030037009435b90dd0dbd0036010880500020b742738005003e185c04f801b001a066a010c015025a001a00dc805113242c40b7800105ba03bc273801502aa006c3b18587004e00842e0857d006a066a01bc50b007d00ce0018dea802300cc00840358eae0162018c001085d003e002800e805300046ec4025800238e200ec0011c8900660088003008500360148025007a0b1c0184001801a00040018e7e801b002416e8017001600040048023002a08948cc850b001a00dc01c400d81de01ac00c800d006a149429183d3003900060008010805b34044029222803b00b400e401f86a20072009c013003d010e00982148083004c1f8403fa1b60072004c01d0026002201ed017003900ee8a9801c8073424400e403780260332019c0b7003900c6056801c8053076400e402781460072012c4ff0039008e27d801c8043029400e401b90821f441db401980a2007200bc9b700390056141801c8027007405c8011802200540094011802e005400880fe802f))) (q (ReplayFast.packedGroup 3 0x6400087190e66005c03f88b72012084401d82f5066e0b6c0204015806600140088dfd001b008c00b80370449000616d80030002003c00a80018002171c00f84e7025a003430e8006801b0b7400d8dea8003007c04382dd09ce00040148deb263200bc6f0851d01a20b5c8758def0c720ddc0b54001803e00840068263004a00ac03e88b31eda139c98c826301de000400380130f5a009c016839f0b7618e4325858516fa00c2016c0010a22303c7e480170c72397c00e86df0d4a0c8a012c00105ba3a3c0168c0f002e39fa010c2630b8e03bc00f84e71dee0084012874f0cae055484d87af19590096077800109ce) (q (ReplayFast.packedGroup 1 0x3c00c82dd002a1c6400e8ecf0e66001c40f860900fe22dc459895711920b6c16b80871d3211e4072856f10dd000e0018e7f00063a2401182dd002a) (ReplayFast.packedGroup 0 0xb0012000c0088005001a000c00080ef0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41156 : (runProg 6 (evenMask 217) (s41156,get4 s41156 0) p41156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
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
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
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
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h34 h36 h38 h44 h85 h86 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s41156 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3196,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z803 u8 8) u14 14),Z4108,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u85 Z1488 85),(R Z5146 u14 14),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2435,(R Z7006 u35 35),Z2435,Z2435⟩⟩,⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),Z3299,(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨(R u91 Z980 91),Z4520,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1628,Z5688,Z1628,Z1628⟩,⟨Z2644,(R (R Z7457 u35 35) u52 52),Z2644,Z2644⟩⟩,⟨⟨Z505,Z3545,Z505,Z505⟩,⟨(R Z1170 u21 21),(R Z4768 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z2000 101),(R Z6198 u35 35),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2834⟩,⟨⟨Z704,Z3811,Z704,Z704⟩,⟨Z1331,Z4983,Z1331,Z1331⟩,⟨(R u37 Z2296 37),(R (R Z6622 u40 40) u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3220,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z820,Z4204,Z820,Z820⟩,⟨Z1529,(R Z5174 u14 14),Z1529,Z1529⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R (R Z7137 u35 35) u40 40) u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨Z334,Z3315,Z334,Z334⟩,⟨Z1028,Z4620,Z1028,Z1028⟩,⟨Z1651,Z5751,Z1651,Z1651⟩,⟨(R Z2698 u100 100),(R (R Z7541 u40 40) u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u91 Z554 91),Z3589,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1193,(R Z4795 u8 8),Z1193,Z1193⟩,⟨(R u34 Z2137 34),(R (R Z6318 u40 40) u104 104),(R u34 Z2137 34),(R u34 Z2137 34)⟩,Z2874⟩,⟨⟨Z721,Z3854,Z721,Z721⟩,⟨(R u27 Z1377 27),(R Z5061 u14 14),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R (R Z6756 u4 4) u40 40) u104 104),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨⟨Z88,Z3263,Z88,Z88⟩,⟨(R u65 Z872 65),Z4304,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1553,Z5224,Z1553,Z1553⟩,⟨(R u34 Z2558 34),(R (R Z7230 u40 40) u104 104),(R u34 Z2558 34),(R u34 Z2558 34)⟩⟩,⟨⟨Z393,Z3388,Z393,Z393⟩,⟨(R u86 (R u85 Z1073 85) 86),Z4688,(R u86 (R u85 Z1073 85) 86),(R u86 (R u85 Z1073 85) 86)⟩,⟨(R Z1814 u100 100),Z5872,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7707 u40 40) u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z605,Z3633,Z605,Z605⟩,⟨(R u86 Z1231 86),(R Z4855 u8 8),(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨(R Z2219 u108 108),Z6488,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R Z2911 u104 104)⟩,⟨⟨Z751,Z3882,Z751,Z751⟩,⟨Z1394,(R Z5087 u14 14),Z1394,Z1394⟩,⟨Z2379,(R (R (R Z6857 u4 4) u40 40) u104 104),Z2379,Z2379⟩,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z179,Z3279,Z179,Z179⟩,⟨(R u86 Z926 86),Z4444,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u91 Z1591 91),Z5573,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2593 u98 98),(R (R Z7366 u35 35) u52 52),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z459,Z3465,Z459,Z459⟩,⟨(R u86 Z1133 86),(R Z4744 u8 8),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u101 Z1899 101),(R Z6005 u4 4),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2806,(R (R Z7803 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨Z645,Z3745,Z645,Z645⟩,⟨Z1252,(R Z4902 u8 8),Z1252,Z1252⟩,⟨(R u44 Z2236 44),(R (R Z6606 u40 40) u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2940 121)⟩,⟨⟨Z771,(R Z4024 u8 8),Z771,Z771⟩,⟨(R u91 Z1425 91),(R Z5119 u14 14),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2415,(R (R Z6924 u40 40) u104 104),Z2415,Z2415⟩,Z3173⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3200,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z807,(R Z4124 u14 14),Z807,Z807⟩,⟨Z1500,(R Z5161 u14 14),Z1500,Z1500⟩,⟨(R u44 Z2441 44),(R (R (R Z7012 u40 40) u52 52) u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩⟩,⟨⟨(R u86 Z289 86),Z3303,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z990,Z4536,Z990,Z990⟩,⟨Z1635,Z5729,Z1635,Z1635⟩,⟨Z2677,(R (R (R Z7464 u40 40) u52 52) u104 104),Z2677,Z2677⟩⟩,⟨⟨Z509,Z3563,Z509,Z509⟩,⟨(R u85 Z1177 85),(R Z4775 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u121 Z2096 121),(R (R Z6204 u40 40) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2841⟩,⟨⟨Z709,Z3817,Z709,Z709⟩,⟨Z1350,Z4993,Z1350,Z1350⟩,⟨(R u101 Z2311 101),(R (R Z6626 u40 40) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z2976 121)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3239,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z824,Z4232,Z824,Z824⟩,⟨(R u86 Z1535 86),(R Z5179 u14 14),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u57 Z2490 57),(R (R Z7147 u40 40) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z348 u69 69),Z3337,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1032,Z4640,Z1032,Z1032⟩,⟨Z1655,Z5799,Z1655,Z1655⟩,⟨(R u37 Z2706 37),(R (R Z7545 u40 40) u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z560,Z3595,Z560,Z560⟩,⟨Z1206,(R Z4822 u8 8),Z1206,Z1206⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6333 u52 52),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,Z2886⟩,⟨⟨Z726,Z3861,Z726,Z726⟩,⟨(R u91 Z1381 91),(R Z5066 u14 14),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2362,(R Z6781 u4 4),Z2362,Z2362⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3267,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z904 u22 22),Z4376,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u27 Z1560 27),Z5261,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2563 u52 52),(R (R Z7266 u40 40) u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R Z403 u104 104),Z3415,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4704,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1880 37),(R Z5938 u52 52),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2764,(R (R Z7711 u40 40) u104 104),Z2764,Z2764⟩⟩,⟨⟨(R Z614 u108 108),Z3641,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1235,(R Z4872 u8 8),Z1235,Z1235⟩,⟨(R u44 Z2224 44),(R (R Z6503 u40 40) u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z2925 57)⟩,⟨⟨Z755,Z3888,Z755,Z755⟩,⟨(R u27 Z1398 27),(R Z5106 u14 14),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2388,(R (R (R Z6861 u4 4) u40 40) u104 104),Z2388,Z2388⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3283,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z933,Z4460,Z933,Z933⟩,⟨(R u91 Z1598 91),Z5602,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2618 u35 35) u52 52),(R (R (R Z7373 u40 40) u52 52) u104 104),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩⟩,⟨⟨(R Z482 u14 14),Z3472,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u86 Z1137 86),(R (R Z4754 u8 8) u14 14),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u101 Z1940 101),Z6034,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2813,(R (R Z7807 u40 40) u104 104),Z2813,Z2813⟩⟩,⟨⟨Z660,Z3750,Z660,Z660⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4907 u14 14),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R Z6610 u40 40) u104 104),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,(R u121 Z2944 121)⟩,⟨⟨Z775,(R Z4036 u8 8),Z775,Z775⟩,⟨(R u91 Z1429 91),(R Z5123 u14 14),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2420,(R Z6937 u35 35),Z2420,Z2420⟩,Z3179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3204,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,(R Z4156 u14 14),Z811,Z811⟩,⟨Z1513,(R Z5165 u14 14),Z1513,Z1513⟩,⟨(R u44 Z2448 44),(R Z7027 u52 52),(R u44 Z2448 44),(R u44 Z2448 44)⟩⟩,⟨⟨Z317,Z3307,Z317,Z317⟩,⟨(R (R Z1013 u4 4) u52 52),Z4552,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1642,Z5736,Z1642,Z1642⟩,⟨Z2684,(R Z7479 u52 52),Z2684,Z2684⟩⟩,⟨⟨(R u27 Z518 27),Z3569,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1182,(R Z4781 u8 8),Z1182,Z1182⟩,⟨Z2117,(R (R Z6261 u40 40) u104 104),Z2117,Z2117⟩,Z2855⟩,⟨⟨Z713,Z3824,Z713,Z713⟩,⟨Z1356,Z5021,Z1356,Z1356⟩,⟨(R u101 Z2320 101),(R Z6714 u4 4),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3246,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z828,Z4252,Z828,Z828⟩,⟨(R u86 Z1540 86),(R Z5188 u14 14),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u121 Z2523 121),(R (R Z7151 u40 40) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z380,Z3373,Z380,Z380⟩,⟨Z1036,Z4656,Z1036,Z1036⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5849,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2729 101),(R (R Z7662 u40 40) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u44 Z578 44),Z3604,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z4833 u8 8),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6370 u40 40) u104 104),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,Z2894⟩,⟨⟨Z732,Z3868,Z732,Z732⟩,⟨(R u91 Z1385 91),(R Z5071 u14 14),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2368,(R (R (R Z6798 u4 4) u40 40) u104 104),Z2368,Z2368⟩,Z3096⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3271,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z910 86),Z4400,(R u86 Z910 86),(R u86 Z910 86)⟩,⟨(R u27 Z1570 27),Z5296,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2578,(R (R Z7270 u40 40) u104 104),Z2578,Z2578⟩⟩,⟨⟨(R u1 Z411 1),Z3432,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u86 (R u85 Z1125 85) 86),Z4720,(R u86 (R u85 Z1125 85) 86),(R u86 (R u85 Z1125 85) 86)⟩,⟨(R u101 Z1889 101),(R Z5969 u4 4),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R (R Z7773 u35 35) u40 40) u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z618,Z3666,Z618,Z618⟩,⟨(R u86 Z1240 86),(R Z4886 u8 8),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R (R Z6571 u35 35) u40 40) u104 104),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,(R u121 Z2932 121)⟩,⟨⟨Z760,(R Z3984 u8 8),Z760,Z760⟩,⟨(R u27 Z1402 27),(R Z5110 u14 14),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2401,Z6889,Z2401,Z2401⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3291,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u27 Z954 27),Z4480,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1615,Z5623,Z1615,Z1615⟩,⟨Z2626,(R Z7388 u52 52),Z2626,Z2626⟩⟩,⟨⟨Z489,Z3495,Z489,Z489⟩,⟨(R u86 Z1141 86),(R (R Z4759 u8 8) u14 14),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u37 Z1972 37),(R (R Z6071 u40 40) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2824,(R (R Z7811 u40 40) u104 104),Z2824,Z2824⟩⟩,⟨⟨(R Z669 u69 69),Z3763,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4912 u14 14),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2246 44),(R (R (R Z6614 u40 40) u52 52) u104 104),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u57 Z2948 57)⟩,⟨⟨Z784,(R Z4052 u14 14),Z784,Z784⟩,⟨Z1470,(R Z5131 u14 14),Z1470,Z1470⟩,⟨Z2427,(R Z6955 u52 52),Z2427,Z2427⟩,Z3184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3209,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z816,(R Z4176 u14 14),Z816,Z816⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z5170 u14 14),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2465,(R (R Z7074 u40 40) u104 104),Z2465,Z2465⟩⟩,⟨⟨(R Z323 u8 8),Z3311,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1021,Z4604,Z1021,Z1021⟩,⟨Z1647,Z5747,Z1647,Z1647⟩,⟨(R Z2694 u100 100),(R (R (R Z7531 u35 35) u40 40) u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u91 Z544 91),Z3575,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1187 85),(R Z4788 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2130 44),Z6269,(R u44 Z2130 44),(R u44 Z2130 44)⟩,Z2859⟩,⟨⟨Z717,Z3830,Z717,Z717⟩,⟨(R u27 Z1363 27),Z5033,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2341,(R (R Z6727 u4 4) u52 52),Z2341,Z2341⟩,(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3258,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z859 65),Z4280,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u86 Z1544 86),(R Z5192 u14 14),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2541,(R (R Z7194 u40 40) u104 104),Z2541,Z2541⟩⟩,⟨⟨Z385,Z3380,Z385,Z385⟩,⟨Z1041,Z4672,Z1041,Z1041⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5857,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u101 Z2738 101),(R (R Z7666 u40 40) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z593,Z3616,Z593,Z593⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z4844 u8 8),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2207,(R (R Z6462 u40 40) u104 104),Z2207,Z2207⟩,(R Z2906 u104 104)⟩,⟨⟨Z739,Z3876,Z739,Z739⟩,⟨(R u91 Z1390 91),(R Z5079 u14 14),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2374,(R (R (R Z6831 u4 4) u40 40) u104 104),Z2374,Z2374⟩,(R Z3102 u108 108)⟩⟩,⟨⟨⟨Z139,Z3275,Z139,Z139⟩,⟨(R u86 Z920 86),Z4416,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u91 Z1584 91),Z5525,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2588 u98 98),(R (R Z7312 u40 40) u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u65 Z441 65),Z3445,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u86 (R u85 Z1129 85) 86),(R (R Z4733 u8 8) u14 14),(R u86 (R u85 Z1129 85) 86),(R u86 (R u85 Z1129 85) 86)⟩,⟨(R u101 Z1894 101),(R (R (R Z5997 u4 4) u40 40) u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u86 Z2794 86),(R Z7788 u35 35),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R Z640 u14 14),Z3703,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨Z1244,(R Z4898 u8 8),Z1244,Z1244⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z6582 u35 35),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,(R u121 Z2936 121)⟩,⟨⟨Z765,(R Z4004 u8 8),Z765,Z765⟩,⟨(R u91 Z1421 91),(R Z5114 u14 14),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2407,(R (R Z6909 u40 40) u104 104),Z2407,Z2407⟩,Z3155⟩⟩,⟨⟨⟨Z247,Z3295,Z247,Z247⟩,⟨(R u91 Z971 91),Z4500,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1621,Z5674,Z1621,Z1621⟩,⟨Z2636,Z7428,Z2636,Z2636⟩⟩,⟨⟨Z499,Z3512,Z499,Z499⟩,⟨Z1155,(R (R Z4764 u8 8) u14 14),Z1155,Z1155⟩,⟨(R u101 Z1996 101),(R (R Z6137 u40 40) u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2829,(R (R Z7815 u40 40) u104 104),Z2829,Z2829⟩⟩,⟨⟨Z700,Z3787,Z700,Z700⟩,⟨Z1327,(R Z4916 u14 14),Z1327,Z1327⟩,⟨(R u37 Z2284 37),(R (R Z6618 u40 40) u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4088,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1477,(R Z5136 u14 14),Z1477,Z1477⟩,⟨Z2431,(R (R Z6984 u40 40) u104 104),Z2431,Z2431⟩,Z3192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3197,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z804,Z4112,Z804,Z804⟩,⟨Z1489,(R Z5157 u14 14),Z1489,Z1489⟩,⟨(R u44 Z2436 44),(R Z7007 u35 35),(R u44 Z2436 44),(R u44 Z2436 44)⟩⟩,⟨⟨(R u86 Z285 86),Z3300,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u91 Z982 91),Z4524,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1629,Z5690,Z1629,Z1629⟩,⟨Z2646,(R Z7458 u35 35),Z2646,Z2646⟩⟩,⟨⟨Z506,Z3546,Z506,Z506⟩,⟨Z1173,(R Z4770 u8 8),Z1173,Z1173⟩,⟨(R Z2009 u104 104),(R (R Z6201 u40 40) u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,Z2837⟩,⟨⟨Z706,Z3813,Z706,Z706⟩,⟨Z1345,Z4984,Z1345,Z1345⟩,⟨(R u101 Z2304 101),(R (R Z6623 u40 40) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2973 121)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3233,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z821,Z4220,Z821,Z821⟩,⟨(R u86 Z1531 86),(R Z5175 u14 14),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2485 u104 104),(R (R Z7141 u35 35) u52 52),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z335,Z3316,Z335,Z335⟩,⟨Z1029,Z4624,Z1029,Z1029⟩,⟨Z1652,Z5789,Z1652,Z1652⟩,⟨(R Z2699 u100 100),(R (R (R Z7542 u40 40) u52 52) u104 104),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u91 Z555 91),Z3591,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1194,(R Z4815 u8 8),Z1194,Z1194⟩,⟨Z2150,(R (R Z6319 u40 40) u104 104),Z2150,Z2150⟩,(R (R Z2880 u40 40) u52 52)⟩,⟨⟨Z722,Z3858,Z722,Z722⟩,⟨(R u91 Z1378 91),(R Z5062 u14 14),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R Z6770 u4 4) u35 35),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3264,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4308,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1554 27),Z5231,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2559,(R (R Z7240 u40 40) u104 104),Z2559,Z2559⟩⟩,⟨⟨Z396,Z3390,Z396,Z396⟩,⟨(R u86 (R u85 Z1077 85) 86),Z4692,(R u86 (R u85 Z1077 85) 86),(R u86 (R u85 Z1077 85) 86)⟩,⟨(R Z1815 u100 100),Z5894,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2753,(R (R (R Z7708 u40 40) u52 52) u104 104),Z2753,Z2753⟩⟩,⟨⟨Z608,Z3635,Z608,Z608⟩,⟨Z1232,(R Z4856 u8 8),Z1232,Z1232⟩,⟨(R Z2220 u108 108),(R Z6497 u35 35),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 Z2915 57)⟩,⟨⟨Z752,Z3883,Z752,Z752⟩,⟨(R u27 Z1395 27),(R Z5102 u14 14),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2380,(R (R (R Z6858 u4 4) u40 40) u104 104),Z2380,Z2380⟩,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z181,Z3280,Z181,Z181⟩,⟨(R u86 Z927 86),Z4448,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u91 Z1592 91),Z5589,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2594,(R Z7367 u35 35),Z2594,Z2594⟩⟩,⟨⟨Z475,Z3469,Z475,Z475⟩,⟨(R u86 Z1134 86),(R Z4748 u8 8),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u101 Z1901 101),(R Z6010 u4 4),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2808,(R (R (R Z7804 u40 40) u52 52) u104 104),Z2808,Z2808⟩⟩,⟨⟨Z647,Z3746,Z647,Z647⟩,⟨Z1254,(R Z4903 u8 8),Z1254,Z1254⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R Z6607 u40 40) u104 104),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,(R u121 Z2941 121)⟩,⟨⟨Z772,(R Z4028 u8 8),Z772,Z772⟩,⟨(R u91 Z1426 91),(R Z5120 u14 14),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2416,(R Z6928 u52 52),Z2416,Z2416⟩,Z3174⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3201,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z808,(R Z4140 u14 14),Z808,Z808⟩,⟨Z1501,(R Z5162 u14 14),Z1501,Z1501⟩,⟨(R u44 Z2442 44),(R (R Z7013 u40 40) u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩⟩,⟨⟨(R u86 Z293 86),Z3304,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1000,Z4540,Z1000,Z1000⟩,⟨Z1636,Z5732,Z1636,Z1636⟩,⟨Z2678,(R (R Z7465 u40 40) u104 104),Z2678,Z2678⟩⟩,⟨⟨Z510,Z3564,Z510,Z510⟩,⟨(R u85 Z1178 85),(R Z4777 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2102 121),Z6233,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2850⟩,⟨⟨Z710,Z3818,Z710,Z710⟩,⟨Z1353,Z4994,Z1353,Z1353⟩,⟨(R u101 Z2313 101),(R (R Z6627 u40 40) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3240,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z825,Z4240,Z825,Z825⟩,⟨Z1536,(R Z5180 u14 14),Z1536,Z1536⟩,⟨(R u57 Z2493 57),(R (R (R Z7148 u40 40) u52 52) u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R Z349 u69 69),Z3339,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1033,Z4644,Z1033,Z1033⟩,⟨Z1656,Z5800,Z1656,Z1656⟩,⟨(R u37 Z2708 37),(R (R Z7635 u40 40) u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z565,Z3596,Z565,Z565⟩,⟨Z1208,(R Z4826 u8 8),Z1208,Z1208⟩,⟨(R Z2166 u108 108),(R Z6335 u52 52),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z2887⟩,⟨⟨Z728,Z3862,Z728,Z728⟩,⟨(R u91 Z1382 91),(R Z5067 u14 14),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2365,(R (R (R Z6785 u4 4) u40 40) u104 104),Z2365,Z2365⟩,(R Z3074 u52 52)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3268,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z906 u22 22),Z4380,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u27 Z1564 27),Z5264,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2568,(R (R Z7267 u40 40) u104 104),Z2568,Z2568⟩⟩,⟨⟨(R Z404 u104 104),Z3417,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u86 (R u85 Z1122 85) 86),Z4708,(R u86 (R u85 Z1122 85) 86),(R u86 (R u85 Z1122 85) 86)⟩,⟨(R u37 Z1881 37),(R Z5958 u4 4),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R Z7770 u35 35) u40 40) u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z615 u108 108),Z3661,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1236,(R Z4873 u8 8),Z1236,Z1236⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R Z6504 u40 40) u104 104),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,(R u57 Z2929 57)⟩,⟨⟨Z757,Z3891,Z757,Z757⟩,⟨(R u27 Z1399 27),(R Z5107 u14 14),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2389,(R (R (R Z6862 u4 4) u40 40) u104 104),Z2389,Z2389⟩,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3284,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z936,Z4464,Z936,Z936⟩,⟨Z1606,Z5604,Z1606,Z1606⟩,⟨(R (R Z2619 u35 35) u52 52),(R (R Z7374 u40 40) u104 104),(R (R Z2619 u35 35) u52 52),(R (R Z2619 u35 35) u52 52)⟩⟩,⟨⟨(R Z484 u14 14),Z3475,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u86 Z1138 86),(R (R Z4755 u8 8) u14 14),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u101 Z1941 101),Z6038,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2815,(R (R (R Z7808 u40 40) u52 52) u104 104),Z2815,Z2815⟩⟩,⟨⟨(R Z665 u69 69),Z3754,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4908 u14 14),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 (R u36 Z2241 36) 44),(R (R Z6611 u40 40) u104 104),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,(R u121 Z2945 121)⟩,⟨⟨Z776,(R Z4040 u8 8),Z776,Z776⟩,⟨(R u91 Z1430 91),(R Z5124 u14 14),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2421,(R (R Z6938 u40 40) u104 104),Z2421,Z2421⟩,Z3180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3206,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z812,(R Z4160 u14 14),Z812,Z812⟩,⟨(R (R Z1521 u14 14) u22 22),(R Z5167 u14 14),(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨Z2451,(R Z7031 u52 52),Z2451,Z2451⟩⟩,⟨⟨Z320,Z3308,Z320,Z320⟩,⟨(R (R Z1014 u4 4) u52 52),Z4592,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1644,Z5737,Z1644,Z1644⟩,⟨Z2686,(R Z7483 u52 52),Z2686,Z2686⟩⟩,⟨⟨(R u27 Z522 27),Z3570,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1183,(R Z4782 u8 8),Z1183,Z1183⟩,⟨(R u44 Z2118 44),(R (R Z6262 u40 40) u104 104),(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z2856⟩,⟨⟨Z714,Z3825,Z714,Z714⟩,⟨Z1357,Z5022,Z1357,Z1357⟩,⟨(R u101 Z2322 101),(R Z6716 u4 4),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3247,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z829,Z4264,Z829,Z829⟩,⟨(R u86 Z1541 86),(R Z5189 u14 14),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u121 Z2525 121),(R Z7163 u52 52),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z381,Z3375,Z381,Z381⟩,⟨Z1037,Z4660,Z1037,Z1037⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5850,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2732 101),(R (R (R Z7663 u40 40) u52 52) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u44 Z581 44),Z3613,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1223 u22 22),(R Z4836 u8 8),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2170,(R (R Z6371 u40 40) u104 104),Z2170,Z2170⟩,Z2896⟩,⟨⟨Z733,Z3873,Z733,Z733⟩,⟨(R u91 Z1387 91),(R Z5072 u14 14),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2371,(R (R Z6802 u4 4) u52 52),Z2371,Z2371⟩,(R Z3099 u108 108)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3272,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z911,Z4404,Z911,Z911⟩,⟨(R u27 Z1571 27),Z5297,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2580,(R (R Z7271 u40 40) u104 104),Z2580,Z2580⟩⟩,⟨⟨(R u1 Z417 1),Z3437,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u86 (R u85 Z1126 85) 86),Z4724,(R u86 (R u85 Z1126 85) 86),(R u86 (R u85 Z1126 85) 86)⟩,⟨(R u101 Z1890 101),(R Z5971 u4 4),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u86 Z2788 86),(R (R (R Z7774 u35 35) u40 40) u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z630,Z3668,Z630,Z630⟩,⟨(R u86 Z1241 86),(R Z4887 u8 8),(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u44 Z2229 44),(R (R (R Z6572 u35 35) u40 40) u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2933 121)⟩,⟨⟨Z761,(R Z3988 u8 8),Z761,Z761⟩,⟨(R u27 Z1403 27),(R Z5111 u14 14),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2403,(R Z6892 u35 35),Z2403,Z2403⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3292,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z964 91),Z4484,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1617,Z5641,Z1617,Z1617⟩,⟨Z2627,(R Z7402 u35 35),Z2627,Z2627⟩⟩,⟨⟨Z492,Z3496,Z492,Z492⟩,⟨(R u86 Z1147 86),(R (R Z4760 u8 8) u14 14),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u37 Z1973 37),(R (R Z6072 u40 40) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2826,(R (R (R Z7812 u40 40) u52 52) u104 104),Z2826,Z2826⟩⟩,⟨⟨(R Z670 u69 69),Z3783,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4913 u14 14),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2276,(R (R (R Z6615 u40 40) u52 52) u104 104),Z2276,Z2276⟩,(R u57 Z2949 57)⟩,⟨⟨Z787,Z4072,Z787,Z787⟩,⟨(R Z1473 u21 21),(R Z5133 u14 14),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2428,(R (R Z6974 u40 40) u104 104),Z2428,Z2428⟩,Z3186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3210,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z817,(R Z4180 u14 14),Z817,Z817⟩,⟨(R (R Z1526 u14 14) u22 22),(R Z5171 u14 14),(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨Z2471,(R (R Z7087 u40 40) u104 104),Z2471,Z2471⟩⟩,⟨⟨(R Z324 u8 8),Z3312,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1022,Z4608,Z1022,Z1022⟩,⟨Z1648,Z5748,Z1648,Z1648⟩,⟨Z2695,(R Z7534 u35 35),Z2695,Z2695⟩⟩,⟨⟨(R u91 Z546 91),Z3577,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1188 85),(R Z4790 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 (R u34 Z2131 34) 44),(R Z6277 u52 52),(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,Z2861⟩,⟨⟨Z718,Z3835,Z718,Z718⟩,⟨(R u27 Z1368 27),Z5039,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2350 u38 38),(R Z6729 u4 4),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3259,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4288,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1545,Z5194,Z1545,Z1545⟩,⟨(R u34 Z2547 34),Z7196,(R u34 Z2547 34),(R u34 Z2547 34)⟩⟩,⟨⟨Z387,Z3382,Z387,Z387⟩,⟨(R u86 (R u85 Z1069 85) 86),Z4676,(R u86 (R u85 Z1069 85) 86),(R u86 (R u85 Z1069 85) 86)⟩,⟨Z1811,Z5869,Z1811,Z1811⟩,⟨(R u101 Z2740 101),Z7676,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z596,Z3619,Z596,Z596⟩,⟨(R u86 Z1228 86),(R Z4847 u8 8),(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨Z2211,(R (R Z6463 u40 40) u104 104),Z2211,Z2211⟩,(R Z2908 u104 104)⟩,⟨⟨Z742,Z3879,Z742,Z742⟩,⟨(R u91 Z1391 91),(R Z5081 u14 14),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2376,(R (R (R (R Z6848 u4 4) u35 35) u40 40) u104 104),Z2376,Z2376⟩,(R Z3103 u108 108)⟩⟩,⟨⟨⟨Z172,Z3276,Z172,Z172⟩,⟨(R u86 Z921 86),Z4424,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u91 Z1585 91),Z5526,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2590 u98 98),(R (R Z7335 u40 40) u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u65 Z443 65),Z3446,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u86 (R u85 Z1130 85) 86),(R Z4734 u8 8),(R u86 (R u85 Z1130 85) 86),(R u86 (R u85 Z1130 85) 86)⟩,⟨(R u101 Z1895 101),(R (R (R Z5998 u4 4) u40 40) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u86 Z2795 86),(R (R Z7791 u35 35) u52 52),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R Z642 u14 14),Z3727,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨Z1245,(R Z4899 u8 8),Z1245,Z1245⟩,⟨(R u44 Z2233 44),(R (R Z6585 u35 35) u52 52),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2937 121)⟩,⟨⟨Z766,(R Z4008 u8 8),Z766,Z766⟩,⟨(R u91 Z1422 91),(R Z5115 u14 14),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2411,Z6911,Z2411,Z2411⟩,Z3158⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3296,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R u91 Z973 91),Z4504,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1622,Z5675,Z1622,Z1622⟩,⟨Z2639,(R Z7430 u52 52),Z2639,Z2639⟩⟩,⟨⟨Z500,Z3515,Z500,Z500⟩,⟨Z1156,(R (R Z4765 u8 8) u14 14),Z1156,Z1156⟩,⟨(R u101 Z1997 101),(R (R Z6138 u40 40) u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2830,(R (R Z7816 u40 40) u104 104),Z2830,Z2830⟩⟩,⟨⟨Z701,Z3789,Z701,Z701⟩,⟨Z1328,(R Z4917 u14 14),Z1328,Z1328⟩,⟨(R u37 Z2285 37),(R (R Z6619 u40 40) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z800 u14 14),Z4092,(R Z800 u14 14),(R Z800 u14 14)⟩,⟨(R u85 Z1481 85),(R Z5139 u14 14),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2432,(R Z6988 u52 52),Z2432,Z2432⟩,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3198,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z805,Z4116,Z805,Z805⟩,⟨(R u85 Z1493 85),(R Z5158 u14 14),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2438,(R (R Z7010 u40 40) u104 104),Z2438,Z2438⟩⟩,⟨⟨(R u86 Z287 86),Z3301,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z985,Z4528,Z985,Z985⟩,⟨Z1630,Z5723,Z1630,Z1630⟩,⟨Z2674,(R (R Z7462 u40 40) u104 104),Z2674,Z2674⟩⟩,⟨⟨Z507,Z3550,Z507,Z507⟩,⟨(R u85 Z1175 85),(R Z4771 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2086 u33 33),(R (R Z6202 u40 40) u104 104),(R Z2086 u33 33),(R Z2086 u33 33)⟩,Z2839⟩,⟨⟨Z707,Z3814,Z707,Z707⟩,⟨Z1347,Z4985,Z1347,Z1347⟩,⟨(R u101 Z2307 101),(R (R Z6624 u40 40) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2974 121)⟩⟩,⟨⟨⟨Z35,Z3234,Z35,Z35⟩,⟨Z822,Z4224,Z822,Z822⟩,⟨Z1533,(R Z5176 u14 14),Z1533,Z1533⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7142 u35 35),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨Z336,Z3317,Z336,Z336⟩,⟨Z1030,Z4628,Z1030,Z1030⟩,⟨Z1653,Z5793,Z1653,Z1653⟩,⟨Z2700,(R (R Z7543 u40 40) u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z557 91),Z3593,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1199,(R Z4817 u8 8),Z1199,Z1199⟩,⟨Z2162,(R (R Z6320 u40 40) u104 104),Z2162,Z2162⟩,(R Z2881 u52 52)⟩,⟨⟨Z723,Z3859,Z723,Z723⟩,⟨(R u91 Z1379 91),(R Z5064 u14 14),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2356,(R (R (R Z6771 u4 4) u40 40) u104 104),Z2356,Z2356⟩,(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3265,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z883,Z4312,Z883,Z883⟩,⟨(R u27 Z1558 27),Z5249,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u34 Z2560 34),(R (R (R Z7257 u35 35) u40 40) u104 104),(R u34 Z2560 34),(R u34 Z2560 34)⟩⟩,⟨⟨Z400,Z3412,Z400,Z400⟩,⟨(R u85 Z1079 85),Z4696,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1817,(R (R Z5922 u40 40) u104 104),Z1817,Z1817⟩,⟨Z2755,(R (R Z7709 u40 40) u104 104),Z2755,Z2755⟩⟩,⟨⟨Z612,Z3637,Z612,Z612⟩,⟨Z1233,(R Z4857 u8 8),Z1233,Z1233⟩,⟨(R Z2221 u108 108),(R (R Z6501 u40 40) u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z2918 57)⟩,⟨⟨Z753,Z3884,Z753,Z753⟩,⟨(R u27 Z1396 27),(R Z5103 u14 14),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2381,(R (R (R (R Z6859 u4 4) u40 40) u52 52) u104 104),Z2381,Z2381⟩,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z184,Z3281,Z184,Z184⟩,⟨(R u86 Z928 86),Z4452,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R u91 Z1596 91),Z5591,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2615 u35 35) u52 52),(R (R Z7371 u40 40) u104 104),(R (R Z2615 u35 35) u52 52),(R (R Z2615 u35 35) u52 52)⟩⟩,⟨⟨(R Z480 u14 14),Z3470,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u86 Z1135 86),(R (R Z4751 u8 8) u14 14),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6013 u4 4) u52 52),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2810,(R (R Z7805 u40 40) u104 104),Z2810,Z2810⟩⟩,⟨⟨Z648,Z3747,Z648,Z648⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4904 u14 14),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R u36 Z2238 36) 44),(R (R Z6608 u40 40) u104 104),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,(R u121 Z2942 121)⟩,⟨⟨Z773,(R Z4032 u8 8),Z773,Z773⟩,⟨(R u91 Z1427 91),(R Z5121 u14 14),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2417,Z6929,Z2417,Z2417⟩,Z3175⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3202,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z809,(R Z4144 u14 14),Z809,Z809⟩,⟨Z1504,(R Z5163 u14 14),Z1504,Z1504⟩,⟨Z2445,(R (R Z7014 u40 40) u104 104),Z2445,Z2445⟩⟩,⟨⟨(R Z295 u69 69),Z3305,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1010 u4 4),Z4544,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1640,Z5734,Z1640,Z1640⟩,⟨Z2680,(R (R Z7466 u40 40) u104 104),Z2680,Z2680⟩⟩,⟨⟨Z511,Z3566,Z511,Z511⟩,⟨Z1180,(R Z4778 u8 8),Z1180,Z1180⟩,⟨(R u121 Z2106 121),Z6237,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2853⟩,⟨⟨Z711,Z3820,Z711,Z711⟩,⟨Z1354,Z4995,Z1354,Z1354⟩,⟨(R u101 Z2316 101),(R (R Z6628 u40 40) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z2978 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3241,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z826,Z4244,Z826,Z826⟩,⟨(R u86 Z1537 86),(R Z5184 u14 14),(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u57 Z2499 57),(R (R Z7149 u40 40) u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R Z350 u69 69),Z3341,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1034,Z4648,Z1034,Z1034⟩,⟨Z1657,Z5820,Z1657,Z1657⟩,⟨(R u37 Z2712 37),(R (R (R Z7652 u35 35) u40 40) u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z566,Z3602,Z566,Z566⟩,⟨Z1210,(R Z4827 u8 8),Z1210,Z1210⟩,⟨(R (R Z2167 u98 98) u108 108),Z6353,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,Z2890⟩,⟨⟨Z729,Z3864,Z729,Z729⟩,⟨(R u91 Z1383 91),(R Z5069 u14 14),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2366,(R Z6790 u4 4),Z2366,Z2366⟩,Z3089⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3269,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z908 u22 22),Z4388,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u27 Z1565 27),Z5294,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2571,(R (R (R Z7268 u40 40) u52 52) u104 104),Z2571,Z2571⟩⟩,⟨⟨(R Z405 u104 104),Z3418,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u86 (R u85 Z1123 85) 86),Z4712,(R u86 (R u85 Z1123 85) 86),(R u86 (R u85 Z1123 85) 86)⟩,⟨(R u37 Z1885 37),(R Z5962 u4 4),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R (R Z7771 u35 35) u40 40) u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R Z616 u108 108),Z3663,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u86 Z1238 86),(R Z4874 u8 8),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u44 Z2226 44),(R (R (R Z6569 u35 35) u40 40) u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2930 121)⟩,⟨⟨Z758,(R Z3976 u8 8),Z758,Z758⟩,⟨(R u27 Z1400 27),(R Z5108 u14 14),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2392,(R Z6871 u4 4),Z2392,Z2392⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3288,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u27 Z941 27),Z4468,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1608,Z5607,Z1608,Z1608⟩,⟨Z2621,(R (R Z7375 u40 40) u104 104),Z2621,Z2621⟩⟩,⟨⟨(R Z485 u14 14),Z3477,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u86 Z1139 86),(R (R Z4756 u8 8) u14 14),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R Z6069 u40 40) u104 104),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2819,(R (R Z7809 u40 40) u104 104),Z2819,Z2819⟩⟩,⟨⟨(R Z666 u69 69),Z3756,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4909 u14 14),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2242 44),(R (R Z6612 u40 40) u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z2946⟩,⟨⟨Z777,(R Z4044 u8 8),Z777,Z777⟩,⟨Z1447,(R Z5126 u14 14),Z1447,Z1447⟩,⟨Z2424,Z6943,Z2424,Z2424⟩,Z3181⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3207,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z814,(R Z4164 u14 14),Z814,Z814⟩,⟨(R Z1523 u14 14),(R Z5168 u14 14),(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨(R u44 Z2454 44),(R (R Z7045 u40 40) u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩⟩,⟨⟨(R Z321 u8 8),Z3309,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1018,Z4596,Z1018,Z1018⟩,⟨Z1645,Z5739,Z1645,Z1645⟩,⟨Z2688,(R (R Z7504 u40 40) u104 104),Z2688,Z2688⟩⟩,⟨⟨(R u27 Z531 27),Z3572,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1184,(R Z4783 u8 8),Z1184,Z1184⟩,⟨(R u34 Z2126 34),(R (R Z6263 u40 40) u104 104),(R u34 Z2126 34),(R u34 Z2126 34)⟩,Z2857⟩,⟨⟨Z715,Z3828,Z715,Z715⟩,⟨Z1358,Z5026,Z1358,Z1358⟩,⟨Z2329,(R (R Z6722 u4 4) u35 35),Z2329,Z2329⟩,(R u121 Z2982 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3251,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z833 1),Z4268,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1542,(R Z5190 u14 14),Z1542,Z1542⟩,⟨(R u121 Z2529 121),(R (R Z7180 u40 40) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z382,Z3376,Z382,Z382⟩,⟨Z1038,Z4664,Z1038,Z1038⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5851,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2734 101),(R (R Z7664 u40 40) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z586 u4 4),Z3614,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z4838 u8 8),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u44 Z2171 44),(R (R Z6372 u40 40) u104 104),(R u44 Z2171 44),(R u44 Z2171 44)⟩,Z2898⟩,⟨⟨Z737,Z3874,Z737,Z737⟩,⟨(R u91 Z1388 91),(R Z5074 u14 14),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2372,(R (R (R Z6821 u4 4) u40 40) u104 104),Z2372,Z2372⟩,Z3100⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3273,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z914 86),Z4408,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨(R u27 Z1572 27),Z5299,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2582,Z7280,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z434 65),Z3441,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u86 (R u85 Z1127 85) 86),Z4728,(R u86 (R u85 Z1127 85) 86),(R u86 (R u85 Z1127 85) 86)⟩,⟨(R u101 Z1891 101),(R Z5988 u4 4),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2790,(R (R (R Z7775 u35 35) u40 40) u104 104),Z2790,Z2790⟩⟩,⟨⟨Z634,Z3670,Z634,Z634⟩,⟨(R u86 Z1242 86),(R Z4888 u8 8),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u44 Z2230 44),(R Z6577 u35 35),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2934 121)⟩,⟨⟨Z763,(R Z3996 u8 8),Z763,Z763⟩,⟨(R u27 Z1404 27),(R Z5112 u14 14),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2404,(R (R Z6893 u40 40) u104 104),Z2404,Z2404⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3293,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z967 91),Z4488,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1618,Z5649,Z1618,Z1618⟩,⟨Z2630,(R (R Z7403 u40 40) u104 104),Z2630,Z2630⟩⟩,⟨⟨Z497,Z3508,Z497,Z497⟩,⟨Z1148,(R (R Z4761 u8 8) u14 14),Z1148,Z1148⟩,⟨(R u37 Z1974 37),Z6082,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2827,(R (R (R Z7813 u40 40) u52 52) u104 104),Z2827,Z2827⟩⟩,⟨⟨Z698,Z3784,Z698,Z698⟩,⟨Z1307,(R Z4914 u14 14),Z1307,Z1307⟩,⟨(R u37 Z2278 37),(R (R (R Z6616 u40 40) u52 52) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z2950 57)⟩,⟨⟨Z796,Z4076,Z796,Z796⟩,⟨(R u85 Z1475 85),(R Z5134 u14 14),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2429,Z6977,Z2429,Z2429⟩,Z3187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3211,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z818,(R Z4184 u14 14),Z818,Z818⟩,⟨Z1527,(R Z5172 u14 14),Z1527,Z1527⟩,⟨Z2477,(R (R Z7110 u40 40) u104 104),Z2477,Z2477⟩⟩,⟨⟨Z326,Z3313,Z326,Z326⟩,⟨Z1025,Z4612,Z1025,Z1025⟩,⟨Z1649,Z5749,Z1649,Z1649⟩,⟨(R Z2696 u100 100),(R Z7537 u35 35),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u91 Z548 91),Z3579,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1189 85),(R Z4792 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 (R u34 Z2132 34) 44),Z6306,(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,Z2863⟩,⟨⟨Z719,Z3837,Z719,Z719⟩,⟨(R u27 Z1371 27),(R Z5059 u14 14),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R (R Z6740 u4 4) u40 40) u104 104),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3260,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z866 65),Z4292,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u86 Z1546 86),Z5197,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2548,(R Z7198 u52 52),Z2548,Z2548⟩⟩,⟨⟨Z390,Z3384,Z390,Z390⟩,⟨(R u86 (R u85 Z1070 85) 86),Z4680,(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,⟨(R Z1812 u100 100),Z5870,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R (R Z7697 u35 35) u40 40) u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z602,Z3620,Z602,Z602⟩,⟨(R u86 Z1229 86),(R Z4850 u8 8),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨Z2214,(R (R Z6464 u40 40) u104 104),Z2214,Z2214⟩,(R Z2909 u104 104)⟩,⟨⟨Z747,Z3880,Z747,Z747⟩,⟨(R u91 Z1392 91),(R Z5084 u14 14),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2377,(R (R Z6850 u4 4) u35 35),Z2377,Z2377⟩,Z3105⟩⟩,⟨⟨⟨Z173,Z3277,Z173,Z173⟩,⟨(R u86 Z922 86),Z4428,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u91 Z1586 91),Z5529,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2591 u98 98),(R (R Z7345 u40 40) u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u65 Z450 65),Z3449,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 (R u85 Z1131 85) 86),(R Z4740 u8 8),(R u86 (R u85 Z1131 85) 86),(R u86 (R u85 Z1131 85) 86)⟩,⟨(R u101 Z1896 101),(R (R (R Z5999 u4 4) u40 40) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u86 Z2797 86),(R (R Z7792 u35 35) u52 52),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R Z643 u14 14),Z3742,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1246,(R Z4900 u8 8),Z1246,Z1246⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R Z6588 u35 35) u52 52),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,(R u121 Z2938 121)⟩,⟨⟨Z768,(R Z4016 u8 8),Z768,Z768⟩,⟨(R u91 Z1423 91),(R Z5116 u14 14),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2412,(R Z6913 u52 52),Z2412,Z2412⟩,Z3166⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3297,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u91 Z977 91),Z4508,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1626,Z5680,Z1626,Z1626⟩,⟨Z2641,(R (R Z7436 u40 40) u104 104),Z2641,Z2641⟩⟩,⟨⟨Z501,Z3536,Z501,Z501⟩,⟨Z1157,(R (R Z4766 u8 8) u14 14),Z1157,Z1157⟩,⟨(R u101 Z1998 101),(R (R Z6139 u40 40) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2831,(R (R Z7817 u40 40) u104 104),Z2831,Z2831⟩⟩,⟨⟨Z702,Z3792,Z702,Z702⟩,⟨Z1329,(R Z4918 u14 14),Z1329,Z1329⟩,⟨(R u37 Z2290 37),(R (R Z6620 u40 40) u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z4096,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1483,(R Z5141 u14 14),Z1483,Z1483⟩,⟨Z2433,(R (R (R Z7001 u35 35) u40 40) u104 104),Z2433,Z2433⟩,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3199,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z806,Z4120,Z806,Z806⟩,⟨Z1496,(R Z5159 u14 14),Z1496,Z1496⟩,⟨Z2439,(R (R Z7011 u40 40) u104 104),Z2439,Z2439⟩⟩,⟨⟨Z288,Z3302,Z288,Z288⟩,⟨Z989,Z4532,Z989,Z989⟩,⟨Z1631,Z5725,Z1631,Z1631⟩,⟨Z2675,(R (R Z7463 u40 40) u104 104),Z2675,Z2675⟩⟩,⟨⟨Z508,Z3551,Z508,Z508⟩,⟨(R u85 Z1176 85),(R Z4773 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2093 121),(R (R Z6203 u40 40) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2840⟩,⟨⟨Z708,Z3816,Z708,Z708⟩,⟨Z1348,Z4988,Z1348,Z1348⟩,⟨(R u101 Z2310 101),(R (R Z6625 u40 40) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2975 121)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3236,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z823,Z4228,Z823,Z823⟩,⟨(R u86 Z1534 86),(R Z5177 u14 14),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z7146 u40 40) u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R Z347 u69 69),Z3321,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1031,Z4636,Z1031,Z1031⟩,⟨Z1654,Z5798,Z1654,Z1654⟩,⟨(R u37 Z2703 37),(R (R Z7544 u40 40) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z558 91),Z3594,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1201,(R Z4819 u8 8),Z1201,Z1201⟩,⟨(R (R Z2164 u98 98) u108 108),Z6325,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R (R Z2884 u40 40) u52 52)⟩,⟨⟨Z724,Z3860,Z724,Z724⟩,⟨(R u91 Z1380 91),(R Z5065 u14 14),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2361,(R (R Z6775 u4 4) u52 52),Z2361,Z2361⟩,(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3266,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z898,Z4372,Z898,Z898⟩,⟨(R u27 Z1559 27),Z5251,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u34 Z2561 34),(R Z7259 u35 35),(R u34 Z2561 34),(R u34 Z2561 34)⟩⟩,⟨⟨(R Z402 u104 104),Z3413,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u85 Z1083 85),Z4700,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1879 37),Z5930,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2758,(R (R Z7710 u40 40) u104 104),Z2758,Z2758⟩⟩,⟨⟨(R Z613 u108 108),Z3639,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1234,(R Z4858 u8 8),Z1234,Z1234⟩,⟨Z2222,(R (R Z6502 u40 40) u104 104),Z2222,Z2222⟩,(R u57 Z2923 57)⟩,⟨⟨Z754,Z3886,Z754,Z754⟩,⟨(R u27 Z1397 27),(R Z5104 u14 14),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2382,(R (R (R Z6860 u4 4) u40 40) u104 104),Z2382,Z2382⟩,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z188,Z3282,Z188,Z188⟩,⟨Z929,Z4456,Z929,Z929⟩,⟨(R u91 Z1597 91),Z5592,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2616 u52 52),(R (R Z7372 u40 40) u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R Z481 u14 14),Z3471,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u86 Z1136 86),(R (R Z4752 u8 8) u14 14),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u101 Z1939 101),Z6030,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2811,(R (R Z7806 u40 40) u104 104),Z2811,Z2811⟩⟩,⟨⟨Z656,Z3749,Z656,Z656⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4905 u14 14),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2239 44),(R (R Z6609 u40 40) u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z2943 121)⟩,⟨⟨Z774,(R Z4033 u8 8),Z774,Z774⟩,⟨(R u91 Z1428 91),(R Z5122 u14 14),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2418,Z6935,Z2418,Z2418⟩,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3203,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z810,(R Z4148 u14 14),Z810,Z810⟩,⟨Z1507,(R Z5164 u14 14),Z1507,Z1507⟩,⟨(R u44 Z2447 44),(R (R Z7015 u40 40) u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩⟩,⟨⟨Z300,Z3306,Z300,Z300⟩,⟨(R Z1011 u52 52),Z4548,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1641,Z5735,Z1641,Z1641⟩,⟨Z2682,(R (R Z7467 u40 40) u104 104),Z2682,Z2682⟩⟩,⟨⟨Z512,Z3568,Z512,Z512⟩,⟨Z1181,(R Z4780 u8 8),Z1181,Z1181⟩,⟨Z2112,(R Z6258 u35 35),Z2112,Z2112⟩,Z2854⟩,⟨⟨Z712,Z3823,Z712,Z712⟩,⟨Z1355,Z4999,Z1355,Z1355⟩,⟨(R u101 Z2317 101),(R Z6696 u52 52),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z2979 121)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3245,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z827,Z4248,Z827,Z827⟩,⟨Z1539,(R Z5187 u14 14),Z1539,Z1539⟩,⟨(R u121 Z2516 121),(R (R Z7150 u40 40) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z352 u69 69),Z3372,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1035,Z4652,Z1035,Z1035⟩,⟨Z1658,Z5829,Z1658,Z1658⟩,⟨(R u37 Z2714 37),(R (R Z7661 u40 40) u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u44 Z569 44),Z3603,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1219,(R Z4831 u8 8),Z1219,Z1219⟩,⟨(R Z2168 u98 98),(R (R Z6369 u40 40) u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,Z2892⟩,⟨⟨Z731,Z3866,Z731,Z731⟩,⟨(R u91 Z1384 91),(R Z5070 u14 14),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2367,(R (R Z6797 u4 4) u35 35),Z2367,Z2367⟩,Z3091⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3270,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z909 u22 22),Z4396,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u27 Z1566 27),Z5295,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2574,(R (R Z7269 u40 40) u104 104),Z2574,Z2574⟩⟩,⟨⟨Z406,Z3420,Z406,Z406⟩,⟨(R u86 (R u85 Z1124 85) 86),Z4716,(R u86 (R u85 Z1124 85) 86),(R u86 (R u85 Z1124 85) 86)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z5966 u4 4),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R (R Z7772 u35 35) u40 40) u52 52) u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z617 u108 108),Z3665,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u86 Z1239 86),(R Z4885 u8 8),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨(R u44 Z2227 44),(R (R (R Z6570 u35 35) u40 40) u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2931 121)⟩,⟨⟨Z759,(R (R Z3980 u8 8) u14 14),Z759,Z759⟩,⟨(R u27 Z1401 27),(R Z5109 u14 14),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2398,(R (R Z6878 u4 4) u52 52),Z2398,Z2398⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3289,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u27 Z945 27),Z4472,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1614,Z5621,Z1614,Z1614⟩,⟨Z2623,(R (R Z7376 u40 40) u104 104),Z2623,Z2623⟩⟩,⟨⟨Z488,Z3491,Z488,Z488⟩,⟨(R u86 Z1140 86),(R (R Z4757 u8 8) u14 14),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1958,(R (R Z6070 u40 40) u104 104),Z1958,Z1958⟩,⟨Z2821,(R (R Z7810 u40 40) u104 104),Z2821,Z2821⟩⟩,⟨⟨(R Z668 u69 69),Z3757,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4910 u14 14),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R (R Z6613 u40 40) u52 52) u104 104),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,(R u57 Z2947 57)⟩,⟨⟨Z783,(R Z4048 u8 8),Z783,Z783⟩,⟨(R Z1469 u21 21),(R Z5129 u14 14),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2425,(R (R Z6951 u40 40) u104 104),Z2425,Z2425⟩,Z3182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3208,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z815,(R Z4168 u14 14),Z815,Z815⟩,⟨(R (R Z1524 u14 14) u22 22),(R Z5169 u14 14),(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,⟨Z2464,(R (R Z7060 u40 40) u104 104),Z2464,Z2464⟩⟩,⟨⟨(R Z322 u8 8),Z3310,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1019,Z4600,Z1019,Z1019⟩,⟨Z1646,Z5746,Z1646,Z1646⟩,⟨Z2691,(R (R Z7514 u40 40) u104 104),Z2691,Z2691⟩⟩,⟨⟨(R u91 Z541 91),Z3574,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1186 85),(R Z4785 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 (R u34 Z2128 34) 44),(R (R Z6264 u40 40) u104 104),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,Z2858⟩,⟨⟨Z716,Z3829,Z716,Z716⟩,⟨(R u27 Z1362 27),Z5029,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2335,(R (R (R Z6723 u4 4) u40 40) u104 104),Z2335,Z2335⟩,Z2998⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3257,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z852 u21 21),Z4272,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u86 Z1543 86),(R Z5191 u14 14),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2537,Z7185,Z2537,Z2537⟩⟩,⟨⟨Z384,Z3378,Z384,Z384⟩,⟨Z1040,Z4668,Z1040,Z1040⟩,⟨(R u36 (R u34 Z1726 34) 36),Z5852,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7665 u40 40) u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z592,Z3615,Z592,Z592⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z4842 u8 8),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u44 Z2177 44),(R (R Z6461 u40 40) u104 104),(R u44 Z2177 44),(R u44 Z2177 44)⟩,Z2903⟩,⟨⟨Z738,Z3875,Z738,Z738⟩,⟨(R u91 Z1389 91),(R Z5075 u14 14),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2373,(R (R Z6830 u4 4) u35 35),Z2373,Z2373⟩,(R Z3101 u108 108)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3274,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z918,Z4412,Z918,Z918⟩,⟨(R u91 Z1580 91),Z5523,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2585,(R (R Z7299 u40 40) u104 104),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z437 65),Z3443,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u86 (R u85 Z1128 85) 86),Z4732,(R u86 (R u85 Z1128 85) 86),(R u86 (R u85 Z1128 85) 86)⟩,⟨(R u101 Z1892 101),(R (R Z5993 u4 4) u35 35),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u86 Z2792 86),(R Z7782 u35 35),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R Z639 u14 14),Z3697,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u86 Z1243 86),(R Z4891 u8 8),(R u86 Z1243 86),(R u86 Z1243 86)⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z6581 u35 35),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,(R u121 Z2935 121)⟩,⟨⟨Z764,(R Z4000 u8 8),Z764,Z764⟩,⟨Z1420,(R Z5113 u14 14),Z1420,Z1420⟩,⟨Z2406,Z6905,Z2406,Z2406⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3294,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z970 91),Z4492,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1620,Z5659,Z1620,Z1620⟩,⟨Z2632,(R (R Z7426 u40 40) u104 104),Z2632,Z2632⟩⟩,⟨⟨Z498,Z3510,Z498,Z498⟩,⟨Z1154,(R (R Z4762 u8 8) u14 14),Z1154,Z1154⟩,⟨(R u101 Z1995 101),(R Z6134 u35 35),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2828,(R (R (R Z7814 u40 40) u52 52) u104 104),Z2828,Z2828⟩⟩,⟨⟨Z699,Z3786,Z699,Z699⟩,⟨Z1324,(R Z4915 u14 14),Z1324,Z1324⟩,⟨(R u37 Z2281 37),(R (R Z6617 u40 40) u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4080,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1476,(R Z5135 u14 14),Z1476,Z1476⟩,⟨Z2430,(R Z6983 u35 35),Z2430,Z2430⟩,Z3188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3219,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z819,(R Z4188 u14 14),Z819,Z819⟩,⟨(R u86 Z1528 86),(R Z5173 u14 14),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7120 u40 40) u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨Z331,Z3314,Z331,Z331⟩,⟨Z1027,Z4616,Z1027,Z1027⟩,⟨Z1650,Z5750,Z1650,Z1650⟩,⟨(R Z2697 u100 100),(R (R Z7540 u40 40) u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u91 Z550 91),Z3582,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1190 85),(R Z4794 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u34 Z2135 34),(R (R Z6317 u40 40) u104 104),(R u34 Z2135 34),(R u34 Z2135 34)⟩,Z2868⟩,⟨⟨Z720,Z3841,Z720,Z720⟩,⟨(R u27 Z1374 27),(R Z5060 u14 14),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R Z2353 u14 14) u38 38),(R (R Z6755 u4 4) u35 35),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3262,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4300,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1549,Z5204,Z1549,Z1549⟩,⟨(R u34 Z2551 34),(R (R Z7207 u40 40) u104 104),(R u34 Z2551 34),(R u34 Z2551 34)⟩⟩,⟨⟨Z391,Z3386,Z391,Z391⟩,⟨(R u86 (R u85 Z1072 85) 86),Z4684,(R u86 (R u85 Z1072 85) 86),(R u86 (R u85 Z1072 85) 86)⟩,⟨(R Z1813 u100 100),Z5871,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7706 u40 40) u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z603,Z3632,Z603,Z603⟩,⟨(R u86 Z1230 86),(R Z4852 u8 8),(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R Z2217 u108 108),Z6469,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R Z2910 u104 104)⟩,⟨⟨Z749,Z3881,Z749,Z749⟩,⟨(R u91 Z1393 91),(R Z5085 u14 14),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2378,(R (R (R Z6852 u4 4) u35 35) u52 52),Z2378,Z2378⟩,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z175,Z3278,Z175,Z175⟩,⟨Z924,Z4436,Z924,Z924⟩,⟨(R u91 Z1590 91),Z5552,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2592 u98 98),(R (R (R Z7362 u35 35) u40 40) u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z455,Z3463,Z455,Z455⟩,⟨(R u86 Z1132 86),(R Z4742 u8 8),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u101 Z1898 101),(R (R (R Z6000 u4 4) u40 40) u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2800,(R Z7794 u35 35),Z2800,Z2800⟩⟩,⟨⟨Z644,Z3743,Z644,Z644⟩,⟨Z1247,(R Z4901 u8 8),Z1247,Z1247⟩,⟨(R u44 Z2235 44),(R (R Z6605 u40 40) u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2939 121)⟩,⟨⟨Z770,(R Z4020 u8 8),Z770,Z770⟩,⟨(R u91 Z1424 91),(R Z5118 u14 14),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2414,Z6920,Z2414,Z2414⟩,Z3172⟩⟩,⟨⟨⟨(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),Z3298,(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38)⟩,⟨(R u91 Z979 91),Z4512,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1627,Z5684,Z1627,Z1627⟩,⟨Z2642,(R (R (R Z7453 u35 35) u40 40) u104 104),Z2642,Z2642⟩⟩,⟨⟨Z504,Z3540,Z504,Z504⟩,⟨Z1158,(R (R Z4767 u8 8) u14 14),Z1158,Z1158⟩,⟨(R u101 Z1999 101),(R (R Z6140 u40 40) u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2833⟩,⟨⟨Z703,Z3810,Z703,Z703⟩,⟨Z1330,(R Z4919 u14 14),Z1330,Z1330⟩,⟨(R u37 Z2291 37),(R (R Z6621 u40 40) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z802 u8 8),Z4100,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u85 Z1487 85),(R Z5144 u14 14),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2434,(R (R Z7005 u35 35) u52 52),Z2434,Z2434⟩,Z3195⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41156 ok41156)
