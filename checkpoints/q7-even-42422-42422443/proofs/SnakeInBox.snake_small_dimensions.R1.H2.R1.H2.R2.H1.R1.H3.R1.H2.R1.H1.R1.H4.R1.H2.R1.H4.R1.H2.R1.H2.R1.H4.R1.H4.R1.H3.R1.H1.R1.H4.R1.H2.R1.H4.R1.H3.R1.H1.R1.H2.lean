import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s41359 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224555201) (lf 8707755012281399296048) (lf 57349)) (node (lf 11745435815) (lf 1135014320561684532) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489704943750) (lf 7822257255745224917044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121016421) (lf 1153030368271532102) (lf 8121016421) (lf 8121016421))) (node (node (lf 149536802865166) (lf 3506485) (lf 149536802865166) (lf 149536802865166)) (node (lf 8781505959783715618958) (lf 1144040762276560998) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223439) (lf 9150593972437638709312) (lf 6510223439) (lf 6510223439)) (node (lf 69826572574767) (lf 9445525677347623534606) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12416458905) (lf 3195245) (lf 12416458905) (lf 12416458905)) (node (lf 1564823) (lf 8486367051903113101342) (lf 1564823) (lf 1564823)) (node (lf 1008923978503880856) (lf 9372081032898448162936) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2023635) (lf 9445624759837960749076) (lf 2023635) (lf 2023635))) (node (node (lf 2214846489) (lf 878297595452440606) (lf 2214846489) (lf 2214846489)) (node (lf 8523341871) (lf 8412526040109193527340) (lf 8523341871) (lf 8523341871)) (node (lf 53332689952801) (lf 891811143248035872) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224719085) (lf 7231916398394055458848) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597603) (lf 3416479) (lf 8781541999571487998020) (lf 1597603)) (node (lf 11879653541) (lf 1008913531800387648) (lf 11879653541) (lf 11879653541)) (node (lf 1712329) (lf 8412616116499787612212) (lf 1712329) (lf 1712329)) (node (lf 8121098281) (lf 1112519965682810988) (lf 8121098281) (lf 8121098281))) (node (node (lf 46732801155093) (lf 3547567) (lf 46732801155093) (lf 46732801155093)) (node (lf 91882494649641645491191848) (lf 8412580072309605793816) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5839151123) (lf 9372081002112122585152) (lf 5839151123) (lf 5839151123)) (node (lf 9372026984762097385646) (lf 8707863079980758712334) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 981886983952621714) (lf 3252619) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526453) (lf 9150620975343705309214) (lf 12953526453) (lf 12953526453)) (node (lf 1126021967331868826) (lf 1112497969141694478) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8389566517) (lf 8191075029336124031002) (lf 8389566517) (lf 8389566517))) (node (node (lf 123705863954585) (lf 878304193193394216) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862469153) (lf 9371954890327439704108) (lf 70922862469153) (lf 70922862469153)) (node (lf 141302345375905) (lf 1112485875990003748) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358887647) (lf 8781541979780278698016) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11342651527) (lf 3293461) (lf 8781650087062056714310) (lf 11342651527)) (node (lf 368677) (lf 963886881576763476) (lf 368677) (lf 368677)) (node (lf 1925315) (lf 8855473082258443518004) (lf 1925315) (lf 1925315)) (node (lf 1126030764565946594) (lf 6051225688587089690638) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 954862087250813074) (lf 3342667) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 434227) (lf 8264925057125391384604) (lf 434227) (lf 434227)) (node (lf 14295802005) (lf 9372026963314640552008) (lf 14295802005) (lf 14295802005)) (node (lf 70926084186193) (lf 7231844334202947633172) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 87971467575444) (lf 3539327) (lf 87971467575444) (lf 87971467575444)) (node (lf 137451705688242) (lf 8855301938875533361192) (lf 137451705688242) (lf 137451705688242)) (node (lf 1826911) (lf 1112485874916261908) (lf 1826911) (lf 1826911)) (node (lf 974935) (lf 8707655920994969059354) (lf 974935) (lf 974935))) (node (node (lf 11208532131) (lf 954870334929666092) (lf 11208532131) (lf 11208532131)) (node (lf 565315) (lf 8264979110216524578862) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 891811144321777712) (lf 7315693605) (lf 7315693605)) (node (lf 70927023808609) (lf 8707655926492527198244) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 2080497671) (lf 3178789) (lf 2080497671) (lf 2080497671)) (node (lf 3154436111) (lf 1035951072684589152) (lf 3154436111) (lf 3154436111)) (node (lf 5302181903) (lf 8855464078357723643962) (lf 5302181903) (lf 5302181903)) (node (lf 139104396091621) (lf 8781370833098833657870) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1253401) (lf 3195229) (lf 1253401) (lf 1253401)) (node (lf 1098979476296319140) (lf 8486258965512056012830) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711950551) (lf 8855473106447699329120) (lf 16711950551) (lf 16711950551)) (node (lf 141303419117745) (lf 7305703368091958116372) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 122606352326799) (lf 1116999920173121560) (lf 122606352326799) (lf 122606352326799)) (node (lf 8389140525) (lf 8855464068462118993960) (lf 8389140525) (lf 8389140525)) (node (lf 122610245099679) (lf 806241100657721370) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980599003) (lf 8781587012478017601562) (lf 16980599003) (lf 16980599003))) (node (node (lf 125905424130211) (lf 1080971124630487086) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026932878649893058) (lf 8855392014166615818286) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1099004218327990436) (lf 1112503470323793988) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 116061638501487749844697152) (lf 8781587017975575740452) (lf 116061638501487749844697152) (lf 116061638501487749844697152))))) (node (node (node (node (lf 155655) (lf 141303419248833) (lf 8707800048277673082928) (lf 155655)) (node (lf 15503515811) (lf 954870335869190202) (lf 15503515811) (lf 15503515811)) (node (lf 5436416071) (lf 8855274923874838855732) (lf 5436416071) (lf 5436416071)) (node (lf 7584145481) (lf 1112518864292118608) (lf 7584145481) (lf 7584145481))) (node (node (lf 1204243) (lf 3424567) (lf 1204243) (lf 1204243)) (node (lf 35737416622121) (lf 1144046259834699888) (lf 35737416622121) (lf 35737416622121)) (node (lf 7584096337) (lf 8855464081656258527296) (lf 7584096337) (lf 7584096337)) (node (lf 110621361578709332567638062) (lf 8707745986390446866446) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10404224882845128286226) (lf 3342701) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 2023575) (lf 9298059819944828796958) (lf 2023575) (lf 2023575)) (node (lf 1117015867118911640) (lf 1112473779885522958) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2056371) (lf 9445669795834234535956) (lf 2056371) (lf 2056371))) (node (node (lf 53330676293663) (lf 900827138461597726) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575583) (lf 8412553061706957799468) (lf 12953575583) (lf 12953575583)) (node (lf 8657838113) (lf 936836691409895456) (lf 8657838113) (lf 8657838113)) (node (lf 140754468946156) (lf 8707655924293503942688) (lf 140754468946156) (lf 140754468946156)))) (node (node (node (lf 4630814725) (lf 3162383) (lf 8781587035567761784900) (lf 4630814725)) (node (lf 3959808045) (lf 1116999922857476160) (lf 3959808045) (lf 3959808045)) (node (lf 745539) (lf 9371846808334429126708) (lf 745539) (lf 745539)) (node (lf 13282196226605658472488) (lf 5682263785514463297550) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 83418980840616371454885892) (lf 3260741) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106114751783081) (lf 9298167903037351002136) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134419) (lf 9298167929425630068808) (lf 14430134419) (lf 14430134419)) (node (lf 70926084202605) (lf 9445795893325266255886) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 2214830107) (lf 3449251) (lf 2214830107) (lf 2214830107)) (node (lf 12953526441) (lf 9297933724652820332584) (lf 12953526441) (lf 12953526441)) (node (lf 8389353557) (lf 1062927584633184270) (lf 8389353557) (lf 8389353557)) (node (lf 16712114405) (lf 6493992588950267789338) (lf 16712114405) (lf 16712114405))) (node (node (lf 123708011454621) (lf 963877533915988008) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744801) (lf 9298239971626505338924) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504023779) (lf 1112497970618089508) (lf 15504023779) (lf 15504023779)) (node (lf 140203773386943) (lf 8781587015776552484896) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 11275534470) (lf 3424537) (lf 8707863116264642429008) (lf 11275534470)) (node (lf 59926672416805) (lf 1080980471888609364) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906513101) (lf 7896071256936496496698) (lf 15906513101) (lf 15906513101)) (node (lf 68727060930661) (lf 7674539167076483022862) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2080579607) (lf 3260753) (lf 2080579607) (lf 2080579607)) (node (lf 1482931) (lf 9298023790048298139676) (lf 1482931) (lf 1482931)) (node (lf 12618104422856248672278) (lf 9150593983432754987092) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8657969201) (lf 8707583860102396117012) (lf 8657969201) (lf 8657969201))) (node (node (lf 18144022421519) (lf 878288798956634136) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362559533) (lf 8486403086197690269736) (lf 4362559533) (lf 4362559533)) (node (lf 69825498701855) (lf 936830091722645524) (lf 69825498701855) (lf 69825498701855)) (node (lf 2023639) (lf 7674728324857902694426) (lf 2023639) (lf 2023639))) (node (node (lf 29140078370853) (lf 1080971124496269356) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 8265006131814288850990) (lf 1630403) (lf 1630403)) (node (lf 64328745918533) (lf 999897535378866224) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023611969) (lf 7674728330355460833316) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 9961593105864873598982) (lf 3309861) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 7449468943) (lf 1135030264486920288) (lf 7449468943) (lf 7449468943)) (node (lf 14027448519) (lf 9150666026733141884986) (lf 14027448519) (lf 14027448519)) (node (lf 9298240007368016167116) (lf 7305649321597894688782) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1261038684137005078) (lf 3342685) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 466967) (lf 6862972508620426952734) (lf 466967) (lf 466967)) (node (lf 16711868569) (lf 9298276029010826690656) (lf 16711868569) (lf 16711868569)) (node (lf 1153054011731607728) (lf 8781442893991406600212) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 105014032031887) (lf 810733699330375708) (lf 105014032031887) (lf 105014032031887)) (node (lf 11658630516849915559964) (lf 9298194933431208296488) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 140202699579551) (lf 891811142845382682) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114816699) (lf 9445732849527552720922) (lf 17114816699) (lf 17114816699))) (node (node (lf 125905692598437) (lf 1144021519413788718) (lf 125905692598437) (lf 125905692598437)) (node (lf 47834058006599) (lf 8486529190285791756334) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927779) (lf 1112518863486812228) (lf 7449927779) (lf 7449927779)) (node (lf 141304359002305) (lf 9445732855025110859812) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 548883) (lf 9482770506746634698944) (lf 8781650074967428808752) (lf 548883)) (node (lf 8486285992611741450374) (lf 1035935129162006586) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 7379562419573154644020) (lf 13490512069) (lf 13490512069)) (node (lf 6912811049) (lf 1153035865829670992) (lf 6912811049) (lf 6912811049))) (node (node (lf 82814444134824463330082835) (lf 3277117) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 62126769446959) (lf 8412417942723020161048) (lf 62126769446959) (lf 62126769446959)) (node (lf 8855446076609906966728) (lf 8855473088855513284672) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192058031) (lf 8191246159524894654478) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87421711769747) (lf 3285391) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825639449) (lf 8855446048566051340318) (lf 3825639449) (lf 3825639449)) (node (lf 1007707) (lf 1112479277443743758) (lf 1007707) (lf 1007707)) (node (lf 9224480056518695862450) (lf 8781713109969049321492) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6509830169) (lf 1035935127282958366) (lf 6509830169) (lf 6509830169)) (node (lf 17114325179) (lf 8855301941074556616748) (lf 17114325179) (lf 17114325179)) (node (lf 17248821471) (lf 1062937480976498720) (lf 17248821471) (lf 17248821471)) (node (lf 70927023726687) (lf 7674728328156437577760) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1171591) (lf 3326223) (lf 9445732872617296904260) (lf 1171591)) (node (lf 1342130966160048162) (lf 963880284506996808) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1695949) (lf 9150548929844295155764) (lf 1695949) (lf 1695949)) (node (lf 909419) (lf 7231790287708884205582) (lf 909419) (lf 909419))) (node (node (lf 99516339626131) (lf 3227975) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030833321) (lf 9298239960631389061144) (lf 132503030833321) (lf 132503030833321)) (node (lf 5704933397) (lf 9150611991234194735176) (lf 5704933397) (lf 5704933397)) (node (lf 7584211025) (lf 6493947549655459119124) (lf 7584211025) (lf 7584211025))) (node (node (lf 2214830101) (lf 3187075) (lf 2214830101) (lf 2214830101)) (node (lf 16711622825) (lf 8486285992607378423848) (lf 16711622825) (lf 16711622825)) (node (lf 8389402653) (lf 1071934784022142990) (lf 8389402653) (lf 8389402653)) (node (lf 16980549845) (lf 8191093043734633545754) (lf 16980549845) (lf 16980549845))) (node (node (lf 8265006124671624773784) (lf 1080971124227833896) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197630113) (lf 7084360467899201519662) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 1112511164757819428) (lf 15504007331) (lf 15504007331)) (node (lf 9445881518900173848766) (lf 9445732852826087604256) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13423149208) (lf 3162395) (lf 9445795929609149972560) (lf 13423149208)) (node (lf 130304007577765) (lf 1008923977362178134) (lf 130304007577765) (lf 130304007577765)) (node (lf 1941709) (lf 9371810782835944980538) (lf 1941709) (lf 1941709)) (node (lf 13429788193594314408036) (lf 9445426598155821203470) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10671562903) (lf 3391829) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 9298167905236374257692) (lf 1482805) (lf 1482805)) (node (lf 14967038103) (lf 8855446079352376918102) (lf 14967038103) (lf 14967038103)) (node (lf 132507192107217) (lf 7231862348601457147924) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 52228882915343) (lf 878307490654584856) (lf 52228882915343) (lf 52228882915343)) (node (lf 3959857181) (lf 9371846801737359360040) (lf 3959857181) (lf 3959857181)) (node (lf 105784551419033653416149022) (lf 1062947928283119636) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16712114361) (lf 9445615755937240875034) (lf 16712114361) (lf 16712114361))) (node (node (lf 88253503491431971867082756) (lf 878304193596047406) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042054213) (lf 9150449847353957941294) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 1071953475719815216) (lf 125909316706469) (lf 125909316706469)) (node (lf 70926889525345) (lf 9445615761434799013924) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 113260302033030) (lf 3244331) (lf 113260302033030) (lf 113260302033030)) (node (lf 131404458762415) (lf 1080989267981631588) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966972615) (lf 8486403099391829803072) (lf 14966972615) (lf 14966972615)) (node (lf 9298226494919463764140) (lf 8781388847497343172622) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10805780631) (lf 3342687) (lf 10805780631) (lf 10805780631)) (node (lf 1564857) (lf 9371729702649489375262) (lf 1564857) (lf 1564857)) (node (lf 16711852233) (lf 9150621013826612281444) (lf 16711852233) (lf 16711852233)) (node (lf 111830139851395718072385586) (lf 8191237155624174780436) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122608365592719) (lf 963877533110681628) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564735) (lf 7379481350381815316524) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161129118) (lf 1112518860668239898) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2072701) (lf 6493992592248802672672) (lf 2072701) (lf 2072701))) (node (node (lf 1026915284316102818) (lf 954870335466537012) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 98531217785703672605851654) (lf 8855473078959908634670) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 1153029268759904324) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304358904033) (lf 7305793455477668479024) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 9445804919216218685488) (lf 1335431)) (node (lf 97318121824421) (lf 1144021520219095098) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646791) (lf 8486367063997741006900) (lf 1646791) (lf 1646791)) (node (lf 8121000009) (lf 1071978769118249054) (lf 8121000009) (lf 8121000009))) (node (node (lf 14161240211) (lf 3375425) (lf 14161240211) (lf 14161240211)) (node (lf 7583703085) (lf 6862999526919656341528) (lf 7583703085) (lf 7583703085)) (node (lf 1080987069898670280) (lf 9298239982621621616704) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9372026984762366017742) (lf 8191291195521168441358) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 837756402579759250) (lf 3391859) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120705081) (lf 9150611968144450551838) (lf 8120705081) (lf 8120705081)) (node (lf 16846151899) (lf 1112485874513608718) (lf 16846151899) (lf 16846151899)) (node (lf 8121131093) (lf 6493974574551758274586) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521357631641) (lf 1144021518340046878) (lf 88521357631641) (lf 88521357631641)) (node (lf 1581121) (lf 8486403088396713525292) (lf 1581121) (lf 1581121)) (node (lf 141302345490593) (lf 1112519960582537248) (lf 141302345490593) (lf 141302345490593)) (node (lf 115457138711701987074490430) (lf 9445615759235775758368) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 10134610055) (lf 3178773) (lf 8707800060372300988486) (lf 10134610055)) (node (lf 1417261) (lf 1080973874818842696) (lf 1417261) (lf 1417261)) (node (lf 1695939) (lf 9150593965840568942644) (lf 1695939) (lf 1695939)) (node (lf 15906726115) (lf 8707529813608332689422) (lf 15906726115) (lf 15906726115))) (node (node (lf 117110136316053) (lf 3195211) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080961229026328744) (lf 9150341751067296202780) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12544308434414017740820) (lf 9150620998433449492552) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 62129856716849) (lf 8707556838504631844884) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88521223397525) (lf 3383707) (lf 88521223397525) (lf 88521223397525)) (node (lf 516155) (lf 9150422822457658785832) (lf 516155) (lf 516155)) (node (lf 12839492374438240485404) (lf 806232304161914900) (lf 12839492374438240485404) (lf 12839492374438240485404)) (node (lf 16443416757) (lf 7231916395095520575514) (lf 16443416757) (lf 16443416757))) (node (node (lf 1335331) (lf 878297596391964716) (lf 1335331) (lf 1335331)) (node (lf 1153027620231053472) (lf 8855247898978539700270) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6778806341) (lf 1071955128611618852) (lf 6778806341) (lf 6778806341)) (node (lf 70927023841393) (lf 7231916400593078714404) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1671340) (lf 3293467) (lf 9445804944504986124382) (lf 1671340)) (node (lf 1433647) (lf 1117010368419266646) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 9298122885732774887482) (lf 7449747535) (lf 7449747535)) (node (lf 13429788193594314358828) (lf 7305631307199385174030) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10671546503) (lf 3424599) (lf 10671546503) (lf 10671546503)) (node (lf 7852171285) (lf 9150666010240467468316) (lf 7852171285) (lf 7852171285)) (node (lf 14430150857) (lf 8486529217773582450784) (lf 14430150857) (lf 14430150857)) (node (lf 132507191877809) (lf 8707601874500905631764) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 122606352326811) (lf 1008913529116033048) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362510381) (lf 9298122875837170237480) (lf 4362510381) (lf 4362510381)) (node (lf 123710025195679) (lf 806232304564568090) (lf 123710025195679) (lf 123710025195679)) (node (lf 8523849851) (lf 8781541976481743814682) (lf 8523849851) (lf 8523849851))) (node (node (lf 88255274414894044026257412) (lf 963877534318641198) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 8855337970971087274030) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134705543946405) (lf 1153057306105086000) (lf 134705543946405) (lf 134705543946405)) (node (lf 70926621089857) (lf 8781541981979301953572) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 3288604687) (lf 3178801) (lf 3288604687) (lf 3288604687)) (node (lf 855780697969049742) (lf 1144039662764933220) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14966972559) (lf 8855401031261475225664) (lf 14966972559) (lf 14966972559)) (node (lf 69826572574827) (lf 7674638246268285353998) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10805780629) (lf 3162467) (lf 10805780629) (lf 10805780629)) (node (lf 1564851) (lf 8412553054010376405022) (lf 1564851) (lf 1564851)) (node (lf 15101141145) (lf 9372026979807314968678) (lf 15101141145) (lf 15101141145)) (node (lf 2007251) (lf 7674737328758622568468) (lf 2007251) (lf 2007251))) (node (node (lf 8191210140627843104910) (lf 1116999920441557020) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523358271) (lf 9150368781461153497132) (lf 8523358271) (lf 8523358271)) (node (lf 6510338129) (lf 806241101060374560) (lf 6510338129) (lf 6510338129)) (node (lf 1056893) (lf 8191093047033168429088) (lf 1056893) (lf 1056893))) (node (node (lf 3154452519) (lf 1035935128759353396) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489772093634) (lf 9298239972726016966702) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1108012517094375590) (lf 1112503470458011718) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 141304224751841) (lf 8781532981377116962864) (lf 141304224751841) (lf 141304224751841)))))) (node (node (node (node (node (lf 155653) (lf 141303956250849) (lf 8781541988576371720240) (lf 155653)) (node (lf 11342766215) (lf 1144021519816441908) (lf 11342766215) (lf 11342766215)) (node (lf 1646665) (lf 7896044232040197341236) (lf 1646665) (lf 1646665)) (node (lf 6913040457) (lf 999913478498795600) (lf 6913040457) (lf 6913040457))) (node (node (lf 149538950479886) (lf 3522869) (lf 149538950479886) (lf 149538950479886)) (node (lf 1071961176664227982) (lf 1117024662070427760) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965263) (lf 9298167925027583557696) (lf 7583965263) (lf 7583965263)) (node (lf 69826438291503) (lf 7305793436785970806798) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1319065) (lf 3244397) (lf 1319065) (lf 1319065)) (node (lf 2023615) (lf 8855301933377975222302) (lf 2023615) (lf 2023615)) (node (lf 1117015867253227672) (lf 806225706689396750) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2023603) (lf 8191291198819703324692) (lf 2023603) (lf 2023603))) (node (node (lf 53328528793625) (lf 878300893987373086) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341855) (lf 8855247897879028072492) (lf 8523341855) (lf 8523341855)) (node (lf 70925010329633) (lf 1112497970349654048) (lf 70925010329633) (lf 70925010329633)) (node (lf 1153060609606975724) (lf 7305703374689027883040) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 106663500726406) (lf 3514795) (lf 9445624786226239815748) (lf 106663500726406)) (node (lf 12416524453) (lf 1026927930309902400) (lf 12416524453) (lf 12416524453)) (node (lf 647235) (lf 8486403092794760036404) (lf 647235) (lf 647235)) (node (lf 7583899689) (lf 1153051255569743923) (lf 7583899689) (lf 7583899689))) (node (node (lf 83417800140907063963435012) (lf 3178821) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318524526761) (lf 9298023787849274884120) (lf 97318524526761) (lf 97318524526761)) (node (lf 102157552558725185994768402) (lf 8412670170690432434248) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9372022478413690945710) (lf 8781650056275731136526) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1286173) (lf 3375481) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 9371981904228622581790) (lf 12416622761) (lf 12416622761)) (node (lf 6510305365) (lf 936847138313863182) (lf 6510305365) (lf 6510305365)) (node (lf 7852564533) (lf 8707583863400931000346) (lf 7852564533) (lf 7852564533))) (node (node (lf 123708011454623) (lf 878307491728326696) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228421268019740704) (lf 8486529189186280128556) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1153045214564843680) (lf 882803944261713956) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304358887615) (lf 9445624766435030515744) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13490135175) (lf 3326229) (lf 8781713137456840015942) (lf 13490135175)) (node (lf 7315234853) (lf 1008922877850550356) (lf 7315234853) (lf 7315234853)) (node (lf 1925339) (lf 9298194940028278063156) (lf 1925339) (lf 1925339)) (node (lf 1941613) (lf 6493947546356924235790) (lf 1941613) (lf 1941613))) (node (node (lf 954862087519248530) (lf 3178833) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 483379) (lf 8855220867485170778140) (lf 483379) (lf 483379)) (node (lf 1098995421161226388) (lf 9298276015816687157320) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 70926084186161) (lf 7305631310497920057364) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1302559) (lf 3178881) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078618) (lf 9150449844055423057960) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690034775) (lf 882803943187972116) (lf 53332690034775) (lf 53332690034775)) (node (lf 2040055) (lf 8781442897289941483546) (lf 2040055) (lf 2040055))) (node (node (lf 15235063971) (lf 1008913530458210348) (lf 15235063971) (lf 15235063971)) (node (lf 581699) (lf 8412553062806469427246) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1112497971423395888) (lf 7852564549) (lf 7852564549)) (node (lf 70927023808577) (lf 8781442902787499622436) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 3154370575) (lf 3195173) (lf 3154370575) (lf 3154370575)) (node (lf 7449468967) (lf 1080987063388209219) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 9150611983537613340730) (lf 7449862223) (lf 7449862223)) (node (lf 132507057823917) (lf 9445453619753585475598) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1261025489527685140) (lf 3244381) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1098979476296319124) (lf 9150341752166807830558) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101255833) (lf 9150666047623862812768) (lf 15101255833) (lf 15101255833)) (node (lf 1153054011731837136) (lf 7674638249566820237332) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 122608365609119) (lf 1135014318682636312) (lf 122608365609119) (lf 122608365609119)) (node (lf 8389140509) (lf 9150611973642008690728) (lf 8389140509) (lf 8389140509)) (node (lf 140202699612319) (lf 1112485875318915098) (lf 140202699612319) (lf 140202699612319)) (node (lf 16980598971) (lf 9445669799132769419290) (lf 16980598971) (lf 16980598971))) (node (node (lf 99517413499043) (lf 1116999921649516590) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026937276696404162) (lf 8486511175887282241582) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9003074083391570215076) (lf 999906881429028932) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304359002361) (lf 9445669804630327558180) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 286727) (lf 9482770506747171700960) (lf 8781587024572645507120) (lf 286727)) (node (lf 11745419399) (lf 963877535123947578) (lf 11745419399) (lf 11745419399)) (node (lf 5436416069) (lf 9150422829054728552500) (lf 5436416069) (lf 5436416069)) (node (lf 7584145449) (lf 1071971067906097203) (lf 7584145449) (lf 7584145449))) (node (node (lf 1543675923) (lf 3506487) (lf 1543675923) (lf 1543675923)) (node (lf 3288719401) (lf 1135043458626453624) (lf 3288719401) (lf 3288719401)) (node (lf 12396716473473078771784) (lf 9150611986836148224064) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 110621361578709332299202606) (lf 8781532962685419290638) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10404368998033204142098) (lf 3162479) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9076653869361316282518) (lf 9371846796239801221150) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1794139) (lf 806232303759261710) (lf 1794139) (lf 1794139)) (node (lf 1859795) (lf 8707863083279293595668) (lf 1859795) (lf 1859795))) (node (node (lf 2214830105) (lf 954870333990141982) (lf 2214830105) (lf 2214830105)) (node (lf 17114341567) (lf 8855274919476792344620) (lf 17114341567) (lf 17114341567)) (node (lf 70925010214945) (lf 1112503467907874848) (lf 70925010214945) (lf 70925010214945)) (node (lf 139105000128748) (lf 8781442900588476366880) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1105927) (lf 3211535) (lf 9445669822222513602628) (lf 1105927)) (node (lf 7181033517) (lf 1135014321366990912) (lf 7181033517) (lf 7181033517)) (node (lf 876611) (lf 8412670159695316156468) (lf 876611) (lf 876611)) (node (lf 1925227) (lf 5903624714399380570126) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840616371656237060) (lf 3293509) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 132503030849705) (lf 8486529178191163850776) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698569875) (lf 9371954905720602493000) (lf 14698569875) (lf 14698569875)) (node (lf 62129856946257) (lf 9445804900524521013262) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1946378261) (lf 3473785) (lf 1946378261) (lf 1946378261)) (node (lf 12953526425) (lf 6641611585233067819048) (lf 12953526425) (lf 12953526425)) (node (lf 6107602973) (lf 1062947927880466446) (lf 6107602973) (lf 6107602973)) (node (lf 16712114389) (lf 7231862351899992031258) (lf 16712114389) (lf 16712114389))) (node (node (lf 123708011454617) (lf 1008913530189774888) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288670369) (lf 9298276000423524368428) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772459235) (lf 936847139790258212) (lf 15772459235) (lf 15772459235)) (node (lf 9445881521099734106334) (lf 9445669802431304302624) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13423018118) (lf 3473689) (lf 8781650092559614853200) (lf 13423018118)) (node (lf 7315267629) (lf 1117009268907638868) (lf 7315267629) (lf 7315267629)) (node (lf 1712333) (lf 8265006138411358617658) (lf 1712333) (lf 1712333)) (node (lf 62129722662957) (lf 8191048001141289992206) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5838675991) (lf 3293521) (lf 5838675991) (lf 5838675991)) (node (lf 1532083) (lf 9371846795140289593372) (lf 1532083) (lf 1532083)) (node (lf 12618104419007622332438) (lf 9298167936022699835476) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7583965233) (lf 8781370836397368541204) (lf 7583965233) (lf 7583965233))) (node (node (lf 34636831121423) (lf 878297595049787416) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362559517) (lf 8855337967672552390696) (lf 4362559517) (lf 4362559517)) (node (lf 69825364451359) (lf 936847138716516372) (lf 69825364451359) (lf 69825364451359)) (node (lf 2039929) (lf 8191237158922709663770) (lf 2039929) (lf 2039929))) (node (node (lf 55528357437477) (lf 1116999921515298860) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728707) (lf 8412580084404233699374) (lf 1728707) (lf 1728707)) (node (lf 59930162274341) (lf 1112511165563125808) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926889590897) (lf 8191237164420267802660) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 96217938911367) (lf 3326245) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524477583) (lf 1144037463741677664) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966989007) (lf 9298239979323086733370) (lf 14966989007) (lf 14966989007)) (node (lf 9298240007368016167084) (lf 7674584203072756809742) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1261038684137005076) (lf 3162463) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 516119) (lf 8264925058224903012382) (lf 516119) (lf 516119)) (node (lf 15101239497) (lf 9372063005305799114848) (lf 15101239497) (lf 15101239497)) (node (lf 1153054011597390000) (lf 9445525680646158417940) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 122606218076303) (lf 878307490923020316) (lf 122606218076303) (lf 122606218076303)) (node (lf 11658900736126495326236) (lf 9150666016837537234984) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 9371954918371161194702) (lf 936847139119169562) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16846250171) (lf 8781713113267584204826) (lf 16846250171) (lf 16846250171))) (node (node (lf 125906229469349) (lf 878304193998700596) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687899719) (lf 8855464071760653877294) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913024071) (lf 1071964470836232243) (lf 6913024071) (lf 6913024071)) (node (lf 141304358969585) (lf 8781713118765142343716) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 548899) (lf 9482770504547611443392) (lf 9445732861622180626480) (lf 548899)) (node (lf 1384489) (lf 1080971125435793466) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 7822284277342989189172) (lf 13490512069) (lf 13490512069)) (node (lf 8121098341) (lf 1153057308252569680) (lf 8121098341) (lf 8121098341))) (node (node (lf 10134659219) (lf 3309885) (lf 10134659219) (lf 10134659219)) (node (lf 7583703087) (lf 8264852997332330070040) (lf 7583703087) (lf 7583703087)) (node (lf 1008921229322191048) (lf 9150620994035402981440) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203907735727) (lf 8707754993589701623822) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 102815008792731) (lf 3309935) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639541) (lf 9150593953745941037086) (lf 8120639541) (lf 8120639541)) (node (lf 745499) (lf 792711603165724686) (lf 745499) (lf 745499)) (node (lf 2007157) (lf 9445795896623801139220) (lf 2007157) (lf 2007157))) (node (node (lf 53330676293657) (lf 1080971123556745246) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819226783) (lf 9150449846254446313516) (lf 12819226783) (lf 12819226783)) (node (lf 15101321377) (lf 1112518861070893088) (lf 15101321377) (lf 15101321377)) (node (lf 115457138711704186634747998) (lf 8191237162221244547104) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1237127) (lf 3440913) (lf 8781713136357328388164) (lf 1237127)) (node (lf 1342130966965370924) (lf 1008916280780783688) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1679555) (lf 9298122882434240004148) (lf 1679555) (lf 1679555)) (node (lf 876643) (lf 7305577264003856629774) (lf 876643) (lf 876643))) (node (node (lf 117108525670547) (lf 3293511) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607917) (lf 8412426952121298173980) (lf 132504104607917) (lf 132504104607917)) (node (lf 7852433477) (lf 9298185943824139583560) (lf 7852433477) (lf 7852433477)) (node (lf 7584210993) (lf 7231817312605183361044) (lf 7584210993) (lf 7584210993))) (node (node (lf 2214830101) (lf 3219847) (lf 2214830101) (lf 2214830101)) (node (lf 16711622809) (lf 9297942731852075089960) (lf 16711622809) (lf 16711622809)) (node (lf 8389304349) (lf 1071955127135223822) (lf 8389304349) (lf 8389304349)) (node (lf 16980549813) (lf 8707601877799440515098) (lf 16980549813) (lf 16980549813))) (node (node (lf 1008911880453079196) (lf 1116999921246863400) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 869299194036617376) (lf 8264952088618760306734) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772442787) (lf 1062947929356861476) (lf 15772442787) (lf 15772442787)) (node (lf 9408965512754617893054) (lf 8781713116566119088160) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13758734493) (lf 3195163) (lf 9445804936808404729936) (lf 13758734493)) (node (lf 15906250925) (lf 1026938375871692886) (lf 15906250925) (lf 15906250925)) (node (lf 1695823) (lf 9298059835337991585850) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144620) (lf 6051252710184853962766) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14429659287) (lf 3490133) (lf 14429659287) (lf 14429659287)) (node (lf 3825639445) (lf 8855464061865049227292) (lf 3825639445) (lf 3825639445)) (node (lf 14430036119) (lf 9150593984532266614870) (lf 14430036119) (lf 14430036119)) (node (lf 132507192107185) (lf 7305649324896429572116) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88521357615255) (lf 900827138058944536) (lf 88521357615255) (lf 88521357615255)) (node (lf 8389091381) (lf 8265096200508301541416) (lf 8389091381) (lf 8389091381)) (node (lf 105785658228184424664121374) (lf 1112518860265586708) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17249018041) (lf 7674737332057157451802) (lf 17249018041) (lf 17249018041))) (node (node (lf 88255274414894044227608610) (lf 878307492130979886) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11953940565910847266882) (lf 9298023799943902789678) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 134706081079493) (lf 1071955129416925232) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926889525313) (lf 7674737337554715590692) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 113261375774854) (lf 3260715) (lf 113261375774854) (lf 113261375774854)) (node (lf 131403519221903) (lf 1117018065000661092) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714439) (lf 8855337980866691924032) (lf 16040714439) (lf 16040714439)) (node (lf 9298240007367613317292) (lf 9445471634152094990350) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1253527) (lf 3490145) (lf 1253527) (lf 1253527)) (node (lf 1515687) (lf 7084360459103108497438) (lf 1515687) (lf 1515687)) (node (lf 14295834777) (lf 9150666049822886068324) (lf 14295834777) (lf 14295834777)) (node (lf 2023669) (lf 8707745989688981749780) (lf 2023669) (lf 2023669))) (node (node (lf 7010483411371519295630) (lf 1008892084880957468) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592315) (lf 8264925065921484406828) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918370892693662) (lf 1071941381091909658) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1024123) (lf 7231862355198526914592) (lf 1024123) (lf 1024123))) (node (node (lf 1026919682362613922) (lf 963877534721294388) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 98531217821732469624815622) (lf 9150620984139798331438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 1153057307447263300) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304358904001) (lf 7674728336952530599984) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1597575) (lf 3260675) (lf 7674737355146901635140) (lf 1597575)) (node (lf 11342766245) (lf 900827140743299136) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 8855301945472603127860) (lf 14027399365) (lf 14027399365)) (node (lf 8120999977) (lf 1153057309192093790) (lf 8120999977) (lf 8120999977))) (node (node (lf 7748434236364146507923) (lf 3440961) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477609) (lf 9150395792063801491480) (lf 4362477609) (lf 4362477609)) (node (lf 1080987069898653896) (lf 9372026958916594040896) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9372026984762366017710) (lf 8707800029585975410702) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 981871590655615122) (lf 3473779) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825541145) (lf 9298185920734395400222) (lf 3825541145) (lf 3825541145)) (node (lf 14967070875) (lf 882803942785318926) (lf 14967070875) (lf 14967070875)) (node (lf 8121131061) (lf 7231844337501482516506) (lf 8121131061) (lf 8121131061))) (node (node (lf 106113677910173) (lf 878296496611885096) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362477601) (lf 9371846803936382615596) (lf 4362477601) (lf 4362477601)) (node (lf 17248821457) (lf 1153019921635999776) (lf 17248821457) (lf 17248821457)) (node (lf 141304358985967) (lf 7674737335355692335136) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11208351879) (lf 3195157) (lf 8781587036667273412678) (lf 11208351879)) (node (lf 3288703013) (lf 1117002671837872200) (lf 3288703013) (lf 3288703013)) (node (lf 1794255) (lf 9298167918430513791028) (lf 1794255) (lf 1794255)) (node (lf 16846266603) (lf 8781316789903305113614) (lf 16846266603) (lf 16846266603))) (node (node (lf 117110136348821) (lf 3244363) (lf 117110136348821) (lf 117110136348821)) (node (lf 1080969475564880044) (lf 9297915703657241051164) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295916741) (lf 9298194951023394340936) (lf 14295916741) (lf 14295916741)) (node (lf 8657969261) (lf 8781343814799604269076) (lf 8657969261) (lf 8657969261))) (node (node (lf 10805813403) (lf 3408255) (lf 10805813403) (lf 10805813403)) (node (lf 483355) (lf 9297996775047603634216) (lf 483355) (lf 483355)) (node (lf 1567320846489042972) (lf 806234503185203220) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 991351) (lf 7305703371390492999706) (lf 991351) (lf 991351))) (node (node (lf 303139) (lf 878300894926897196) (lf 303139) (lf 303139)) (node (lf 9445602264933327044768) (lf 9150395804158429397038) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6778806309) (lf 1112519960850972708) (lf 6778806309) (lf 6778806309)) (node (lf 70927023841377) (lf 7305703376888051138596) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13691617436) (lf 3326235) (lf 9445804952201567518828) (lf 13691617436)) (node (lf 3288719375) (lf 1135024766928781398) (lf 3288719375) (lf 3288719375)) (node (lf 5436465167) (lf 8855446063959214129210) (lf 5436465167) (lf 5436465167)) (node (lf 132507057873069) (lf 7674566188674247294990) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14429708439) (lf 3490135) (lf 14429708439) (lf 14429708439)) (node (lf 93091568007182266614972436) (lf 9298239962830412316700) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711868629) (lf 8855464099248444571744) (lf 16711868629) (lf 16711868629)) (node (lf 141303419347153) (lf 8781388850795878055956) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 88521357582479) (lf 1026927927625547800) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362510365) (lf 8855446054063609479208) (lf 4362510365) (lf 4362510365)) (node (lf 140202833862871) (lf 1112477079225761818) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523833403) (lf 9445624763136495632410) (lf 8523833403) (lf 8523833403))) (node (node (lf 88255274414894044227608580) (lf 1008913530592428078) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11953940565910645915652) (lf 9150485876150976970798) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1099008066820260036) (lf 891820490371940420) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 70926620958785) (lf 9445624768634053771300) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 5436088335) (lf 3211569) (lf 5436088335) (lf 5436088335)) (node (lf 1071961176731410598) (lf 1080990367493259366) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040714383) (lf 9298122889031309770816) (lf 16040714383) (lf 16040714383)) (node (lf 62129856929839) (lf 8191147080333092323342) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12416393365) (lf 3178857) (lf 12416393365) (lf 12416393365)) (node (lf 1466535) (lf 9150422816960100646942) (lf 1466535) (lf 1466535)) (node (lf 16711950489) (lf 9298276037806919712880) (lf 16711950489) (lf 16711950489)) (node (lf 2007219) (lf 8191246162823429537812) (lf 2007219) (lf 2007219))) (node (node (lf 8191210140627843072142) (lf 1134992876326379548) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341807) (lf 9371729710346070769708) (lf 4228341807) (lf 4228341807)) (node (lf 8657838175) (lf 1112485875721568288) (lf 8657838175) (lf 8657838175)) (node (lf 1024117) (lf 8707601881097975398432) (lf 1024117) (lf 1024117))) (node (node (lf 6912548903) (lf 1080971125033140276) (lf 6912548903) (lf 6912548903)) (node (lf 7896134315035445444742) (lf 9372026949020989390894) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108016365720617126) (lf 1062958375723958342) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 141304224751809) (lf 9445615768031868780592) (lf 141304224751809) (lf 141304224751809)))))) (node (node (node (node (node (lf 286725) (lf 141303956250817) (lf 9445624775231123537968) (lf 286725)) (node (lf 15503532199) (lf 878307492936286266) (lf 15503532199) (lf 15503532199)) (node (lf 44535120453701) (lf 8264979113515059462196) (lf 44535120453701) (lf 44535120453701)) (node (lf 6913040425) (lf 1112511167710609488) (lf 6913040425) (lf 6913040425))) (node (node (lf 1225023082331373582) (lf 3359031) (lf 1225023082331373582) (lf 1225023082331373582)) (node (lf 1450033) (lf 1135039055815114819) (lf 1450033) (lf 1450033)) (node (lf 6510223433) (lf 9371954901322555981888) (lf 6510223433) (lf 6510223433)) (node (lf 110621361578709332567834702) (lf 7674728318260832927758) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1515673) (lf 3260781) (lf 1515673) (lf 1515673)) (node (lf 1368215) (lf 9150449838557864919070) (lf 1368215) (lf 1368215)) (node (lf 1117010369560772760) (lf 1112470481350590478) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2056419) (lf 8707800032884510294036) (lf 2056419) (lf 2056419))) (node (node (lf 4362346527) (lf 878304192522305566) (lf 4362346527) (lf 4362346527)) (node (lf 12953575611) (lf 9297969755648862617644) (lf 12953575611) (lf 12953575611)) (node (lf 8657838161) (lf 936836688792412192) (lf 8657838161) (lf 8657838161)) (node (lf 1153060609606975724) (lf 7674638256163890004000) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 8191291225207982391364) (lf 2483200005)) (node (lf 12416589993) (lf 1035935129564659776) (lf 12416589993) (lf 12416589993)) (node (lf 745551) (lf 8855337974269622157364) (lf 745551) (lf 745551)) (node (lf 8120770601) (lf 1153051258992459884) (lf 8120770601) (lf 8120770601))) (node (node (lf 83418980732527781374738436) (lf 3195205) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783085) (lf 9298059816646293913624) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150867) (lf 9371900862525073948744) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 9445732842930482954254) (lf 1974385) (lf 1974385))) (node (node (lf 18143888236565) (lf 3408249) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622745) (lf 9298239963929923944478) (lf 12416622745) (lf 12416622745)) (node (lf 8389402715) (lf 1112503466699915278) (lf 8389402715) (lf 8389402715)) (node (lf 7852433461) (lf 8781370839695903424538) (lf 7852433461) (lf 7852433461))) (node (node (lf 106113677893785) (lf 900827139132686376) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691323553) (lf 8855464070661142249516) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 1112496871106445348) (lf 6913040483) (lf 6913040483)) (node (lf 141304358756543) (lf 8191291205416773091360) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 13490266247) (lf 3375385) (lf 9445795924111591833670) (lf 13490266247)) (node (lf 892973) (lf 1026937276360065108) (lf 892973) (lf 892973)) (node (lf 1053962173398220994) (lf 9150666023434607001652) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 59930565189677) (lf 7231817309306648477710) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 954862087519273109) (lf 3211601) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 417827) (lf 9297942725255005323292) (lf 417827) (lf 417827)) (node (lf 1761367) (lf 9372081006510169096264) (lf 1761367) (lf 1761367)) (node (lf 62129722499121) (lf 7674566191972782178324) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 18144022454287) (lf 3277185) (lf 18144022454287) (lf 18144022454287)) (node (lf 137451504287898) (lf 9298023796645367906344) (lf 137451504287898) (lf 137451504287898)) (node (lf 69825498701911) (lf 1112496870032703508) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089207) (lf 9445525683944693301274) (lf 2089207) (lf 2089207))) (node (node (lf 1017911383462019235) (lf 1026927928967725100) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 811075) (lf 8486340039101441851438) (lf 811075) (lf 811075)) (node (lf 7852564517) (lf 936847140595564592) (lf 7852564517) (lf 7852564517)) (node (lf 70927023743073) (lf 9445525689442251440164) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 5301854223) (lf 3227941) (lf 5301854223) (lf 5301854223)) (node (lf 4228243471) (lf 1080987068958376032) (lf 4228243471) (lf 4228243471)) (node (lf 6375989263) (lf 9298185936127558189114) (lf 6375989263) (lf 6375989263)) (node (lf 139104396091565) (lf 6493992582353198022670) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10330428900450345598996) (lf 3277149) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9002839869819446395028) (lf 9371702681051725103134) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711868617) (lf 9298240000213807661152) (lf 16711868617) (lf 16711868617)) (node (lf 1153054011731837104) (lf 8191147083631627206676) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 87421577519247) (lf 1144021517937393688) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389042221) (lf 8855473075661373751336) (lf 8389042221) (lf 8389042221)) (node (lf 140202699579599) (lf 882803943590625306) (lf 140202699579599) (lf 140202699579599)) (node (lf 17114816747) (lf 8707863086577828479002) (lf 17114816747) (lf 17114816747))) (node (node (lf 125905692565667) (lf 1135002771931029550) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839618) (lf 8855446057362144362542) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1099008066820014244) (lf 1112511166905303108) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 141304359002353) (lf 8707863092075386617892) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 548871) (lf 9482770506747171700928) (lf 9445669811227397324848) (lf 548871)) (node (lf 15503581351) (lf 1008913531397734458) (lf 15503581351) (lf 15503581351)) (node (lf 1477224663142154308) (lf 9297996781644673400884) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 8121016393) (lf 1071971072536854608) (lf 8121016393) (lf 8121016393))) (node (node (lf 1812111379) (lf 3178813) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688745) (lf 1144050657881211000) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353743) (lf 9298185939426093072448) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192090799) (lf 9445615749340171108366) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10404369013426501156891) (lf 3211631) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4362543157) (lf 8412724190796216795166) (lf 4362543157) (lf 4362543157)) (node (lf 778331) (lf 1112477078420455438) (lf 778331) (lf 778331)) (node (lf 1859763) (lf 8781650059574266019860) (lf 1859763) (lf 1859763))) (node (node (lf 4362346525) (lf 1008913529518686238) (lf 4362346525) (lf 4362346525)) (node (lf 12819325103) (lf 9297996777246626889772) (lf 12819325103) (lf 12819325103)) (node (lf 12987084341976450596896) (lf 1062937480237834272) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 140754468897004) (lf 9445525687243228184608) (lf 140754468897004) (lf 140754468897004)))) (node (node (node (lf 4764852231) (lf 3260687) (lf 8707863109667572662340) (lf 4764852231)) (node (lf 7181131823) (lf 1144021520621748288) (lf 7181131823) (lf 7181131823)) (node (lf 876635) (lf 9298113875234985246772) (lf 876635) (lf 876635)) (node (lf 7449976939) (lf 6051198666989325418510) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321931657363) (lf 3162439) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607919) (lf 8855464059666025971736) (lf 132504104607919) (lf 132504104607919)) (node (lf 1744981) (lf 8486529204579442917448) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 5903651739295679725588) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1946378261) (lf 3506553) (lf 1946378261) (lf 1946378261)) (node (lf 16711688377) (lf 6862972514117985091624) (lf 16711688377) (lf 16711688377)) (node (lf 8389402709) (lf 1062927585371848718) (lf 8389402709) (lf 8389402709)) (node (lf 16712114357) (lf 7305649328194964455450) (lf 16712114357) (lf 16712114357))) (node (node (lf 864779649745649816) (lf 1026927928699289640) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197695665) (lf 9372062976718496792620) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789603) (lf 1112503468176310308) (lf 15369789603) (lf 15369789603)) (node (lf 9445881521099734106302) (lf 8707863089876363362336) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13423149190) (lf 3490073) (lf 9445732879214366670928) (lf 13423149190)) (node (lf 7315234853) (lf 1135023667417153620) (lf 7315234853) (lf 7315234853)) (node (lf 15906480325) (lf 8486367067296275890234) (lf 15906480325) (lf 15906480325)) (node (lf 68727060930605) (lf 8707556835206096961550) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5838659603) (lf 3342673) (lf 5838659603) (lf 5838659603)) (node (lf 1466531) (lf 8412670146501176623132) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248573974) (lf 9298185950421209350228) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926083956785) (lf 9445453623052120358932) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 52229017165839) (lf 878300893584719896) (lf 52229017165839) (lf 52229017165839)) (node (lf 8389140539) (lf 9150485872852442087464) (lf 8389140539) (lf 8389140539)) (node (lf 69825364418591) (lf 1112503467102568468) (lf 69825364418591) (lf 69825364418591)) (node (lf 13872528070710259515448) (lf 8707745992987516633114) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 55528894308389) (lf 1135014320024813612) (lf 55528894308389) (lf 55528894308389)) (node (lf 1859779) (lf 8486367060699206123566) (lf 1859779) (lf 1859779)) (node (lf 130307497681093) (lf 1062947930162167856) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926889590881) (lf 8707745998485074772004) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 113811198828687) (lf 3162411) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403519221927) (lf 1035953271707844708) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040730831) (lf 9372062984415078187066) (lf 16040730831) (lf 16040730831)) (node (lf 8855504637150434525356) (lf 8191093037137563779086) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268893333) (lf 3211615) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123072213014) (lf 8486285987109820284958) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950549) (lf 9372081019704308629600) (lf 16711950549) (lf 16711950549)) (node (lf 958547) (lf 7305793440084505690132) (lf 958547) (lf 958547))) (node (node (lf 122608365592731) (lf 900827138327379996) (lf 122608365592731) (lf 122608365592731)) (node (lf 11658900732827557789724) (lf 9298239969427482083368) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 8265145767599913156766) (lf 1112503467505221658) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16846119099) (lf 9445795899922336022554) (lf 16846119099) (lf 16846119099))) (node (node (lf 125906229502117) (lf 878307492533633076) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848834) (lf 9150611976940543574062) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449927751) (lf 1071964475467087940) (lf 7449927751) (lf 7449927751)) (node (lf 141304358969569) (lf 9445795905419894161444) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 9518817198302440767492) (lf 9482761497348356702400) (lf 8781713125362212110384) (lf 9518817198302440767492)) (node (lf 3288670245) (lf 1116999922454822970) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 8265006135112823734324) (lf 14027399367) (lf 14027399367)) (node (lf 7584129097) (lf 1062971569863491678) (lf 7584129097) (lf 7584129097))) (node (node (lf 10403094675) (lf 3326269) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605737) (lf 9297870665461944008728) (lf 35737416605737) (lf 35737416605737)) (node (lf 1080978823360118984) (lf 9298194946625347829824) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 131407411994799) (lf 8781541969884674048014) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120407194837147) (lf 3342703) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362543145) (lf 9298167906335885885470) (lf 4362543145) (lf 4362543145)) (node (lf 6376087579) (lf 806241099852414990) (lf 6376087579) (lf 6376087579)) (node (lf 8389599349) (lf 9445804903823055896596) (lf 8389599349) (lf 8389599349))) (node (node (lf 6510092321) (lf 1116999920575774750) (lf 6510092321) (lf 6510092321)) (node (lf 17114325167) (lf 9298023798844391161900) (lf 17114325167) (lf 17114325167)) (node (lf 141302345490641) (lf 1071944679626792992) (lf 141302345490641) (lf 141302345490641)) (node (lf 115457138711704186634747966) (lf 8707745996286051516448) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1368199) (lf 3457297) (lf 9445795923012080205892) (lf 1368199)) (node (lf 1342130966965354530) (lf 1026930679290298440) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1794253) (lf 8412724202890844700724) (lf 1794253) (lf 1794253)) (node (lf 1007723) (lf 7674512145478718750734) (lf 1007723) (lf 1007723))) (node (node (lf 99516339658901) (lf 3457353) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607913) (lf 8412471988117571960860) (lf 132504104607913) (lf 132504104607913)) (node (lf 5704818709) (lf 9371972920119112007752) (lf 5704818709) (lf 5704818709)) (node (lf 70926084202577) (lf 7305604288900155785236) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 270365) (lf 3416479) (lf 270365) (lf 270365)) (node (lf 9150449853405299277976) (lf 9371729708147047514152) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1567320846489043028) (lf 1153019920428040206) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 16443547861) (lf 8781388854094412939290) (lf 16443547861) (lf 16443547861))) (node (node (lf 1008911880453079192) (lf 1135014319756378152) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1153027620231119024) (lf 8412526041208705155118) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8634112179769926238370) (lf 1112518861339328548) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 2105473) (lf 9445795903220870905888) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409180) (lf 3244315) (lf 8781713150650979549278) (lf 1409180)) (node (lf 15906218149) (lf 1035945575126450262) (lf 15906218149) (lf 15906218149)) (node (lf 5436465223) (lf 9371846811632964010042) (lf 5436465223) (lf 5436465223)) (node (lf 13429788193594314407980) (lf 6493974567954688507918) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10671546515) (lf 3359063) (lf 10671546515) (lf 10671546515)) (node (lf 3557072917) (lf 9150611967044938924060) (lf 3557072917) (lf 3557072917)) (node (lf 9076798001593970114710) (lf 9298239994716249522262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419363537) (lf 7674584206371291693076) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 88521357615247) (lf 954870333587488792) (lf 88521357615247) (lf 88521357615247)) (node (lf 8389091373) (lf 8412670153098246389800) (lf 8389091373) (lf 8389091373)) (node (lf 105785658228184424395685918) (lf 1071938082557026324) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1153058410315284664) (lf 8191246166121964421146) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88255274378863047984037892) (lf 900827139535339566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953868501719538221060) (lf 8412616113201252728878) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 134706081079461) (lf 1112519961656279088) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889394241) (lf 8191246171619522560036) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 113261375897743) (lf 3309867) (lf 113261375897743) (lf 113261375897743)) (node (lf 131403384938639) (lf 1135032458745249859) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893165199) (lf 9298059838636526469184) (lf 13893165199) (lf 13893165199)) (node (lf 1957999) (lf 7231916388498450808846) (lf 1957999) (lf 1957999))) (node (node (lf 10805780629) (lf 3514795) (lf 10805780629) (lf 10805780629)) (node (lf 1515671) (lf 8412526032412612132894) (lf 1515671) (lf 1515671)) (node (lf 16711852185) (lf 9298240002412830916708) (lf 16711852185) (lf 16711852185)) (node (lf 2056437) (lf 8781532965983954173972) (lf 2056437) (lf 2056437))) (node (node (lf 8191075032088930599054) (lf 1026927927893983260) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592303) (lf 8486285994806401679404) (lf 4362592303) (lf 4362592303)) (node (lf 9371950412022486253726) (lf 806234503990509600) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 8658067565) (lf 7305649331493499338784) (lf 8658067565) (lf 8658067565))) (node (node (lf 1026919682631049378) (lf 1008913530995081268) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217821735768159698950) (lf 9298194936729743179822) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846534) (lf 936857586157355078) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 141304358772929) (lf 8191237171017337569328) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 8191246189211708604484) (lf 1335443)) (node (lf 11879653543) (lf 954870336271843392) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 9298023803242437673012) (lf 14027399365) (lf 14027399365)) (node (lf 6778593321) (lf 1071986461069115443) (lf 6778593321) (lf 6778593321))) (node (node (lf 1220629) (lf 3473729) (lf 1220629) (lf 1220629)) (node (lf 7583703081) (lf 9297969744653746339864) (lf 7583703081) (lf 7583703081)) (node (lf 1728595) (lf 9298276011418640646208) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 8781587005880947834894) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 981886983952629915) (lf 3506547) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639529) (lf 9371972897029367824414) (lf 8120639529) (lf 8120639529)) (node (lf 14698569883) (lf 1112496869630050318) (lf 14698569883) (lf 14698569883)) (node (lf 8389566565) (lf 7305631313796454940698) (lf 8389566565) (lf 8389566565))) (node (node (lf 123705863954589) (lf 878297596123529256) (lf 123705863954589) (lf 123705863954589)) (node (lf 8657575985) (lf 8855446056262632734764) (lf 8657575985) (lf 8657575985)) (node (lf 15101206689) (lf 1153057305031344160) (lf 15101206689) (lf 15101206689)) (node (lf 141304358985951) (lf 8191246169420499304480) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 13355835527) (lf 3227925) (lf 9445669823322025230406) (lf 13355835527)) (node (lf 401453) (lf 1135017070347386952) (lf 401453) (lf 401453)) (node (lf 1925327) (lf 8855464075059188760628) (lf 1925327) (lf 1925327)) (node (lf 16040943843) (lf 9445399576558056931342) (lf 16040943843) (lf 16040943843))) (node (node (lf 810733705035423890) (lf 3260747) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1080969475564880040) (lf 9297933718055750565916) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14295916693) (lf 9150666034429723279432) (lf 14295916693) (lf 14295916693)) (node (lf 7584194641) (lf 6051252713483388846100) (lf 7584194641) (lf 7584194641))) (node (node (lf 10537361557) (lf 3441023) (lf 10537361557) (lf 10537361557)) (node (lf 1007675) (lf 8412580081105698816040) (lf 1007675) (lf 1007675)) (node (lf 1567320846086340636) (lf 1112479277846396948) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 1040503) (lf 7674638252865355120666) (lf 1040503) (lf 1040503))) (node (node (lf 319523) (lf 878307491996762156) (lf 319523) (lf 319523)) (node (lf 1153027619828400288) (lf 9297969756748374245422) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 59930162520133) (lf 882803945067020336) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023841345) (lf 7674638258362913259556) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13691617436) (lf 3211553) (lf 13691617436) (lf 13691617436)) (node (lf 7449485359) (lf 1144031966183538774) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 9150593969139103825978) (lf 6375989319) (lf 6375989319)) (node (lf 130307900350637) (lf 8191075022739054264334) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 14429642887) (lf 3539287) (lf 14429642887) (lf 14429642887)) (node (lf 101716973625493) (lf 8264898036627138740254) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150809) (lf 9298185957018279116896) (lf 14430150809) (lf 14430150809)) (node (lf 141303419347121) (lf 9445471637450629873684) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 122606352326807) (lf 1035935126880305176) (lf 122606352326807) (lf 122606352326807)) (node (lf 8389140533) (lf 9371954888128416448552) (lf 8389140533) (lf 8389140533)) (node (lf 140202833862863) (lf 806234503587856410) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114833147) (lf 8191291202118238208026) (lf 17114833147) (lf 17114833147))) (node (node (lf 95119098552483) (lf 1026927929101942830) (lf 95119098552483) (lf 95119098552483)) (node (lf 8412670172896167502018) (lf 9298059828740921819182) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099008066820260004) (lf 1112497972765573188) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926084087873) (lf 8191291207615796346916) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 5436219407) (lf 3391797) (lf 5436219407) (lf 5436219407)) (node (lf 1071953480082833550) (lf 1117019164512288870) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781650092566125265038) (lf 8412724209487914467392) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574823) (lf 8707655914397899292686) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1253525) (lf 3309929) (lf 1253525) (lf 1253525)) (node (lf 1466519) (lf 9297996769550045495326) (lf 1466519) (lf 1466519)) (node (lf 16711753881) (lf 9372063014101892137072) (lf 16711753881) (lf 16711753881)) (node (lf 2056439) (lf 8707754996888236507156) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140077751713934) (lf 1135014318951071772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341883) (lf 6862999537914772619308) (lf 8523341883) (lf 8523341883)) (node (lf 6510338081) (lf 882803943993278496) (lf 6510338081) (lf 6510338081)) (node (lf 1024109) (lf 8781388857392947822624) (lf 1024109) (lf 1024109))) (node (node (lf 6912598055) (lf 1116999922052169780) (lf 6912598055) (lf 6912598055)) (node (lf 8486430125394151096454) (lf 7084387492795500675124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 1112518863621029958) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304224686305) (lf 7674737344151785357360) (lf 141304224686305) (lf 141304224686305)))))) (node (node (node (node (node (lf 548869) (lf 141303956119745) (lf 8191291214212866113584) (lf 548869)) (node (lf 11745419427) (lf 900827140340645946) (lf 11745419427) (lf 11745419427)) (node (lf 4899528773) (lf 8486340042399976734772) (lf 4899528773) (lf 4899528773)) (node (lf 8121098343) (lf 1062963873282097232) (lf 8121098343) (lf 8121098343))) (node (node (lf 149538950479904) (lf 3408183) (lf 149538950479904) (lf 149538950479904)) (node (lf 3288719405) (lf 1135039060579942512) (lf 3288719405) (lf 3288719405)) (node (lf 7583965257) (lf 8486529200181396406336) (lf 7583965257) (lf 7583965257)) (node (lf 110620845065368920025317422) (lf 8191237152325639897102) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269787) (lf 3309933) (lf 1269787) (lf 1269787)) (node (lf 2023591) (lf 9298023791147809767454) (lf 2023591) (lf 2023591)) (node (lf 1117015867253129368) (lf 806229005224329230) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2056403) (lf 8781587009179482718228) (lf 2056403) (lf 2056403))) (node (node (lf 6509830175) (lf 878307491057238046) (lf 6509830175) (lf 6509830175)) (node (lf 12953575599) (lf 7084387488397454164012) (lf 12953575599) (lf 12953575599)) (node (lf 6510223393) (lf 936847139521822752) (lf 6510223393) (lf 6510223393)) (node (lf 140754468946164) (lf 8191147090228696973344) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 8707800059272789360708) (lf 4630683653)) (node (lf 828759099802173604) (lf 1080971125838446656) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 876623) (lf 9150485879449511854132) (lf 876623) (lf 876623)) (node (lf 13282160192310947151912) (lf 1153057310131617900) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 83418980840616371656237074) (lf 3227973) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 132503030849709) (lf 9371846792941266337816) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 9371909869724328706120) (lf 14295916691) (lf 14295916691)) (node (lf 7584211053) (lf 8781713106670514438158) (lf 7584211053) (lf 7584211053))) (node (node (lf 2214830107) (lf 3424633) (lf 2214830107) (lf 2214830107)) (node (lf 16711622837) (lf 6420241649148895789096) (lf 16711622837) (lf 16711622837)) (node (lf 6510305309) (lf 999897533097164814) (lf 6510305309) (lf 6510305309)) (node (lf 16980582645) (lf 9445453626350655242266) (lf 16980582645) (lf 16980582645))) (node (node (lf 123705863938201) (lf 954870334661230632) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197744817) (lf 8855473077860397006892) (lf 141300197744817) (lf 141300197744817)) (node (lf 106993846205060452603936802) (lf 891811143516471332) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 140204578824415) (lf 8707800039481580060704) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13490266265) (lf 3408153) (lf 9445804931310846591046) (lf 13490266265)) (node (lf 3288703013) (lf 1035944475614822484) (lf 3288703013) (lf 3288703013)) (node (lf 14027432133) (lf 9298239976024551850036) (lf 14027432133) (lf 14027432133)) (node (lf 68726792478765) (lf 7305604285601620901902) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1237015) (lf 3244369) (lf 1237015) (lf 1237015)) (node (lf 417811) (lf 8412580074508629049372) (lf 417811) (lf 417811)) (node (lf 52232641470535) (lf 8412724220483030745172) (lf 52232641470535) (lf 52232641470535)) (node (lf 8657969233) (lf 8191075026037589147668) (lf 8657969233) (lf 8657969233))) (node (node (lf 52229017165851) (lf 878287699444989976) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362559541) (lf 8412616109902717845544) (lf 4362559541) (lf 4362559541)) (node (lf 53332690001951) (lf 891811142442729492) (lf 53332690001951) (lf 53332690001951)) (node (lf 2023655) (lf 7305793443383040573466) (lf 2023655) (lf 2023655))) (node (node (lf 1351717) (lf 1035935128222482476) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 9150422825756193669166) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1112503468981616688) (lf 6778560549) (lf 6778560549)) (node (lf 70927023743041) (lf 7305793448880598712356) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 5301985295) (lf 3260709) (lf 5301985295) (lf 5301985295)) (node (lf 7449600047) (lf 1117015865977405536) (lf 7449600047) (lf 7449600047)) (node (lf 7449731087) (lf 9298194943326812946490) (lf 7449731087) (lf 7449731087)) (node (lf 139104127590573) (lf 7231862345302922264590) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1261038683667218452) (lf 3293533) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1098977826827436180) (lf 6420241643651337650206) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14430052505) (lf 9372026976508780085344) (lf 14430052505) (lf 14430052505)) (node (lf 1085498367919390896) (lf 8707655917696434176020) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 122606218076311) (lf 878296495806578716) (lf 122606218076311) (lf 122606218076311)) (node (lf 8389042205) (lf 9150620980841263448104) (lf 8389042205) (lf 8389042205)) (node (lf 122609976598687) (lf 1112496870435356698) (lf 122609976598687) (lf 122609976598687)) (node (lf 17114816731) (lf 8781650062872800903194) (lf 17114816731) (lf 17114816731))) (node (node (lf 99517413531813) (lf 1135014320159031342) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 9298167915131978907694) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1062957276212330564) (lf 1892455) (lf 1892455)) (node (lf 141304359002337) (lf 8781650068370359042084) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 286739) (lf 9482770506747171569856) (lf 8707863098672456384560) (lf 286739)) (node (lf 15503515783) (lf 1026927929907249210) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614661) (lf 9371783757939645825076) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121016361) (lf 1112519963803762768) (lf 8121016361) (lf 8121016361))) (node (node (lf 5570207763) (lf 3244349) (lf 5570207763) (lf 5570207763)) (node (lf 4362477615) (lf 1144052856904466556) (lf 4362477615) (lf 4362477615)) (node (lf 132506252353737) (lf 9371972915721065496640) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735783) (lf 7674737325460087685134) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10404369013426366930962) (lf 3244399) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 3825639465) (lf 8486511167091189219358) (lf 3825639465) (lf 3825639465)) (node (lf 745555) (lf 806234502782550030) (lf 745555) (lf 745555)) (node (lf 1728691) (lf 9445732846229017837588) (lf 1728691) (lf 1728691))) (node (node (lf 4362346521) (lf 1026927928028200990) (lf 4362346521) (lf 4362346521)) (node (lf 12819325087) (lf 8412580083304722071596) (lf 12819325087) (lf 12819325087)) (node (lf 15101321425) (lf 1062947929088426016) (lf 15101321425) (lf 15101321425)) (node (lf 2089087) (lf 7305793446681575456800) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764917767) (lf 3293455) (lf 8781650085962545086532) (lf 4764917767)) (node (lf 1342104577880981538) (lf 954873085252239432) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1486246157188972610) (lf 8412679166894570913844) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 893035) (lf 6493920524759159963662) (lf 893035) (lf 893035))) (node (node (lf 99516071190675) (lf 3211591) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751766697) (lf 8855473066865280729112) (lf 106114751766697) (lf 106114751766697)) (node (lf 5704933445) (lf 8855464086054305038408) (lf 5704933445) (lf 5704933445)) (node (lf 8657969263) (lf 6051225691885624573972) (lf 8657969263) (lf 8657969263))) (node (node (lf 237595) (lf 3539321) (lf 237595) (lf 237595)) (node (lf 12416524441) (lf 8412499016312405999656) (lf 12416524441) (lf 12416524441)) (node (lf 6510256157) (lf 1112518859862933518) (lf 6510256157) (lf 6510256157)) (node (lf 16980549861) (lf 7674584209669826576410) (lf 16980549861) (lf 16980549861))) (node (node (lf 1008894837821505688) (lf 1035935127954047016) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197695649) (lf 9372080991117006307372) (lf 141300197695649) (lf 141300197695649)) (node (lf 15772475619) (lf 999897534573559844) (lf 15772475619) (lf 15772475619)) (node (lf 9445881521099733975230) (lf 8781650066171335786528) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 109962438312070) (lf 3522841) (lf 8781713142954398154832) (lf 109962438312070)) (node (lf 11879686309) (lf 1144030866671910996) (lf 11879686309) (lf 11879686309)) (node (lf 1679557) (lf 9298023806540972556346) (lf 1679557) (lf 1679557)) (node (lf 68726792429613) (lf 8781343811501069385742) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5838725143) (lf 3342675) (lf 5838725143) (lf 5838725143)) (node (lf 1466515) (lf 8412724189696705167388) (lf 1466515) (lf 1466515)) (node (lf 14967038151) (lf 9298239993616737894484) (lf 14967038151) (lf 14967038151)) (node (lf 141303419363565) (lf 6493992585651732906004) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 17044242358287) (lf 878304192119652376) (lf 17044242358287) (lf 17044242358287)) (node (lf 3959857197) (lf 9298059825442386935848) (lf 3959857197) (lf 3959857197)) (node (lf 105785658228184424664186958) (lf 999897533499818004) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17249018101) (lf 8781532969282489057306) (lf 17249018101) (lf 17249018101))) (node (node (lf 55528894341157) (lf 878300895061114926) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 8855301942174068244526) (lf 1613893) (lf 1613893)) (node (lf 130307497681061) (lf 1112518862144634928) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889590849) (lf 8781532974780047196196) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 95668115988614) (lf 3195179) (lf 95668115988614) (lf 95668115988614)) (node (lf 105015240155279) (lf 1080989262411497539) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448463) (lf 8412616123096857378880) (lf 14027448463) (lf 14027448463)) (node (lf 9298240007368015970476) (lf 8707601871202370748430) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10268893333) (lf 3318163) (lf 10268893333) (lf 10268893333)) (node (lf 1515699) (lf 8855220868584682405918) (lf 1515699) (lf 1515699)) (node (lf 15101239449) (lf 8855473108646722584676) (lf 15101239449) (lf 15101239449)) (node (lf 958515) (lf 7674728321559367811092) (lf 958515) (lf 958515))) (node (node (lf 122606218043535) (lf 954870333855924252) (lf 122606218043535) (lf 122606218043535)) (node (lf 11658900736126092673052) (lf 7084333445201925619756) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 9371954918371161194654) (lf 1062947928685772826) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9372081034554964132026) (lf 9445804907121590779930) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 810742502202319010) (lf 900827139937992756) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 98530627489893313900199942) (lf 9298185929530488422446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 1112519962998456388) (lf 6912794663) (lf 6912794663)) (node (lf 141304358969537) (lf 9445804912619148918820) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 9445795912016963928112) (lf 1204359)) (node (lf 3825541157) (lf 1135014320964337722) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 8412580087702768582708) (lf 14027399367) (lf 14027399367)) (node (lf 7584129065) (lf 1112518865231642718) (lf 7584129065) (lf 7584129065))) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 4362477613) (lf 8264925054926368129048) (lf 4362477613) (lf 4362477613)) (node (lf 1080987069898670284) (lf 9150666030031676768320) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 140203773452463) (lf 9445624756539425865742) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 102815008776339) (lf 3482023) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543129) (lf 9371954882630858309662) (lf 4362543129) (lf 4362543129)) (node (lf 14967070931) (lf 792711607729127438) (lf 14967070931) (lf 14967070931)) (node (lf 8121131109) (lf 6051252716781923729434) (lf 8121131109) (lf 8121131109))) (node (node (lf 87046201075363972919820312) (lf 1135014319085289502) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 17114325151) (lf 9371810775139363586092) (lf 17114325151) (lf 17114325151)) (node (lf 123710025113761) (lf 1071955128343183392) (lf 123710025113761) (lf 123710025113761)) (node (lf 115457138711704186634616894) (lf 8781532972581023940640) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1630343) (lf 3391763) (lf 8191291226307494019142) (lf 1630343)) (node (lf 1342130966965370914) (lf 1035937878545055816) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1925325) (lf 8855446060660679245876) (lf 1925325) (lf 1925325)) (node (lf 16040960235) (lf 8191020979543525720078) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525703317) (lf 3162443) (lf 117108525703317) (lf 117108525703317)) (node (lf 864788446912544936) (lf 8855193845887406506012) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 7852433429) (lf 8855473093253559795784) (lf 7852433429) (lf 7852433429)) (node (lf 70926084202545) (lf 7674539170375017906196) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 237589) (lf 3359103) (lf 237589) (lf 237589)) (node (lf 1531963) (lf 6862999535715749363752) (lf 1531963) (lf 1531963)) (node (lf 1567305452923551772) (lf 806229005626982420) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 16443547829) (lf 9445471640749164757018) (lf 16443547829) (lf 16443547829))) (node (node (lf 1008911880453062808) (lf 1144021519011135528) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1153027620231119008) (lf 8486313017503677579310) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876069) (lf 1071946878650048548) (lf 1876069) (lf 1876069)) (node (lf 70927023841401) (lf 9445804910420125663264) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1671324) (lf 3277083) (lf 9445795937305731367006) (lf 1671324)) (node (lf 129754184655012) (lf 1080981571400237142) (lf 129754184655012) (lf 129754184655012)) (node (lf 6376005711) (lf 9150548933142830039098) (lf 6376005711) (lf 6376005711)) (node (lf 13429788191944845590572) (lf 7231844330904412749838) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14429642899) (lf 3408215) (lf 14429642899) (lf 14429642899)) (node (lf 7852171301) (lf 9298185919634883772444) (lf 7852171301) (lf 7852171301)) (node (lf 15101255893) (lf 9372081014206750490710) (lf 15101255893) (lf 15101255893)) (node (lf 141303419363505) (lf 8191093040436098662420) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 105014166282395) (lf 963877532842246168) (lf 105014166282395) (lf 105014166282395)) (node (lf 8389091357) (lf 8265105207707556298792) (lf 8389091357) (lf 8389091357)) (node (lf 140202833862875) (lf 1071955127537877012) (lf 140202833862875) (lf 140202833862875)) (node (lf 2056315) (lf 8707755000186771390490) (lf 2056315) (lf 2056315))) (node (node (lf 88255274414891845003001860) (lf 954870335063883822) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940559313576148996) (lf 8486403089496225153070) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130307497435301) (lf 1153019922709741616) (lf 130307497435301) (lf 130307497435301)) (node (lf 70926621089889) (lf 8707755005684329529380) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 927837191354310790) (lf 3326251) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 131404458745999) (lf 1135032463510175844) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040845519) (lf 9371846814931498893376) (lf 16040845519) (lf 16040845519)) (node (lf 62129856929895) (lf 7305703364793423233038) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 101715631349909) (lf 3539297) (lf 101715631349909) (lf 101715631349909)) (node (lf 2023609) (lf 9150395795362336374814) (lf 2023609) (lf 2023609)) (node (lf 16711950537) (lf 9150666050922397696102) (lf 16711950537) (lf 16711950537)) (node (lf 2007267) (lf 9445615752638705991700) (lf 2007267) (lf 2007267))) (node (node (lf 8191210140627843104918) (lf 1080971123422527516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592287) (lf 8855220876281263800364) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 1112479278651703328) (lf 1843297) (lf 1843297)) (node (lf 8658067565) (lf 7674584212968361459744) (lf 8658067565) (lf 8658067565))) (node (node (lf 1026919682631073957) (lf 1026927929504596020) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 127007486189767) (lf 9371981913024715604014) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720846502) (lf 936857582130823238) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141304224751857) (lf 8707746005082144538672) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1597587) (lf 3326211) (lf 8707755023276515573828) (lf 1597587)) (node (lf 101716705222821) (lf 963877535526600768) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646789) (lf 8265042163909842763828) (lf 1646789) (lf 1646789)) (node (lf 8121098313) (lf 1071986465699643500) (lf 8121098313) (lf 8121098313))) (node (node (lf 46731190542357) (lf 3522881) (lf 46731190542357) (lf 46731190542357)) (node (lf 7583834161) (lf 9297996766251510611992) (lf 7583834161) (lf 7583834161)) (node (lf 5839167571) (lf 9372062987713613070400) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762365821102) (lf 9445669792535699652622) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 981886983818403986) (lf 3539315) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639513) (lf 8855473070163815612446) (lf 8120639513) (lf 8120639513)) (node (lf 16846119067) (lf 891811142040076302) (lf 16846119067) (lf 16846119067)) (node (lf 8389566549) (lf 7674566195271317061658) (lf 8389566549) (lf 8389566549))) (node (node (lf 106113677910169) (lf 878300894658461736) (lf 106113677910169) (lf 106113677910169)) (node (lf 8657575969) (lf 9298167914032467279916) (lf 8657575969) (lf 8657575969)) (node (lf 17248821409) (lf 806241101328810020) (lf 17248821409) (lf 17248821409)) (node (lf 141304358985919) (lf 8707755003485306273824) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13356032135) (lf 3277077) (lf 8707863110767084290118) (lf 13356032135)) (node (lf 7315267629) (lf 1144024269602144328) (lf 7315267629) (lf 7315267629)) (node (lf 1794243) (lf 9298185932829023305780) (lf 1794243) (lf 1794243)) (node (lf 16846282987) (lf 5903651735997144842254) (lf 16846282987) (lf 16846282987))) (node (node (lf 954848893111279762) (lf 3293515) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1080969475564863656) (lf 7084333436405832597532) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16443416773) (lf 9298239987019668127816) (lf 16443416773) (lf 16443416773)) (node (lf 7584194609) (lf 6493974571253223391252) (lf 7584194609) (lf 7584194609))) (node (node (lf 10805813397) (lf 3506559) (lf 10805813397) (lf 10805813397)) (node (lf 104466155454618) (lf 8486367057400671240232) (lf 104466155454618) (lf 104466155454618)) (node (lf 1567320846488993820) (lf 806241100255068180) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 974951) (lf 8191147086930162090010) (lf 974951) (lf 974951))) (node (node (lf 811043) (lf 900827139401121836) (lf 811043) (lf 811043)) (node (lf 1597507) (lf 7084387489496965791790) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 1112496871911751728) (lf 7315693637) (lf 7315693637)) (node (lf 70927023808625) (lf 8191147092427720228900) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1171471) (lf 3277089) (lf 1171471) (lf 1171471)) (node (lf 61026184060943) (lf 1026943873429831776) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731143) (lf 9298167921729048674362) (lf 7449731143) (lf 7449731143)) (node (lf 139104127639725) (lf 8707583856803861233678) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7895918115861830975622) (lf 3178845) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 828761849185206420) (lf 8412471989217083588638) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15101255881) (lf 9371972933313251541088) (lf 15101255881) (lf 15101255881)) (node (lf 132507057660081) (lf 7231916391796985692180) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 105014166282383) (lf 1080971123154092056) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362444829) (lf 8486529186987256873000) (lf 4362444829) (lf 4362444829)) (node (lf 140202833862815) (lf 1112479278249050138) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980599019) (lf 8707800036183045177370) (lf 16980599019) (lf 16980599019))) (node (node (lf 99517145063587) (lf 1035935128356700206) (lf 99517145063587) (lf 99517145063587)) (node (lf 954875284611965122) (lf 9371846805035894243374) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1062975421309026468) (lf 936856486645727300) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 116061638510497148122693696) (lf 8707800041680603316260) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 5436219425) (lf 3424565) (lf 5436219425) (lf 5436219425)) (node (lf 1071961176731410574) (lf 1135033563021803622) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1712209) (lf 8855446067257749012544) (lf 1712209) (lf 1712209)) (node (lf 62129856897071) (lf 8781442890692871716878) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12416393365) (lf 3178861) (lf 12416393365) (lf 12416393365)) (node (lf 1564839) (lf 8412580075608140677150) (lf 1564839) (lf 1564839)) (node (lf 1117015867253227720) (lf 9372081028500401651824) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2023651) (lf 8781541973183208931348) (lf 2023651) (lf 2023651))) (node (node (lf 1318945) (lf 878294296917508126) (lf 1318945) (lf 1318945)) (node (lf 4228243487) (lf 7084360466799689891884) (lf 4228243487) (lf 4228243487)) (node (lf 70925010329681) (lf 1112496870838009888) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224768237) (lf 9445471644047699640352) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11342766243) (lf 1135006070465912884) (lf 11342766243) (lf 11342766243)) (node (lf 8486466154191170060422) (lf 7379535397975390371892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584145509) (lf 1071965574978715718) (lf 7584145509) (lf 7584145509)) (node (lf 141304224686273) (lf 8191246178216592326704) (lf 141304224686273) (lf 141304224686273)))))))
set_option maxRecDepth 524288 in
private def p41359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x476e19d91a123b30dac43689311119475e229803100e6096424091ad232623fc498886d234147567ce8463089610947ce8fa123663e8c8e9c57b0a75468e21291a323a321d4477833b10b204328d0c4272341473e16e80c0a39b45dc0da51cba17623fa8e4ceff08c63bea8e3d1c702aa04bc7a951c7824601c400b812f00ae3d4c8e2c4350235470e2d0916aa38310948a651bf884e109481c8f53237b195447f893110a246ee19d810ca37303d402551b78896015a8dacf590daa3d6a8d9c453084a1b5424b85770a7546c611c907ca35b08e4125907d2071466e48888908903109c22d8457047a466c8d68e931d221954482891111ca120403f8e5902b2391c09784250a7546b68cd814308ae46b40b08155232a3d5447f893110a210948d7c33b025e04328d6d19b047a115c229807f23263e748c188ff006224c4039886d2345217e488885ea35724cc470519b847a466a8d4c2130091469e48291a5a16e14ea8d1c42704b2468619d8232a337116c213842523361954482891111ca12048cf853b026e048c0978e3300ae391c21a90daa33f114c8cc519d826a14ea8cdc45b08a63a4c8ccc03100e1465e04a851b023546562139191207d464e2138f9f2323092c32a518f8e921d142ba518d886a10c48c5c7490e8a15aa89ec433086244f28c4c5bf0b8e3faa8c3c2fb0e1a17da8c2c8fd07ad460e0b0816b1e39215e4888856a3031b5c34f517f8f4215c28bec03708260ff28bdc65522f315cc473517787520ebc1855175886645ce16782cd004545c640a8693101d241e1d78814910b056c0af830a8ae723bc483456f8ae610ec2b747af8e8a0e44442433f8e8a1eba170c2cb05c60b8419f81e3012a008a8b7c41f07c545b616480b5064a0b8a8b1c2cb22c545ae36a8496a2d3171c854516785ea0bc40be48c1918210ba8b2c8a51189458e1c7833ea2c30e2c1da515f89f6012a8aec9331201456e28385010fd645663958754a2af0e2c3f983baa2ab0ca4024515385ea0bc40b94939913224de49c8936a2a314540a8810aa29f06a41dc514d811a042a452c9331149452e06585e4a29303f4025487f925221fa130c261104d451e100827905e2089a8a2c39304f1450e0d3804aa28308142fc513f81f202fa89dc3872275156e3a2855b0f5e0c0426a513d8832434289dc201055209e289cc6cd0d861adc82750ff8e8643fa89bc421092544d6081804aa2670e543498201050544c63838786a25f1d0c19890fea25b0e5434e512b81fa0302894c32907160ad41da5127876a447e17f82268eab1d0c198875491ab1d0c3aa4883a23e2352412c825110544963a2875d0f55448e88a80e6a2430b24190873305c5440e3a39102a23f24e4491511d8cca1e2288dc89b124f24a449351198e5e1e1a88bc0e9222b208c49642e785920b9a888c2cb22212496164832105c521f633181f282f34404492417582ea0c040bc48479e36101c78e482190fa208442380e6913f209444f511382060122424c929109144461c2833ea21f0274072510d8e861ca488182f30ea9442e3a1872d064e1d52884c935108d441e8778844a20b440442351038b5217e2880c93510f922163b487ae904f209c44282eca11f0bb48478844a1ff1c9c3aa50fd89f2013287dc709061543e63ae8710909b1d743c348239046213287bc2cb0e8a1da438850f585920b82172c2c905c943ce3ba8ff6a1e303f402750ef9272235213fc75d0f5909f613e82ff04fd43b60e08210907f244441f50eb82ae054c08f878d85960d0437e830a85bf0b2416f47898f1a1bd43c450e985961d8c1a250e78e5e1e2c872c7050bb9438e165833ea1c31cc43c545e586ea0e8c176908f1131177e3a382090b6217da1dec5df0dee17921dcc3bd05e20ee286fcc8519ce1f6467550dd992e33ec3de8cfca1b7025408d50d98e6a176a86bc13f00ad435605b8056a1a70eb41d3830aa1a3133c1fd48fd9156189c40ec81d11f9433e12a90cd88a20162865c9032193248445350c785fe0ed2266c74109990ff61e483fca18b113c02c50c386520cbc0da50c1849e016285fc2050bf541c60388073009a012c06d8393065e41c285ec6bf217142ee498886ca17316fc32950b79222239285ac3c10b960f5a859c3c10b9600a41eb50b18412081c34e50af903a21d2856c637088942ae07a80bca15300a41e083d703b2429e455886991de21a2852c6d10c6e19b2437c93310dd41fe83f886ea147146c22250a18c620974118509f805208542e381d4a13b0134025909b865e089a46bc4c90de2235c84cc9351231425e2258494915b24c4456509580320132849c6ad0ca542463178652a11f24e4442508d84420132845c4490da242262368494a10f17b45cc5075872e1d7483a4829926220a2842c0f10615420e4988850a103214c83fc933105541f6225805890cb2484432507b88de01ca83cc5c10ca5126e21b843d0925126624c8431093523ce47a88f2a0ef127c26450758e8a157c3f387aea0e702b401150718e8e0814185506f87221da41a141e183c2008a836c44f07c106261bb818907451a5e3a2869720d708342fe5069a0ce33dc30b8b66a0cf17fc3028b6aa0cb17fc3018cbca0c708142fb506189aa034c284505fa0be33643038cdaa0bf184c3008ce0a0bb11040eec1dd00452a6e18683171535) (ReplayFast.packedGroup 6 0x474422e8e991122048c09781371c92465c71a489180ca118422a91d11d36092c22f8e9d08ba3a648958453084e10943be8655120a244444888e50a7615dc8eb8e4924320e648df5219820606d290ac13f01f206ba8ebc13b0a3604748bf83371d3e0e741b551d1a256019422e8455243247440b08155025e3d728e8c45300ca1154895845f243201c400b91c52436117403a82590246015411c91d700ae0a1413b843523a2164c90a521b825e3d8290cd12b00ca117422a8427084a467c0a1816102aa41247ae823d237b1df48de51d7884e41247ae877d23ad485e8ed8d6aa42b06cc0d7832b0769484e2528710a4230cac024520f832a14ea8fec22301f601228d3d1a70ca9246648c86f0a257019422e8455084e109489590491f4a1df409a824b073619544828911112223941b7853d05a212b48fe920b1e0612d49069024a3fb0e6c1b5845d08aa0cec7ae51df867646be21291fca257019422a912b08c23a6c8d7816b1ebe050c11e8fa7026a114c21384250676043442c88ef10ea460c12c8232a35f1154230919f1d3544ae032846108aa109c212824b235e0e6c895877d026a19544828911112223941b7836b0a7a0b4425691df241638d425a8e85241b0f1c227841f07bd482e09e80950185477e2308455241544ae09a920d02de05ac0b881430736092c22a8453084e44ac3be865512022414499891110f622448ef836aa3f3084c150512b8736092c22f8455084e10947b0877d0caa23fc48289311222214444888e523f2042c1b7853d01120b44256912aa41b0e6c125845f08c211542298427084a04d48cf8e9d0efa19544828911112223941b5853b0aee162474f87a10ae2146c905c33b1c91481619d8f62a40700640f851af849601942308455084e109472d877d0caa23fc482893112222144436889111ca480c0a1816b235e3c7a901c06508aa118472d8453240a480c1b5833706763c7c28d92098242481e00b8070a40b048c09781371e3e465c762520380ca115422f8fa9073a3eac3d08453084a14ec2bb85710a36115478f9201884e109419d91ff821e003c11a4aa3960e060455151fd86d604348fdd0831119477e19d8d6d23bd47e622f84551ec2470478351df9ad600c48c1825923bd0cce3d08332a3ef006c22251f58a6e47ce8d588c4a3e305ac8cb51ef920224cc46243339022202c19683b302e209dc2b884430d3d01960328779066647bc8f8859b208947c63be8064914f109c21190b90b7e23fc4818931124221b44538231000a0f5a8f7d1ed066520ee499883aa3db112c8f6483d924220f28f6c453226d46b642891959262228a46cc92911b10cce03291ad00ca114c22d845908ae46548f7833300fe47b2199c7790ee2058403a8071007600e43be8dfd1bf6410c822917704ee16643d0880f036a0ccc18551ef8efa40fa8f6c77d1f3d47ae018804ca3d3136c40751e7888a478631f863d0e2147460b0917ea35b1df481c51958efa3a4a89fd1d12341442643988570219238622988d182c2466242ec4812076118c81b448188b2115c8204067a2122342032c85d090223848d680670896478486b806508ca44fc8ca8efb11fe04dc498805710a204ec8e08f54a27f2384033844b08a6165c89b4067890223848d6885d084e40e4747865500ca019c23288ff120a40dc498891110a221b4472913f1ea6146c8f3513f884a04bc8e0810b0a7a3be404484ad027e44fa8f3c427234208cc7a9833702b204ec08e51e5884212628f0c44b21ae114c21384251d2638cc32a89051222239409b853b0a7a15dc25a849308363a0a8bfc59922fd472637b87050f15471e3d0869ea3471c9c3c548e18902468c47051b38ec60d028c9c3cd0e21238642e88e104963a4c03c8f9e91c321742408453084e109447080791d1e3a4c2258655120a244447291c691c3472442e8481050a114c7cd8e592326112c233806708ca24148ed8fa11f3a244478e88e50a3646cc1dc8789193223845e951c990ba12041ce839b1f463e6c72c91930896119c4828fa1122223948d951c78a7615dc89b51bf86760daa8dac10b001e08c242ec48108a6217409191a3236e471a8d1c123236e04d47cd485d890246b4213885d234647240a18155237e3d5c32a8905122223940aa81611eaa118c2258453084a015c0ce853b092e15ec8da51c988a6109c2128071002e47147ab8f530caa112c48290d712223ad4472853b0a7a15dc25a849308363d1a8e2c13b238a015a8d1c85d090246b42298107233e050c0b0815f237e112c86b91c92346015c0ce819b092e1b543c48107090246b487191e1051e0cec62751e197a60e748f051c9a39247948e0908311fd479621391950caa118c82151e1884e41148ebd1a12396195242ec45310ba460e018807290bb467c8eb91830736050c24091ad04b201ac1c991e120fa479c0b5816523ca2172470c6d50d1a1e24515844490bb0a142138425232a19542318dfd1bf6410c2be82750a760c2c12b88e1044624cc024885d01c2065a8f3c4271eae19548f2c901126621ec150821323c7108402651e1872601ac12c84271bf240e46fa8f530caa05ac0b28901206e24cc231887b2076477e150827504260c2c8eac1050091460e2408f9b232645e48c191d4a3af12048d68453006201cc12c91d70736476a8eec32b0765)) (q (ReplayFast.packedGroup 6 0x3d4024507784e601ca838c47307f5419e23a803d00ed419604a80bea0c318bc12d8232928b18b412f8688926b08c4499c00b00d124c610e8225061524a623a803d00e124861e09184923f00c4838491d8dfa474248dc74920c1246623691c2922f11ec90f491188ee45fa485c47121a10f561e083d487b30f041ec43db87820f6a1e9c3c107a50f5e1e083d689931d0426448f98e8241da3a6c73b0e99132e3a084ca8f2f1cf43cb47998e7a1e623c9c73d0f251e5639e879487eb0f0c1fa43ed87860fb21f9c3c307e50fc61e183f091eb180483348ef8c02419216dc2c105b50fbe1e183ee91430b2c8d948518902214244bc0372279120622a8480909f22844274837925220da40fc897103d225644b889490ef225c43b486b912e21aa42dc89710b5210e44b88429063225c418488b9266222a431c93310c5236e47a88da91a723d44694835922e20d245ac917116923ae49a8918812324d4048489391de224a467c9111289206649088189163248445845a79262169a443c931110d205e4988816917f24c448548bd926223aa378c91f0de122ee48e86f09173246c37845a791f2169a251c8cf094510be45e842e916f22ec217488b917210ba444c8bf085d221e45b842e85db222c176483791120bb240dc88705d9024641b8090802b206c00a481f903e005240cc8190029205e40b8014a2df0f1c8b751418e8e450213fc74504fd44a63f99128a17f1d1c85f4401879210021fcc3c907f11eae3a287aa95370c6454d434585960d123d9c7450f651eb63a287ac87bf0f1c1ef47b18e8a1ec204dc2cf01350b8e16482e28bf31d1c2fc506b8e8e41aa2fec7470bf917d63a385f4a0c71d1c83145f78e8e17da2fdc7470bf50ffe1e483fe87f70f241fd45b5879a16d21eec3c707b90f961e383e487c70f1c1f141c5859a071226ac74909a90a4623d8290a30f1c0c8c3523188de4662917c7f7225d41b61e3906ca45b04040db522b806e03d4914c4190095489e16e80bca44b11cc222522382020894024520781ea4884112821d110a481c0d6521d84d60c2a489c8ef1225485e3c88688a40f22141d282a9061600e403751df820606da89fc0f5227d47061d5919f8066467a8d0c1af036e01240b1815d0756467e01a830aa27f44fc05f51958c5a1a2289fc017009144e61eb912ba196194a84cc77d0a7521d617686f12132221a241c425227d0a4601d827500e501960328291090621d422e86bf209141be397878a968b0ecc190832b0179234619180bc90eb120c35f903890bb0594185485190ba117422f904a8907115422b86c5207d0a4622988d105210cce28c91a285230194148919508aa470409a80650522465422a845f227208f48e0839b050a0ee422983330f122e545648a2b05260a745e98b4500a609d413b84830a3605ac222912b00e1120e1428b9504ae114c90b90e32332088c627816f061648143618e0886670194148919508aa481a148c45309060a44091885123b50a460328483047a467c0a1816b066615dc1489223084a41bc19d810d10b223bc43a8293234141be3be8f5e852347b41484333a33e05ac0a1845300ca1a948378483047a0a14199877105220e6c90e823d23bd488e1cd823d084a14ec47388ef11260dac19d921d8d7e3d7a8fcd1790cad0a4621291f91e3e0a4489f519f88a60194352906f050a1644038801700ea09dc3d083330ae210d428d851900ae468c870814107660cac19080c0a0df120c032906f08be3ea482781350736092c3be919f028605ac8ef8f60a43742bc42c4483890601928d1c8112346204a903c7790efa41428fcd1df1e3d214e4998852a3db1df47d351db825e04d478f5139a272414a8e0cfa70d863eaa8cad19520721b3482251958d861b1481e506fa0de40e422c9042a0df1ab4362903a92030f1c22383de90a3146c0b5885087d3111c8ca43e1878e0f82032c89100ca118422e83e924363a8490e91ec91cb04bc09b8e2891c30b2c8374423804e109421184b50a7a0f54436c8e5122222a21f4c891243a0fa2428d20702350fa644883e900ca117c22e845310da2384428844b236e46c48e1813b20ae3d941ce8779120201d40a191de920309648ed485188ba117c4708453084e092c22590d7236e04ec8e1877d0caa23fc48089311266214443d80312332460c0a1819904b24704024839d23f1475e3b3833ea3833da48e08f0ea32f1df432a51958836124a470c453084e109482a824b0efa469c32a8577120a2444472853d0896435c2498f0d096a106c817486d91c20fa226bd19510d90fa6448921d24362244032845f08ba0a1422991d70736112c9119055232e166c1dc878920ae1de41f48a2b09ae137c1ef8c75080e40b28cbc4970daa0ee43c4919720ad488e44891ed849647b42bb91a6a44300c4024521f8f4609dc34f51d788a63eb412591a70aee475a1a1c2cb071e0d0a895c63f2255487609191b6a32f1de48cb521b9122163c90d51a7884e10943be91a6a43747b444851d7889644da8e8c7050c7e17e435151bf8b1214ea8dec2cb0685465e2c48c82a257005c090834185960d0263dc493092a165437243e9993231ec24783e918e92246895806508c2117422a91d11d323a6c44881591c9204bc22a846108ba3a640ac8e490286092c213842523792246032846108aa) (q (ReplayFast.packedGroup 6 0x1a449efc20d0bed4f76100822691ef213c47b53db8a3604729ecc02322e6081c18541838192060c074475f8ebe1d8422253d787021e529eac27702be01d29e9c25d04654f462868888a79f06a41db52c5807a4b129e6c7590f294f2e3ba8f94a79300dc1fd84e300954f1e3f283950d2609fa9e2d1150e994f0e05080e48687044c1a153c1a7822d345a48601168d4f069e0861b0c1e32b29e0ccb90c0a32c29dfc6370cdd4ef62248490a3a714348e9481b8786206a9ddc57909154ee61cb87b2a76f161435a848a8a4b149432853a982764ea29dac88711fe1952997d32f21b54ece1c788a0a76305840da53af8a364eb609e90daa75709bc1359084a75305640d7527d88ee49f29d3c42f274b42dc29a53a38272056486d46398ce619b43af8638a74311e40b08070a73f096403a41b382b206ca9cec3b1036d4e6e1d882be919b20c44665399910e230a40fc08d0a26207a9cbc2430d7a18bc2e0865327224e56435890890374704316935e8123024440d53938f4215ba9c8c1bb03a94e3e289888aa3cf0f248f350b58052135c85a538d8052171c84f90a707ad44e61e085bf0d7e44e29c5c51b02f54be697c8444a6b71cdc9ad53898446086c0ee938781260c2a9c2d313054603449105237a46e22229c1d29f021d4e061a0876b08894dfe0dd933aa6fb03f4910533b80524cea8dac62f1182216c43b91b4a6f7113c9355379a14e075285ec23f21794b4622f92d0a6ef48749bac16f00e14dce28c851726454dc6317823f26df194c9b6c57311114dae23c8070a6d300a42e583daa6cf12b49b2d353252d4d8e01b841922914d869a0800326194d7e45888b6a6bb04f402b535b83da43d29acc62f11154d5e09e9252a6ab46641c9918282e311e40b89198a6a7237c9a8c62f110d479e23991e6a69f096c117534d8c5e08fc118534b84b64d263178230a68f050402b53458832247a9a0d34107a9247e23a8037123d242e01b83c90832242a9a1c4b5255e4d064369296a67f1dd42c4853ea67b0c1413d533ba586429c84f53398b7e44e299bc8bd11bd4cd63b59306a667023497b53318ed20e443d648bb91e622ea997c38f023d4abe01392aea65b424c8bc9296a65711e40b59198a653094c02c41978732065a993c6a70ca54c9613492768a3b147c28e93238b9a174c3885321a16e10ba98fc41107bd4c764588854a637215c00a5319889e4302989c031243a24c4989531781f643d298ac30b262703ec91050938c5a424a97ec3c7089a0f841ef85cd253a4bf494d5311820a03cc18551d592624752987c6dd0cdd4c3628992f70afa420c92e50bd8c5e42f2985c463110d247e1fd891f07f94876038921d00e54c2620f93009087210c4745307871a0d02982c10505c54c0e018917ea43b0e4c90e53018062423297fc4ad252f15f494b52fd8a3e111297dc095023d4be608f876b06814bde0a391cf8a2a042a07fc0ff239d0fce1f883f308ba132297ac63104614bce23d807090bb05a442e52d7a5ae1112978c3910ed20d02977c0fb233d47868f090a2a44b0f2491252ed81120482975c63721454ba62288056a5cf080413d52e58af614d202ec45104aa0172912c63724494b8e228825300b54b861948226a5bf02f439c80bea5bb058423c9198a5b711ec148888523314b6619190f4974f17b45d3507788f641da96bc63b0c7318e438852d5817a02fc39c90f4a5a71cdc17352498c6206ec92452d18c62222a967c3c7089a1112948c45f25214ad622692b4a59b00740f852cb8a3a1c42964c38d11414b1e23d9198a58b11d403952c3880e4aca8e0c45f23814b0620f804aa57f1a1c486890f10de22c485092bd80160fc295dc0310332057c0ad92b99262012295bc1bb213d4ad62eb83e0a567171c1eb52b182064a02957c4b507a94ab612990c4a557175c1f252a98eba1eca953c7e30f0d4a96038803906154a8e45492a1907e02a294fc857085d4a7631d8639253712ec25f8710a533144c08752978a1a14da842c10121094a562019134a523171c2039290a52722b4451529187ae17b4451928f915a0fc2935c4c124d54a363988786a51711342eb9289883e0f82943c24f00a94a162e581bb0cae472c1185259804e4962941c4a7013549c60139270a503104c93fc037009549f63d0856aa4f70234096810aa4f3035406c8022a4ef01a483f82308c8f1dd436186588c8b12d401386470c8a14f443684c6a4eb005c0255273837608c2938c5bf098d428e23b90a2a4df0f7c936c7350bb949ae20f83dea4d300940ed80a90b6e12b41f25267806e008a932c4cf07f10cce1d885990f420cca931c86f0c5e096c44580130461207e31781bb103e2302930c43100ad497e0818050a4ab4954118525d91be14da92dd19f0091496632990cb098d495e47f90b8a4ab21dc4605253889e015a928c13b00a9493e2218698a49b0ec40da524b8272436a924c2690461491e28688c0a48b070401152438a260432920c3b10dae0af291fc41f00a1419609c9064a47b17442ec87109223146c48844c7896a0f6a251c4b1098e023c251523b8f42204291cc0f1126148de4898686a46b00dc209804ca43f420c289921f021548ce8418513021e487e0088886a3a3144c8e1c08d021d47062f683f0a3670fc43439185922622ca8bfc221009144f61d291c0a1a3) (ReplayFast.packedGroup 6 0x520431890eb203e4b1412c94850d0d43ae31883c325a25064289902d26563d3219ac02d2381042ea3c9027290251fc35283351d1201ec7ca848b034215dc2c28123027604fc81a8f4d1de6106408186d7249a0234289901f2066050c085802d263a470219ad479204e520419a86a51bce37a48758f95006201242458581205a11e408280f3243943aea3c902729021a942458de71bd215dc87593ab291300c4930819900dd521e20c947ea903116422d845520663a24a40901ea4670cec3189232a90b17b420c901ea3e747cc29d54838882008aa40c273258951fe19a9479204e51fc92f8f94a7334e64245547f80f647ac744547d81fa0142875d47d21d640b2a3ec161276211e41568074a8f351e4153907ca8f31b6481994790d4a4684744846728c241f47e6823904d218c4924947b8d0e245643b8914a8f3179c2f6901f28ef11a420b93f3806e0ff293dc5a90be90cd619a91a9204d225e23493f2866b37a46f3927b1f2a0aac15889731d12116c1128221056a1a9402a8123027604fc16f8f4d1de6040c19a9477080610240258037203d0cd693d8f950562015409f813b1e9a040c77980591bd2379c15589731d12116c2bb88970b0a43ac80f9035205a00b419a54778a26122c46291ab10a614ec8e88771066e0d545be52b981c215dc0da527ba352409c15882ab00f63a248c1924b88620162920c513028a04328d4c2b120f94686018907aa1d715e42bd90270dc240d24b9c031044a0874442806e86d71de41b543358a2649340a191a1210249ea0d0c057236e01549438431086a10dc81382391f9a25cc0d081031f9a3bcc11c8de71bd246a47a6946d066a24c4157815703590cd60288049002e00d408f811b21d60e3c1d58341036e1bd417384f7066946a601282d503760234289946f10b22154434881903a200ac8d44973a4963f340dd8de71bd203d49f49207035a06dc74481430aee25cc7a685130676043442c9083215e237c11792490a7614dc12c90330ef212b481a80bf24821b5c0498931072e1a7a4b9c0f528da02540ab80bf126225ca925cde71bd204bc09b8f4d1de603d404a93e9017e4b540db822512e713ac02841a1837610d46f38de908560f0c80f803728ea3d34a3681a1066e08d443990b7112e25cc09b8ef301ea492c0ab92b8912f15e444b902c92e710a44b9853b0ef2167c81a41a1a8da0f0c80f80371bce37a408f811d012a05640ab8ef3205a4ae409b8579034225caa3ac429002210aca37833b28e72164a38d0af046951be19d812f021d51b604b8153023551ae19182de8bab024c07680c08b9f17542e787108d1711d446588c3122622f42a9854f0286131403b840104b2179c345546988b2115c817546788b24abc8b293b6a8cb167490c54638c5e091419d842f1112215c857810f001e4f9aa30c44b218150062c79400a89f108423493c9289d517e28981290215517609a857d2133143484c539fa10642ec086822f02864e7aa2dd1ef0ca55166018918328a74d54a05541f898a507aa25c3d510da14d26abd4531aae3bfc22e8f0d28963c1c229858f226d515e84281b4a8ab22ac2b98650a8a7512c2258f069aaf512c7838d5712163c342328e3b082e247aa28c59b0931513e22593f2a89b10d4249544b88aa3bfc23f845712163c0c22c8f0ca7870c449e140eb819e23e2071c0eb05d2038aa24c7590f25511e189874ca88b113c1ef544388d211ac26a5441873e0e747c445a58b4a21d2a1fc03d08ea0feaa17c32b076d50962309424a80311ac249417982f20b6a5c6c46128012e1e38c874c970b157c1cb87b0969b2d3473385bf1cdd2d362e385c11d1120de39d831f019220da5a4d42f169a181c5a44b7f9a7e0b546cf4b7d96fa2e545c2834717192df65be8b8706a62dfa5bec34d06ba2df2a1ec857119150ee10a82d503b550e62df840b07ad4efe36793bea86f1d3c40a53c5a78a03a2a1ac86510a950ce3a487430a0550c606b8022904b035401146f1904a1bc2a13c54511f107e614481f90bc92be6016846100d12bd658d8af906a62bd25a3d427168d50be310860b1971188e304861f0c462d9aa16c45b1ced110e221843b28571d1c3a28698a85316fc2e08da2a84f509ca1486230c2a2d8aa14d42716d6187467954278c3e189430c8b60968f2d1ca138caf0c3632f2a13c6170c4232c25a3cb4b169a184c5a3542588ba3a82a11c46d0daa1242a10c62d08b2221a8c0c7a1230115560a184c50aa9507e0a1856ca83b00dc89a541b914a4abaa0cc50d08ae222aa0bc591159d505601683f0a8270364068804aa8231d8c1a1540f80960134100909aa81b11bc018918326aa1084a05c04b009a080498851a5a34a10baa04c46f226d4ece08f93b30235501e3c88552a80b11ac89b540382c605744985401805a0fba8d0c14302c60574034893104b246840cd82b6a7ff104c48f53fda3a202a41a9853ca7f71df429e53f98a2649ea9fbc42121154fd6436853ca7e7105c24953f1912a23a2907c8592106224c46f920f06d54fbe29d93ed90b623a207bc0f7075606da9f5c3d510da14da9f4c0f5074a0eac96a919f01264ae29f3c62f04694f96025804d01a224c2930d2612305477e1d8859f23bd4ca62289328a7c711ec8c15077806241da410c82105b519ce88581ee8cd719ac21b8672a7c3)))) (q (q (ReplayFast.packedGroup 6 0x4abc8d693f89c3715e42c28e1aaa6f03d4910553588b211547d040ef8abe15a428140df812603bc06f55339f6e15fc7d755318af216147d8552f9efa171ca96c1bb26f14c4e41292c504de09ac4948475079200c4a3a922122e603ec98995072a571d1c2004825844a4b14137826b125211d41e49077006245cca8384010e8e177c41252f583764bd2a94c4590d62122aa93c515110d4c2e286863126155496981810526ed548e289850d1eb9548607e9221044a4dde23c803126ed547e28a81470219547616782cb023d355e22c8d56aa37035406880bcaa3301c40b2921caa2f11e40b58070aa2b088c02452cb8a3e4b2aa89c47902c201d2a88c02103dd543e04a8120aa1b10e4011550b8e6e43d2a84c6f50e0a1782952c8852549541e3a480db0615485e2319216aa0b102ca7d55038bda1abc3c88cf8904b00c44128930aa031cbc2f054fd81fa4c0aa61c871291b21940ec547581da4882335c5b70ee219aa9bcc02926f148ce0979232a8770094a1d41f9862a07e2410c31110414a161219284a4c708fc931546f847a52329e4c41927914f4622b93d0a76f11649db529180524a42986c12926191916216864489470f0c25149458d5a25129e7c51328dd490609492409693004ca3a46238c462d22961c321279d169e01492c2878b0f142d35061847e4182263c027098d103e223840e833f0e240cf54a986f252a2a0ac4612829527e1be949ea7ab11ec9ea491182b224428e8c12d23a144ae89583d6a80f1ccc8b64d558e521d52698cd551a614fbe3188234a69f101c8e0512da2ca0f5a878c0d102f541961c382809c3b14a43284e0b8af6501a0d8c13902ae530c1c281b09bd703d48324dd1a25a1a626dbc5a920c5365620c90f09ae711349354d559aaa37446b9807d1c15005641f80149ae74d3c83e4d55a69e355483e8e0a9aab4d3c6b98d951aaa540402a4d95804a009c6db93191bd535ce9a793291c3a431402a8deb024635cc6aa94fd107e22a4a1c4d7382460b0c09f813d1b2a35cc2c3877d0a264fbc9205501827e01ec6ca54fd858e0b0425a80a8a69f4d3ca7e8dd0a9ff104c1f054fd84720b0c16282c12652093c70e8db727ce1704438887310ca466c0ec80291bd6494c091877d06d94d3e11c934f10e6215c161807d00f2382c6ca91b7291604ec0918d5523a235ca9a7c2c3058a4d3aa7dc4590d624b0ca7cd16509154d0e0999342a47353e40259239009953e601a8033210a24c402854f7872609eaa7ad311009d53ce0189134a9e317b449054ef81ea488411192daa9db11a41fd54eb889e49aca74c14124a5539e01994430a0d539620290b2a9c7427ca70c86510e1537e2319236a9bb02bc01151938796464a999c125266547c609e91f0881f11a42078494a9b746ac8ae8537085a194aa6cc6d92111535e1e1850d08ba221aa6ac55f067d534e2db94d1883641b21eec5b707b94e8e28d93a2a55711349555379a6f20f5aa67c46b092d5336286930aa6730f0499c54cb88124702993c62d264d532636c94c7883a111c844547f88d651faa62c03124622c1c8d046a1811a42020cfc19f285d1a6e350843d0d354e0e19d8631270542662bc942111be4262a61c095023153061e4803f24894c16268856c81731ce405c9304a97f0c7c5c3549b86fa526aa5ec0cb01d152ee493874ca973066402454b78b3a125aa52c71b294952d619094b38e6643d2a58c33b1c7d52be3ed94478e36511aa56c22103e152ae1ca87b0a9531ef4a53c7590f2d529688d9446a947208c0c1481f804a207a087d0bb210608cc117842d001e043aa50c3171282227c1d15403a8060122a4fc75b0f2d5276191873703d60b92a4dc75b0a921e5aa4cc389076d525e19382e2a92b0c9c39690f4a927096415e54918e7202ec492540b848618c41349284a81306ec85448b7a19222da8b0c32d0fde4582a02c1550276471402b8017263b10c40384b078726502a246c20d0501042e5839033263a042c7fb91b70896048c2469409291604ec7798f4d011a524401880371d12407c12f9081280a40b2840c15122a2420457c5491a63a50242109134a91b144c19d946f24364f4aa04c48d263a112c0858ff71f2a01e4a048e88891b4c740858ff71bce37a4247848d29223e5403c8e89006201c48d0935523d6012ca098201065e0c2a583d31d02163fdc36a846d206a523474480791f2a46dc225813b0f123d341ce87792926165c0ce81a9205a05445835493a26e4c72a48c59d2639523698e846d1bce37a4a46848f28b1523698e844b28114c760858ff70d4a379c6f49027291a4c7403e807f1d123e5423d803105224f549f1948f25ba4b6c8428f4d205a012c02486eb0a2615e420183310652122c2cf9171036e23143b88123235614ea98ec45b08aa3a2498e901e8fbf0e743bc87dea91f0554963548d82161b9a850c1bb2141522e22590d6a90f144c19d946f001e4e7aa42c4410d450dae1ce836aa7a718c49e954818b3a124aa3fc597092551e62259400a7570c9416f531d9bce4d12932c07f1f29042e0859479204e521c204901e8d1700f4465868b122610b4342447188e24992875c0370099068603d8f94821751e4813810b118a214c8758e8900f63e540d0813b027e3d347798513011a51ba875c10b1196244c462947f28f2409c35290772066) (q (ReplayFast.packedGroup 6 0x460cae084390b7e43b68b9806f21da05a40a050ed86160ecc876927b17d554be45386c500620124ae395bd2b4e084c8c1843100b208e4a9795c984ba560aae3c03100921b14ade86e72b82571612c86c52b05570e2869098ab83086c1118031230601bc218843900b245cc0ee81e901aa0c2c1c485bf17d556fe28a938297d72fac1478c88ab7b1b14addd5a727c547f623d92c7052247f499955b98a264952942c62f2509562e2e5958aab6f095c02c55b585e609eaad9c0290b9609248954b5b85920b340f948a780fe229cad88b5b0d7a03f4ad895ad118a22941e09439004e3b943179418ab63115422b8ffe96b71af403f88a716b656b446288c3114a42cc7df8fbb2b5f18bca6b4b5bab5a23148ae8853114a16fc1eb83d30006009c25695af16b610c402c82390c5e42e2ad7c2cf0592030469f55ad8b0e122a5add19902864d5401880490446086c42e959501aa077c060945f1d61229e23c9183114e041435e8b5b040256b41134b5b914e47ac27e84f901fa11e48cc8143230605c49958b5b1ac246b469f4b5b96b64c42ad4c5bf14e12d6e13a820d0dce161c6708b5b0c1e338a453c4792306096401880490d7a56a422a8dc12b4a3eec12188a6ab5311e48c18031009208048cc814326560f3cad683bd044e0ca42df8aa10916231442988a5216650e4ad48f28954306540c88aa0ab5b00c41e795a50df61c2438691730bb61e2c2df877d14ed56a6001945eab4f0964ac155a383ce51aa999d35502ee46620b7d5752a8605ba950c8a905aa023495051fd806247f409e917500ad07567f58f330a264b420b7c16f115643244348913118e07547c48f9f0d96115424593330af23eb2999cf9f1b1e00c423c817123064ccc02482132b4a3dec01485c72b3f08ec9c853339b1e4c4413a8fb30a9717b4aa441d582de432446381d523324b1c23c807f201e4054358957e83ab05bc86488c7115621a42a5807f1b9a403c2c09529202a567c23d829104264d54a2c804703aa373445490b71146420c01882232b2a217406a8f4103be4ccc77380bd0182048c97f559fa6fa4d0c773454b82de22ac489854b042621a403f8dcd2b4a07567e080290b8e06ec12081d4ab371e84acd454b88f2460c12c81710062152c13a807f2002405422a86b10bda18c4343454b80924c4403f8dcc82df00c41e0816f23324b1c037845308f21b9c12c959f1f123e7c7d98fad0d9617b4ad690bf04022c7c13d8631072a48dc2a58cf8ab3f466496386e708f2567c85f807f2002405435885ed196e2c7c0238181155d567e373937d00fe40548078ee70d62160401395a307ad05be018816f1b1e3e247cf86cb0b4e11547bd95a91f661b9c2f6959f1f5a56b410d90bf0446217465b8f23008e569c06a959507120e4c648828f17e1569e0ef95a7121a5522ad6d37d255e3b22ad5c515011a4e0aacfcf9f1f6617b437385a71ef6363c018847902e256948c1945900924df427e8ec92b3e09eaad4cf9f0b4e3dec22a8d8f00620f3c23d829126aa566498882232b4a565442e8fad01aa3c8c0ef95a7118a4eeaad3c51523564abc76480bd0182048c25685790a6d05be0b7807f2001569623c817100725652ad0c029256505be0b7807f0b4e3f0480a85ed0d62373437395a1201e1604abf88c51186214c456934f000200241eb95a30446086c85f885d196e3d0402392f703162abaad1c03123d6012427c84fd16b6186c67155a19b9a00c41e7847902e200e48c194592b2a01249be959909fa3b9cacfc20d19ee009c5b2861b07ad05be01883cf08f60a449aa807f1b9a169c7e095992b2a03540b78165201e3d049578ee703be175425683d500064c320efc1df03ce008cacec43300b1566e2c88812ab330124988959785920b3437d870d0bb607caacac22304360c2aac9c0d10615564645691c0ab1f17b465b558d8c5e090c93955838b7e18bc11f9583000a44aaac5c62d225556262899587825e518aac2c5132aa9560e85e91cb2699560625683d2aaff115c2c0848aaafb0e3413d51fd806247f442e55498c625522abdc569101d0b7611182dcaaf300740f7557587924dd49a2553f88ea54faaa1d5430e8e1d24201803107fe55d4abbc4071bf155d63a48747080600c41ff84051b0601fc6e1428d849215cc317828d212155c61259196a41311e40b59208a12308fc848514d824a4532146d0af10d24e441469272aa87550cab8803122e60f24ab9c4071be955c6202956f1b8201fc6c0556f806255b61e49172aad74e5432b556991ce15cc32355678c5a1ab49da4895912a2422ab2c62f0376221c43081d8aac74c84a2e5561812a10cc21a8023275a070442e554d849218bcaa6555fa9ae557646f945ca4bb14342be8133096a4972aadd4211185025e04b8120aa9b556caa642dd85ba07baaadd1cb24e5556611e812706764f4c90d951eaaaf15cc32b4551828e14542a8517ba8ba1df48bd5555824e518aaa7c1332a9d554e3c88c9aaaa3025409e80beaa9f12d494b550f8a36543aaa6c5cb0492194aaa5c92929ee4b12aa4c25d0d0d550eaa1845308ea11e420583c1080e3ff481c90370d7e16fcaa3c50d26e155161c483b2aa87100ca2c5375806245ca01cc03926e955069a18fdcaa7f1d1c3a4803d080154f620c81032a7154ee137815f00dd54e64128050a35b) (ReplayFast.packedGroup 6 0x1547048e07052222149f1806b0202095a865c6ad0c5a4abc865957083ab0204af081d4abd347bc9f693f8abc745e432c55e1880653caac5c6ab2b1557562bc95d3a55e21b48f755d1828624a2ae7d0b30b960934af1548f827e06da999c071002e02f419081aca3df144c25a812d0a6d47362cf91cc9c4f18c49cc48fba3de122a0eac08103aa4ccc713803125ba040ca0294f30092106410995b10d7a0f04ae88fff0d7a0f0479f9011284216fc2f6862791f6189a999ce270782405496e900f29e615e428684192a5257548004e27a6664b74a7984192b62389c2bc850d291e2314a8dc6bd0915523e1e093589c4f4b1c0a1948f25ba372c6e48f3f235a389a999cdcf1b9a00c408192c7291e4b6ca79804902863d041948323235a573477341d583aa546cae792dd280a53cc20c84810d8a4ccaae7c3c125ba53cc3658419207e410c9dd930b1185546ea8d95d32b9d0756af081d4aac3144cab055e78e921d142b755e1aa365782af2d0b30b960924af1c77d2b4d5786a0292dd0d8a1154999c3c12ba24ccaaefc00110354cceaee851326663d9aaeec3c12bb716fc9b855d9918a14349ac55d783ce0312ae8c50d27ab4bec9dd4e27a58e056c01893d50206012410994f325ba565496d83290646573476b8029272d33e612e8ce18c6206ec92a41d5aba2574c37383e70062040c02495d3217e1b2c0ea87451c4217b42bc8ce119f2167c3c88e2683ab00c436583e7217e5764a0281d52bad57668b98e1f0bda29eaaebc3c11ed614349dd95d5a5a223120eac6cb280a00c422a83c12776231445292af0b4e0754080821b110a4664218843900ae016486b812303ba3c4404495beaba700c4a0292c70286575423d81030092084c365952d2ba635c49dd91ad118a230c6a98853027e015411c91fcabab35bc8ba91ad21ae3542ae9d2c702b6050c9ea803102060124a79940525b6565419183291e6657348d68ed8ab9b04fcae655d188aa573c36583c125ba4154a0285ed1eca144c12e92378c6248daae7c29127aa0f3c01892dd02064b1c70b8e150092056c9b082131fca54b62e3823b2a5954563be812f0a7513462689176a777115c9dd427f8fd209faa7cd4f9255d04060809514ab9b06dc27580c4ab9747bc32c55c98a26518aae3c387076957163a18506ab7b0e1c13d55b787ae56d68658656ab4b0e747d555998c5a117c44348d7896612bc46b5583849655863be9566aa870e2c3d85487827a015297dd359118947f60979486a3231dac1a250ed824e0ceca8f4e0f812a05da6eac62f2321370e31686548d0b38741e94483827a4bea040d5430102120c70486851c1e4ccc6e346859b8e546c70444838102550c2418dcf0d0a37543558dd50c5a0c1c181827b1af6460c218847900b2372c11c917a8d0b0f046e787450e861bf4379830305ee0ecc34286a50d8205bc6ec4685848a18bc9f18259258e11eca9f8dc308aa35ec342816b22f6372a342c2451af61d1418183090e92358c0bb812706765554087850b118615ac2bb848a8907120c36295bd00fe57246cc448380fe364a0b7c78b10190206aa183c1010205bc8048483201618b48768fbd2166228c34294cd200d1a1685988ab215e11e43429182a1db3e14241900b23fa401cab0825908c618b41e086a70a1a4d0c91b8ee30bda43b423a8ffcaac3460c2188059047254be31686a722f547f623c9199028600c46e295a500924cac79e91ad01fa3b8a241d3e304b2120c85a8fbc89074f8c963814304b23e14a97900723fa059479e8515078204a412284832aa947f68038f8523fa4d0c771552f88f64d541488dc5006256945f5d311009105beaa18beb02dd0a36859802905194e367b095bb20952fae5f5938d2b6d4cce12e922697d7546c9c68beaa1db4cf49aa95b526652fae3738031230601bc218805921da2fac9be50eda30610c4018805900de1b9c8768beb844607a4aa285bf0d7e2faa876d183087200c493086e7009203cc08292c50b7e1afc87650b5a16a5632146c8ab0b960a32a8dd3e3271b09649135361ab2a5662913c6bf2b0503ee07d922682df0204aa18e07268a05ba58fd343209105be0b78fdf114f08ec0efc1bb271905be81c8fa702de413c37386b30bda077c82493431e0a03f49be8223217e2abc0c781811922551458f41df9c0e11e499595a523323d7c9be8143235a3c120b7ce071f4e00c41e7847b258e0a449aa959904465694aca885d209203547af81df02de4d0c782416f8baa546c256812326c10206aa1957502de229ca97956101023dc2a10c5132841558685980290b9622ac85795611f161aac316824d225557060a191acaac34f8c342c2592b190206aa1957502de229ca978f8308aa00c402f86bd0b7e55847c586e70c5a17b40408833109257047c395c501fa3afc01394391156228c8648913115a231c34283ed0a8a122aae2c049042642fc4908aaf004e038aae0cd7908f24cacad291991e324df40a191ad1d7d55862df8d7900620f3c1e0847b258e0a449aa95992b2a569431780d502ca3e1c0ef8f192a4e228ca1c83d3004e12b42ea8ebeaab7556c245533380624d54999827b027a0becab08056a67b0c0499e55bb8a1a518aad3c8ab0ae61962a97c6c52a5e569cadbd183086256daa97d52f0d8a56ec37395c501fa03cc082803124c2))) (q (ReplayFast.packedGroup 6 0x386e13580312a764b7401493292226089415582a9054601642189175254a1d0c6fe816f1c3653ea6b8caab280a00c4a9d802926524984039806f0246066c21c911302b645cc112821d12e6553c95c8d70aa9f354c6a8830a955700c483b8aab2a9e100c026882508165a14999554f95564ca483b954f236e468412c8141265642d47d98f1126864152aa7caab20ee553c2e595771e0e06ec121966aaaef553cabb95aca3ab47549bb5577aa9e00a42188059047257faaa7caab265200c483b8fb3209e3c44ad088a9216e161caa791ef20aa545c7b54aab80622aac201804d2aee5a1683e82a3234155de0188aab08060134412821d009655ccb42826f2622102cabb5685a6522aac0188403009a2094b3385cb038e0f3c1de804b00e610c402c82b12756102c3538407187a0b5477c56678816101c81c4aab955651d683e91a1054610848f54aab955651d4ad6d18304b242d2a3ac0290862016458fc239296d2aae994803120ee2c7c135826f2cde17ecad681c7079e0ef47d3903928ea17b42e3804915560aa40c78c86ab5b2c7c135826f038e00a4ad69666ad0711e401c55ad88b21ac4ad090c9118e56b2b37c031079254fca9c91732621599e994803120ee599c0249539042643ea58fd3290062498403992c5024611e4b378f05163e3e9ab37c0292cde00a4b4093432cee40fab40cfad0af212d428693eaacdf3c2c77e966f1d9159fe12194b6ab1700a4ac5550191465682336c3cd0866110433795010cd959f62e394f0acf720fc4335679a616230ca9456778b0e53eab3ac4ef00a159ce46288a52b4145a616a9168ace3231ca945539883254e2b37c58129f538869d580509c3f387c710830aacdb1b1cb14566b85aa42a2926c1030b3e4932898c6f9226151d67038e0926214c56a3a9314acd3363c6c9830a851b17b4146406d887601b4090540985aa502287dcf7b0b8e3ecc87d8f9e89af135cad056679b26363c98850fb8d6253c265ec6fd21f52d2e3118cbd196e183c5a5566582120434007842d0469598e03192429b2b00dc6ca5615a716047a10fc221240607dc8bf82d12c29086610f821906154ae695788a9216e20fc25a91ad011a47bc0a192b9014959864588870a9db00dc20b94ecac8f0884b23565fa7b2082c185565d8eaa1422248c4690921596e0a29600acb31d74b2bc7270f0d595604a8139023d594e212842723fd5946462886303a1593e42780e4ac271de48e94d219a3e348438853e981ea584c9f4564d870a0af2b25c7790a7d592604a81390179517e0a2945eac8f012489e82bea5df01349778050ac8b09648c1564387161a7a1b6c33706d958e61369638a6f30b3c9bc564188421252b1fc2c9059a07bab1ec6e128a151f6210947ca1d7105c875563b88425002b1cc271061558de236869e86db0b441b656358b1e1262b19c59b092d124620a8490a1970b2486556318b2249f2b17c33b27ce003c084562d8eee0e7c1b75573881655ca0b7c6f30dfa1d140b755138a421112a5bc62d0b7e1a9c89544d789ae4bd29d8c6d9296d0586a89826f0b260584af393a1007611e484292a507564ec2b15c5cb2b6d58a62bf848aac4f16fc32c562588ca221a6e1c7751b85588e1698874ac430abc0db561f915220fc055561d8032012ab0dd0b70a79586601b83feac2f16748f2561581c202aab09d13d22fd584631686a90ca1583e31686a70ca158362108500ac171d1434d54938c5e524c352912aac1310ec21a8494a9275634a499390ab4f172cad390b29b871aa46e156078442497ab02c7430e8a204ab01d1732109515e0ae9456abef1b84afb56018676490aaffc62f010157f631686ab0ca957ee31686ab0ca557e69658120abef168424c55f591424bc440855f384e21e8c34d55f18b96195aa49c213292557ae21c8433092d46fe3ba91bea9df4594a9454df8676043a9fdc03102024b6a85cc62d0d4e42e20aacf0302aa3ada707c4b50a1a4fea049c0931c1d4e4e22e9526a71b101c77c41c3879a070c01153798592030299cc59127254cce203903aa46f186c56950cb86420c2a45bc2130847171c9bc40818d7a4ce2035c0812bc201aa146c51529bd075601e847507fa4b14106954a82ab118ca93406b851a01ac91b808103aa501479e81551ec2432c75b90d701f204fc90a8431266606b42cf95c700e90a360aa806b125248dc0ea83c10a2604bc146900b1ffa117ca31428d80ca518a0aad2c700d748dc04081d502aa01ac79e816102aa3d741e0850d051a3d842319582851b05840aa8f5d0a1a108c1468f2e884735ac6b6862f0efa108ca778eb688470f049578137084622da035c081028648dc0ea806b235a144c0b083c1025e1df4af5813f00aa08e49c690072016118ca31538d82aa05841e0938d245621429c6d567271957ae7718f031e0e092c231956680d748dc04081d500d5573609f80bc80d7050c8d6829127c60964035810329e60124af595f1110a0c8c19495cd244e3b8aaf8d2271b8d57ae9138dc4a46f075404094051ebe144caf589292bda096496381d52072413c22f900907821acc2f69236abdb00c403755eb83aa0204a028f5f20120f040a18161235a4124782813f00aa08e4af5904f08c657b412c851328de18c4af7c00f24a957b609f9260abd702040ea94051ebe050c8d68f05027e) (q (ReplayFast.packedGroup 6 0x18c41374c3788be0f0c31686ab186e3106a9388c3277530de8bd8f1a90bb42fc1de8fc9204e17046af86a70bda217261ad233118530be22f83c30d56122ca1088c292e7494c02580b72889037e018953b01ea46e4a9b9207126225cc95d82a901be137c0da4ba3883e4522137c3c304de54a242ed31d174509be9c988c280db08741128031012a2174a8c806f087201b41378023038a1c141a045438062150ca9d8c2f1b520122617c0312a76385c4984b1f883e48e22a1d40d0a864ca401c8b1f155e3f3258fc543007200c431686a7155e4d147e48f731f8e10241e18b1f23aa3f2a2a1d40d265200e42a18aaf268a406c80f86310d62170455780390062406c7768f8f0486009432993970ae6084c46591eb0092100c082957f26ee40725ccccdb032a32222a1c543155f43149298031083e47ac0a08225043a0a8c42e806e8a870f9c9948039006241dc2f68543204e3bcc0858f950d6210245578073086211e402c902d047216045cc82d5185e012411290bf05be3102617c4f9275630da557c63108121ac42f6845f07ce41dc12c826b04de1a1c2fd931112262abc46581912a51150e2f683e726520ef422f83c3007200c483b86a70b824654930807300de10c421c847900b24c748f5804909f2139c9d58cd91d823e4c01282d5185e30d42a182392ac9336698e804909f24bd417f83890bf6321c0ca8cd8a63b42fc1588ceea5eb03cc27c81770222008c2ef8cef19b20acc0ca8c86a32b00c483b826b04de17ec9888cef055601225ccc04d217e32dc1588b989b77107c6dd50fb8c6251ec97a50858c2e07426fec41d298936ee988804a9b6b107c0264db18b821a9c5b08cef0c1e33ca4ddc9bb039a27126d4d08504d652226afc2431f91355e012813105aa028a490c1bb27dd1a1628a812b0676189e0dd8631048251cc8e1415585aa076201cc15529fa0554989932920ee135c313803912423df47f58dbb1b723f643178685044a4ddcaaf8fe69243189c342821312412a861219390924306ec12084228c4f055401881c289af54dc09f92610546015201cc15526264ca41e7803120ee135c1de8aa10072248431387471b5a36a48d0907d0b7e1a9c2f682a719dd24868c38da722e616fc6ab46278072135c550815526261a14109822526ee354c1e085bf1fa63f7435385ed2616189a342d37d02a900e626b8aa102aa4c4c1e0803108b21aac9be8213044a1a1423c80392a2e24840008db1243a357c6d48513103536c66ae95851ae91a1635584590c5a0f042df8db10b0e122c462915d114a1a149ac45298a520f4a6d8cf751ef236c428695de9aa74684918846f20fa09bc9c24aa1805259fa26bc15526522a848d0907d04d609bc15184d71b6a36cc98a44d78472096426b4aa182aa4ca41e0937d044a2a846da8db31ef63f7c9bb85872cf23f92550c155262641dc1e7937d217e089499483bd078200c48ca8aa11c124ddcad08d5320912a86018932902aa4c4c1e783bd20ee4df485f91950052084c87d8aa12cee37f28cacdfb22e6171c6abc5ed14d92a86112815526264ca41e09377154240fc6a995a0954300a4b3b41c3880645220aac15526064a1c8608431038606648cc415582aa355c550932920ee3fac76d80271ae318bc12285bf0efa56da6abc403260247ac41296851aa3102c2038fd2954300c45508d51250e43049818199263935465508d71280a4b740aa9329078241dc6a891951daa355c76b8eaf0a2a561a8cad32902aa2a8496e94051ae235441e09077004e54f442891951e5e3f74925c12d2b75465601891131c2e18b435589210862016411c80809c2f087411280312a760bf41848973254a0a8c9254d53a616228a6a8cfdf1db23f94aea8f32954351d45504d3d921a243c45288b107ae00048e04aa182aa4ca455081c31fbe3ddc76a80271a7a3cbca5b823900b210c4ae091989a7b4cacaa04aa182aa0f040188d510c5a1aac0e18aa11d7a34ec69e8b1f23aa3b5a58fd57f283223120e1c03121824c049818431086a45d4a5c90c10862460c1359303233203449aa803122ea093c110928726520f3c0bb8111038604149b086f305c6176c0fb4aa1804e1aac22c8031154211e401c918304b2242c49091eb009213e42739439296e22ac11c891300b2465421a878f0ad524868c1803104260894151805922ea16fc90e89210bda36a2550d329079e0ef401386ab0062354c0249539042636c458f8059086216fc8c194390552432455096709b6316fca788f749aa7009c1e08031020a03cc58f8059086245d4a1c921d11464c2c6d84b1f804e2c7a6a8c1552652385c76c8d531aa2524e86093030862460c9aa826b2621385e0aa93290062524c94390c126024c0c218843522ea46648c1935504d6385ca5cd52509f2462a70bc0d10246009c1e7968126c24d0c70b5493a65200c47bd8db51b664d0c7f291d588f200e40b891d495570914b174155a65200c483b802915564b74a028d712bc20554a5c85cb216622ac43490af216a090c12c949324c2066c03754b9a09e3c4482a95d51ed535c6018907d236e468491882a329710556555940525ba0f046b885cb0c5a42cc45182432b1650240aa4d719556501496e9329078235c478290491ebe04ac70dc4632b5535c60188aab2a7635c41358e1b079254fc41296030091) (ReplayFast.packedGroup 6 0x9745bf4d21842a369a5bfc25b1a65077e5bf828508fe3484900807f00fa35f46c08d0b080a00c40359175219e01646ba823903bd4aee16582c9053e27ec1a38a12a32b00b493b4d8f8cce178a690cb7f00fe3482604c35d069a302269cc255232934861378b7f006201f46854b7f96fe4af4690807b265242e46c78d75257635f486285c1047218bc69c877d0cad34e60dd90c5047223fc48190bb10ca4f9c19d8d5926ae055469c52bba57a348403d8b7f217235d49948d8f24024aec6c052bd80722dfa94fc86503a134865bf870d0e121bec3879329217248046958d0f1a42115494f8d1b25771014a7288ab215e090c2e580290c5e06ecadb90a906a64f9a94fc70d0e1e1bec38492011a420f0c85c8d0f265234ac86282390c5e06ec94f8d0726ae340c3be802505aa17046a2cd450cad4a7eac28d0aa4e71304a2250b9849e42e2933c1bb02ab00940aa524b85f20bf416582cf02324e2ca8e520784a242e28cac2cd0592175c0fa50b9844258fa5bfd0b91af248046e091951a7e2dfc6e4803104de36f42029342a4030b3416783c924cd46565bf82f905fa42e4018919522ea4b1c02b813d02ed2dfe9038d3f121637045bf92011b792dfe2028b7f0aee0b2cae98d612172482628d9208a40f2dfc2c89206a47300c4137520796fe35e438486fb05f20bbc1dd8dd71216481c6e084eb098236f42028787073e1de463a521d8ef23072903c0fd26f1475601b914896ff35e438486fb05f20bbc16583b316fe161c09a91d50ee21e2c22892e900b204f411c8d610a260cec625920f030a490a5bfc2f905de0ecc6bc847f059242e4018826f22e636f403590cf16fe27d40ca89eca4030b3416783c7004600c485c51d585960b248ea920118be0d1c61d520185960b241a6835d1809475616582c9182a312c1a98c82a32b0bec17c82cd059e00c4011843904f6460a85ccd1500f635e284cc8ff11be194c29b85b7095a0f8a83bd083048a48049194fd9a8ba1df412691f889af04d426b4f598b5e17da70bc57d209936c609e92869b5352dc85c80012b2223fa6d2d0bf24f6177c0f84d5f848249ca6abc33b0a2a4a7ca8f4d53880a562a6a2d39503b13366a0c88c5277530de2e39408986b12b4a224c2fac3e0f525ccc58729de4aba44ac13105aa09343bb8894963f090458f4015802a355a58fc33b12412abe3ba9610912b58b444a8658921f4a7c9fc44d78efa14fa06fc73305cd01b62379096807341dc01c806d2602135c06f841f1bdd135e0369303020601b498484d6904b18b422f8687121a243c43788b1257a4d2226bc0df0072135c9948de889af037c01c86312a7e377422f83c31afe01b49808403006251d46f086ab0b0e122c46288c3283250846f295171acd037e26b806d0442037ca49806c89af4c2403640dfac7e0944acb406d80da037c83b803909ae37ba2eac41f29e5037e06f84d780da1bfc379932904d7113c2ee928881bf01b4a9f80391bba0f0c06f8de104d64b746f2932909ae50146f48d451ace04b4ae1426b80da00e406f8de12a7e377422f8da5265237a4355824304d6379423c918304b2150e2f690fa84d700e46f093291bd235fca9f8ddd08be16040b4c4090249037e0368039234236943a186ff0de61d1c2f0932920fa37a415182a71b6101b601c803120ee01b406f826f1bd9037e036803120ee037c2ea826b27fe3f6499490c50a86410c11c8fa10c5e1af42e081bb0ca623fc2b990bb119656349f38259067601cc0378f5908f205a49f29041080655fa135c06d01be00e483b902108ea4b149aa826b2cdd175601c90770baa4084814882521d517569ff8dfd2075037e01880df174617524b9c8c90915175606f85d50a8700c42a1485da72a194a092c2430249175655780de8a8754ec58f41258c5e170435e945b0915037e1e1806d007241dc0928ef52a42037c8178f9708ba4ca4819850d051b18bcab14125a0ee00e40368fcf07864ca4819828d205211540928f9725ba5014817924b1e9d0a3683b803903764ca48198243004a468412c958d0b8221c416a948c824b41dc01c93292066090c1e1803108aa024c81784792a2e460c0388f4f04b2050c09285132369024e317955e80db00e4018806d04de024cab68dda812700e4018826f1b460f0c22f809322e645d421c918304b218c40dd805700b204f411c95b91ac909be1e3917281270b2401c80311b46350c0498ddf2652379c8b991750d5610e402c9183054e0b544fd40938072368c17d870d20ee0f9c2fe86fb00624684994907d1bce178c8b982a3054e57ac02484fb1b6101b601c803120ee150c989952101be4ca46a9806d10a2024c92990c512e6048c09e8239080609bc1468f9d207e3d542898b492aa90a361468f570d6230d49dd428d851a3c7428a8b4921310a36355957f118a46ac8ae95fb0b6e4bfc8b7426f9f3640dca97903881273e3c80e8fc7203e406c121862d0d5645ea036c5431aa64ca406f9521262600e401890772292107c9be840300da21740498f4b1f2640b42c38c2e812700e42a193290062452420f90772626354c9be885d00da08741128403077a0f0c06f952104de30dc31686ab0472016421884332332460c9aa921d04b20aa415580930046071437b90f50baa13ac1468f1b1e5617045cc4c37986e09be7ca8f4d0b02))))) (q (q (q (ReplayFast.packedGroup 6 0x40348f78ffb241a107c83695ad20321ac4802927b2b1d59c603d8e80acdf40348f78ffb1f1a375c6ec807b1d0259ae96393e300620a441c98dbaac5f11eca2c558f8812563ab0fc2432491507603d900ca3df009c25a91ef2026507480691b70246587cac38f45011a58bc42a9083107a237c0548e0f05aa405cb31d0cf1f8958be04693f922a2050c9188e80ac3f47bc809941d201a3e34a27961f268550768f79013283a3e34a72c40b268550768f790130af259aca728405283a4012a72d1ef2026143425a802707824abc9f59663114547be8f781372c5d47be7c694e5255e22a485b9479201a01ec2c38e8123de4cac7a25479884251e2a72c40329ca51e4806562fac5e51fc80694e52cdd51fe225947eacdf040c93a962d1e8a05648e2562f8806164c081962eacd7100c95788a3096a009c1e096630a1a100c9f5857908424032b31c50d0246015c8db8451201a405c22b9350ac5f58b49d48f44ac5b4abc45490b7107e228c84184b5004e144c04693fca9cb1014a7253eda3864fb48f7561f880e4012b08c02d103d539e028804d006a4c42a72c90b2009240648084bb0b3a040c7ac805125823554a7348b7878622dc740807b005a4a8c7fd84051f1a144c09792a11dd6435c09f845100aa405c11c94e50efa22a4ad390b7091214ea950c12f00524abc25a92a0a5473e349c28eeb174700949bb48b7a5463e342c388b71ff6494c018810717460502b01d243243608ba45bc03108fe101403595d308a23bac02c823901fa01240dd88b6a54711fc2ea8ffb080a01ac014930925463baaaefc73509861c2c86c54b3864652caa77c20129dd573619d8f26a5530e5495455c18fd65472adcc36506aa2ff221ec43b087a1dba86ec34906c20d646064cff993a437467f8c9aab5b00dc2099281009a13746db9618ab5741f40355599882600dc027522d8b3e48b264ec78f193952e63e194b89b53101c6d4466d878e19b2ab7c19b2a8954c62c39530a5a30f0c968491faade247a251c50d094525162338944a14308ec85054d988965362997c095265d4c6e392931aab2348e46fe53ffa4724ffa6c3c1df1b0d381e59b8e06a41f04d4907468b88c61a2a40dc45f1035562e3b28444a76311b49d854238b36508a670c26919c1561e09d91b6a1d707a4875557784d24202271c4e30ae955b607c948ea49f179c26287a124fa11dc92751b584b611940a89263236a20ac0068068aacb014493a92d503ce02f2916c3af2459558e1e19598a30311dc8c0555fa19e4bfaaa0c2572189536ea6d88c4aa7f04fc943553d827e0152a9dc2ab234145ae236916aaa731264331906ca77b1b6c2cd93bc8ba3174494d552f88da125aa93c41b28893d662238f588a5316fc31683c122ba229444585292c1d52de01394b6aa4b009c95c5521aa4240d43648ff6aa431afc35d8ffaa30b0cd48c28686a83f10d42188af9283e2e32343c6a70bda18b422f8686aa3b1a4c1ca87acaa33005c02654fd870e0e4c0da54f199fe4374680ccff1a01327664e90dd19fe53c264ec7bf0f8e1ee464e54fb87260a02680c7d31a0133fe3ec87c319fd53c63df87b7193133fe3e78cfea9df0e4ca8354b98f6e1f04641549385520ca4ae342ab82061084028859d09320aac100949329e609e2a49c387072651929eec2ab27b9523622892bca903106c26089009eb3106ca4046958d2a08347ac5489840245daa3dc4d50a054c36046930c8b570f841ef87350b561772a3ac5a92535516ea8b816b241200ecabe8074a83318b43569570a7cb439c87083e4a477166491d5397a9fe49b498f53938676043c4468368a68b08242d885f899f308ec67c531b8622028416d45d78bae5342941d283263632043e38ceaa6371f143ee8c9ea5071f643eb87bf190947fe06a811101664a0a2aec073072601c22abc55d0aae1112254c44b299d035e25480d7013536ce42d887723fd30b60ef8dde98275684600cd3911452cde59b934503be4e4c03e938b0e121bec17d82f905de1c3c17e82cb0592130c98d954f1b9a42e425a8db30f160b546168c010ef20d3471283b118254c6e98d93291a7d4c6e01390cf08a24804994805700b237046cf813b047200b40dd931aa727077c59b938b268a1bec387939308a2433c261932900ae016409d8239272e4f941648d071aba00c416a84b513e245ca9f2c2cb06764f9468784b5006228248b953e585960b2416a833b096a30029cbd2011a7e34ec9bf8d46a547023416a812b096a4a8c9575393966e4d1423f92ff1a554e2e09f90aaa70b113c86b531b9ac20cec98d5377811a06ec9bb4b3783be0bec17c82ef05fa48e459b8d2b00fa3734137844f25ea42e486b90c5005635bc6d9954f26f308e49b05377903221549e74b37a55a2cda69cd0832cc6043a59bc44d2472077c1378d3925ea435c862802b04722cdc03e8d9f1ac234fc9b0c1bb0676009498dc08d16924c6c8e84b3785f60bbc11382cb059234546878d031a0e085419d82d5166d4d160ef82cb0592379c9948dbd00fa346c86794050062368c6b29173268a0cec4f55345a6120b546a150ab85920b3c8554d758a360b2c1678d74a63b22b4a0a51c788ee471a989c2c9059e5732984c45121ad4c0e16682c904aa07ba980c33b045d4bfe01c806aa5eb113c95ec13b00ad35d60ac812096ff) (q (ReplayFast.packedGroup 6 0x4ca43c486e100722a4c236869b0fce125a207c469081e125c5a688010ff2322a549d4612652439c3c486e11d0241f4225935d291605d4549948116992a4e49587e30ff61fe46478bcb15fe322463e8681030e3982495ccf3191633c4157887f8c162d8a320c08526521e243708e81089641f49ae94612916439c4958a930f164f9437c86f70a4219045e385f515e221fc5dd8b4d113a0abc6448607190d2eee23791f720f521fe3a586e1054a4aa443f4af1a1ce2eec02f817521ce2bc25e3c3c91f612eee151889c95e322741578aef0c0e184c6434aef9606018c5e74a939256518499490e70f121b8483e844b0e0a2a4c40082af092e11a42fa889c95db09a45788aed0cfa2bba57bc2692329227644e8af716c218045b24af78c36183c6774a938eba4ca43a58af692574ca422587890dc211b4b19489d8c42181c3098b5e810b02143a5839926521e24370889d0f161d7443f489d913a021418c874b07324ca43c486e10f6a0a14225847f0e261bd45dd84a9092e1264409846d25524ee415e80470e9a24ac41a8087032a063c5494bbba652166c3c44b398eb61e5244ec08506324ca43c487b5050a11fc1bb81850746227441a808695f73e347bd85c71f29021699487890dc2112c9ae907d29160274042878b15f61fe48f24afb8eba0e649948af78f121b8443fc59b10250b6e2378174810b43a43c486f90e261bd439787270e662bdc6058c63010a06542cd8c5c810b0c341cc87890dc21ed4142847f1776468c636859506f20e8c44d889d10fe20d416d8085039a017c59c817505462bec0318bc69777112c3f384a9092e3174236846f0f664aa49dc8301178e2beca2180631ff6315a57bc7330e4e1bd437c87890dc2112c1a38fc50fce12a424b8c3908da11bc0ca87b325524ee41808bbb15ee510c0318c311ff7151c72e4fc587321b842cd91a29f6311a42224f8d8b7e17047b94f45a16e21ca775d0e3071a59322d8c2090b620712740c595095137f6a4090349baf438c1a080950a3e4be26cec44b291614e4a3c8fb1236e41f49ae812304723c9c2868e811f6a36748da8e629b3b522c225935d1d023ed43be907d0472366c6ce8dfd298a375c7cc84031efe1afcad34e818a1a3c9c83e8239236e048c6cd8d9d219e3dfcae681bb1bb2398c6fe846f273e3e64430909e9bb3054412d96029baf522c8db813d1e4e18bc35f8513291646dc091907d219e08e47da877d067637546d9890895432a849ca909092030f1c9b992d691d336cc47448b78a364eb4241816d270114e629c900d08962404b1d90128a7322dc7fd844f1202404c29c8eeb21ae4d7492990c51f1a3d1409182390a26161c6eb90170efa14ec47388df0ae6420cafe807b20323a0423b91fc9baf22dc7fd844f0a723bac86b8f8d0b0e4d747a289012026375c6ec90cf1f8a06ec19d96710a26431411c9253024611e49cf88df0a6e12b48b793730cba4b3a45bc47f1202404c29c8eeb24563a048f8806b1e8a4a8c80288b72cc54a8e91595751d0148ae48090130a723bac03d8f8d274648ac0978f44a457116c1e08901202614e477593a31e8a144c86b845128c6405a4b9d0b712e5475631b8477259d2c1e34f8699041a17e2480c5391dd62c1c7c6890124564012583d1d51d022c1ca0e51d5920255d48024d57889a4c7a583c901200a105429c91d51dd5240629c8eeb1202522c7c6844b160e406422e83c300ae4d740918f450c62355a8f7c50d2ac65572480c9011ff61434583901908ba0f0c29c8eeb26ae43149298f450472048c318833b1b662302480d00d0a1a2c1c80c845d0a723bac20289011d0201ec7c6813f25464ba446290170d564eea480d00d0a723bac480806b027a433c7a288b71f892c1e28685391dd62c1c225845d078646dc9ae81231e8a518c9fb9016960f47bc29c8eeb1bae376480692fd1f1a01ec740847b258e4f8c0189355052224045839315027a011c7a292c1116e3fec9868fc4a5fb231429c8eeb027e4e149748ffb202e101435e93baa3df14e4775845d23de3e3409f92a387864bf28f7d2a31ff647bc45285a71f8a1084986d00d2abe59c2951c41f23df47bc74091ab0a723bac22e83c32546403403d8f8d027e4bf69749359202d4a8e29c8eeb2916422c7c6945d202d47be8f78f8d08ba0f0c29c8eeb2546112c845935d202e56147a252a3a3de3e3429c8eeb10a6240409e90ed1e8924069748900a3df14e4775813f29164c24480c06b24a63fea29cc53902fe47bc7fd925325ea048c7a285131202404c9869445095a4bf429e877d0206242c80b804b200a4ad401583c325463f1297ed1ef1ff614e497a8f45011a4bf2986d1ef083e3fea480d1ef1ff6107c29c8901201a15e48f78ffb25ea3d14046851324a6048ca2284ad0a6e4bf646f9083279d24068f78ffb0a72107448094d095e7106ca0045399f1a47bc7fd844f2b1e106ca009445202612b429c930d1e8914e6ac791ef1ff6113c20d9401202614347c6857d20da16dca2284bb097e12b49298123218a0ee411c809d1bae3764b3b8fc505ce009416a966f01c237f4a2780511d0240141098461029a076c4308867117a42dc2a9945d0a72063c3c790170ee22bcc99192fd022610f2b3bd0cf202e135c3be862f23f159be11c802505aa02ac420886903760762ac7d66f0dd2) (ReplayFast.packedGroup 6 0xc941c28341197a1bd417182c918da0ecc37e82190ed61c14450878d054a082c15681f129ba0f1c2198c8b8cde176a643cc6322d931f619283850682438c37a8c7d05c531b607c8c6c98fb436c21d843f086a375a636c325070a0b8c631c6f50681317662b8ff90d563fca62bc6c50d5a40a201dc03b00dd30ee27383fd09a91e360e0878c83ff080c0ff4c35880630d261cd15b0ad530c6081923e9817508447f95fa97df0cc411348d180a249d4468956497a3040c01b9228977746dc83e81230472578c29f4b3b880e4d0a58dc69304f52c0631f844495ff1dd48e94af7896a4faa577d34f2cc24922554c2392491016e11c86450246016a551c86f26b20974009934c952b079ca5941ff83fe008a447c1bb06764e4c1b4828b253e223a3b2c7650f552a4e317947092431b6c248489787824c2a2a9c2010501125e24b890b1cf5125e35e8037277623144528419255e4524717442788f642b20edc10324be089410e81db02c60574a8395c51261076e08195e7036a44f402541d383b600140e941478b36225a020c0410efa051a16dc42128a1051ea45932908964d7483e823900ae048c0208a9328c22a540a3877905b63db20a3d32908964d7402b81230082522c83e82391526518454a8147084e125c2a9491795f241fc11748eb8c624c9224bc1bb067608e422587790a262aa4086885910aa42bc4588921045e08d447582590c5612542018497154650542f3869d20b63a0482a4497892e01d45dd907b01b215640bb9055122e415a554c14500722a8a2a9c2390a26154c0a181450ef22a8c03a8929054e4114740903e95473a8457f8ea88aa7109c19d810d10b242bc490844b0ef223ac24a8553082a40fa475c6e10db2416a2a9c44b0aa3163c24b4427a8c23f943bc8aff1fd9051e994844b26ba015c0918041291641f411c8a9328c22a54876885521922a8ca30844b028e3f5c3bc88970b363fb20a3d0ed10a623b484188df10b242bc28a81470676112c0dd8921045e08d421386330c6a1de43bd857d252e15442a98741093e4f5c16d893b1c4623aa551c77905b63fb42d38dfc952b08e4234846f08d611b454a800f03763ccc7f58e6f1fae55dc7f24a9588de11ac5518aa9152a05147504aa99eca05347264aa388d211bc236845315463d5c7b58e4d0c622bda551c46f08d611b419d8a951fca415475092432436492254ac33b08da114c87688592106214c85788df11da4fbcb0992970afa416c2568551098a03f42cd960c95275184225877d1ef63c8c0dd87791f6a1b847408fad05b6114c236846f08d23ecc72f8f9f0c6200b4134815124ed0b6e370963284e71084a6c408584d24612020c44b29165184994907d26ba021413980410b1e00e4a408aa315f5010602091e4815b02b40c38181155102b658a8191152901060208a9304e60b6c225935d26525184a40810b0b820cec795404184e616dc042907d0896015c9ae932928c2522c8719163070a534457d85b3015a2bbc1a2870521c60bfc0e28eeb008e0104a868494952709cc994946129162a4ca408afa952709cc042907d152631ac30b8b3b055e313c0c78195153e317c27c8c6b0c2a314a549c2b30562313c59d819518be123c30e8c5284e70214225935d265251841398b1b16022a4a5a0c6f521c92a4e63290e322c60e145494b1b84e60b6c042844b20fa4d74994948128c20ef419d8f4d1e5618bc7ec8f4b163633d474086bb1ea12c6e37082b31ea20e7c6464b0598760d1c641470b8e161c142904273a65251841398b01a9020ef257fc6e11d0129d631781bb0cae472c11a4273810a112c02b812326ba4ca4a458a7504e52bc6b0d8904881f0cec79142dba9165184994840f09520f3c1de83c1010a112c02b812326ba09ce83e82db16362bc457f8c6504e62fbc03194b108de01d257fca772322438c1a2838d0eda2fbc2228bbb00c6114c2358e5d2b7638fa578cf23067631948c890e3068a0e343b68bef1776018c72f44a9879e2bea16dc44b26ba41f4a4584a905b62bbe158947c8953112c9ae948b0b1e00e40ba42db8896125c25482da881f2bbc042844b26ba41f4a45947d055e00e421080fd2c7605d42078c7495df0214225935d20fa522c201940100722a8e0ba947d01fa0abc2d94a93991a061458d492b805258aa47ac6f50e0a178a320cbf900c62c922d9c40f154516be01081c50e161c142d99512881f06140c78a9484e70a8ca3e408588964d7483e932928c2522c3c486e11d020214320827300be05d48e487890dc2439c20785af11ea125c23684690bea24ac15787fb20d233c2495cb0100c62f3247ac8010ff22a4a2d7c5e70f124724873840f0dc216bc15787fb11ea24aa2d7d0e700be05d43c486e115de17fc2d74a9397a2018c58245af9796018c57f440f8dc20a9415185af081e2bc46448605168116be23684970ff2325c5a186171915103e9ef840f192109ce99491c90c8202143c486e1089641f4a3085af054a0a8c8738a93181609cc9ef840f967e185c64342738dc211b4139826d092e103c2fc87f91925302e3c486e121ce2a4c578c60b0bfe2cf2549d1c90f12325c6448b410ff2125c23693df0c0a32422d7c641010a4ca48e487890dc2112ca3090e700722a4c20785af2a5e17d22d7c6e110021f9c15e9141217e16bcb1b4a938896))) (q (ReplayFast.packedGroup 6 0x59a41dd8079074234ac8d0803127b2288c514860114492d4e70391b702460bec17c82ef05fa522cac3954f1ade0ed4a924b1396421a94589846d0daa112c5a98421092616745ab8b7b884241f438686fb29a248342ee81e92ce92d5e37d870d0bb60a145b58b7b00f22d5c69a4b7b96ae366a5b5cd1b00f235f25a9c6d5258e1bec38692390bb646dc17782852ade1c0c17e82f9059e00c48d093d904b2235417d92010bf21c243c1953b16d635f45a98df096d716fc9138a6d16ab18345394b538eea0e845154b13a4022dac589807d16a64bfc91c940525ba376c6b28de30c5e0f0c22a840918812d4e900870d0df61c3c68f845508122d4c2ed938b1a36340c26185bf096a29146519173008a565c5aa82151a1d2d4e9008d1f07864bd45b98bbb1a0d2c4e9008df507862d4c5898d2308c22dec97a8b731ad62eee2db8b9f8a264dc25bdcddf2ae6489a5b5c1df1b0e01e46918b53a5fe48e46ef4b2196422d4c36c86fb0e1a42e42ee8e07217248043528b7b26f618bc5b5938b0b7e55cc0ef912b005236aa5bdc62f24022dcc5b585bf2ae62d9489580291a752dce20f906c96d7377c6d18df11bb61154204858502492d962df925896a72c84352870d0df614e46e686eb08da2d4c6de85db16af16fc5ab4b5d87861184b084b578e121bec17c82ef05960b243bb83b50f0a323461f834718c92d4e6e683e929a210742bb85b7288a12b4591c77717752c8690086a50dae1b546e68dc11b8a0f0c22a81df1642494c97a81232b923582590c1df1b9a36f49c585bf1a7e18bc92c4b1da5fe48e46de4b1988da3d62589c25b1a451c1e1e1865511fe535c4438dc90a2635d46b045698ad20e5c06d833f0e0e13521bfc37f0192209a480c5d312012c362c285891f212bf634e87ac95cb00d40264ae38ade3e1a570c76f23252b762358494959b0bfc10e83ba92eb0f1c219866f0bc5246e3b7923c8a8f08842a3452f80d63fda0e0c52f038123be0358dbf1bc201fc6bf467182a257a22a3d2030099125e21984410ce10c9622683e483c706ac40483ba83832b5c566852d159d010e19281c100860bfc08183b2823b15241c194a6822f25d401140b992da008a057c439290901be34093d68087070402181030771010e07e832500de0b245b2830322ee026405793ab05c61bdc396873700ae10cc021805503ce013401b8c6c8087010c01181e300a9026605a814080df2d941c48b6b11de070408b80b900de10d408e8121280e45b405a86f70e5a1cdc9d5916f0862005c03b81a507720264225845100a64b34023849715ca202c631810b1236151c7c4807b2011246e56e8ea0892f112c8b783b908622b944058c6309fe1a9448d8afd092e2b8c03d90071fe63b8c3be856f15c12b8e56f877d15c5125e73c8e750816125a57ec24b0a8e2bf403f8adf0af21df45cf4afd9d32396c573c62f22f5151e03c854715bd2b9640493c9228221fa037cb6507120dc45b588ef0382045c037805695c715bc75f8f8115c312d46654add9cbe38e4a728e9a8adf15f42bc8f848a8f08f412d8ae716f615245b9431d83ce0162037c0b5275645b439b872d034a0ee4037880909f201640f38b4680df02d49d587b522da1cdc39686f70e261be4a0380b91016433c02c81e7191e010c210841909ce01bc37385f90ade19d418e8add0a8e2b94591860516392b766758b5d0c36337a2a3c18715be151c2bc91ed19ad0c7657e893d124e236456e831d030e152456fcfa51f0e01f472e431d863a2b8c58c431d8e9a0c7456f860115c12b765908b0d1626186c56e4b2196421d3418e8b5301d62d5a590ccd301d63322571cae30c0a2c8257ed3cd0f2a1e643ad8afd18be151c62c4c8f89fe54640268121006e146c48d4c6d8bf22d7a43fc87f18d914ce22886688a6304d40978f228a5f14cc2978531199914ce663853319b9239663e88e500fa04dc0978eb098fb04dc0978eb698c710c421a857096cb0c940e08b6496d70704192838716cb0ecc63190ca96c709e4979827a84170e1c10590ca815f0c940578b6281d715340754b4b92624bba2efd61907f611cc2ef489d8e861d1440541c1913a07043968c7c8c472dac5a586230c1a18945b241c183821cdc1928c8e99271dbc3884c878cc2176a0e0c89d038202d494348ef8e8a0e2c86541c199620acc44e88ef2406423419282e30de632c4159889d19260b24a5681c12196434c1c58421190d32c664988ef113a093c15c4c9391de0ab4658876b0e6e45b46494cb1870e1d1c10690ca99274a1c44e4b6b9696188c67b861116d5323e07e82e298c71bcc07c82e291df088444e487f91de318c65c8613196d1e362db887f0f19321e20c9345265201643718431086e1a8a63ed16d250d2d9e0e094ac96bf2d7c9e04b6385c61be404d4b5f96be180c30e861916cd2d7e5af860d0c222d8a5afcb5f0c4a33c2636cc6d18fa33bc30f8cf098fb18343048cf298db32c46568607195d318e30a861919ed227607e93aa8233585408c487f8c36184c4d8478d93662a0c30b8a72822f0c941c2811718c643d23b5c89d20d233cc43f8cf0822f0e1419282c906821bf48cf8c8f064a0e141a08cbd18da0ecc6438c7d21c6045c37a82e329820b2437e82190ed61c14978942f0f1a5374108843919261a7c2fa4c9385661b5c93d81f0991f) (q (ReplayFast.packedGroup 6 0x6ec11c862f0e0e4d5c6a58b730efa009416a85b71a891c1e6c395851ad5177628984550786518c59b42cd88aa0f0c59b95c91ab909ae1668b370c861c3437d826a859b2c4c0ef426fa40221f46e28b370bba367c6e086bd08122bb46de82cd0b6e09ba166cdc1163a17746cf82cd05922cac383823903dd2c7643e8dc50c5e2cda383c87d1b8a2cdc35e8643163a345422d870703bd2cae2ee8d9f10fa371459b8dc10d7a10245768dbd078e2cac0f485dd1b3e21f46e28b370d7a102457690c51b792cae27f82cd05920b3c0fa8caf008a0772576c64309fe1c3437d83cf0b7e176cacb8a71195e01148b9487d89fe1c3438482fb05f20bf443e8d7924022bbc235846f08da37240bd8d151ba61ecc14085fd029a2bb2577c44b09fe590243ec59d09fe47922eed2011656374c2ee82391b822cf46de887d1b8a354c59b487d967a2cac2ee8239038e2bbc2378b2d084221f2577cb3d1b7a2cac6e98dc10bba08e468a802d15dd2cf65958dd31b82117c2ee823909fe0b2c16792391a2a00b459e8447083a1254b04846b1b9206ec475814302a204846b04b3d9b820f0c5958dd30bba08e46e281df166e4bd45b98d610b6e302a43ec4ff0e1a1bec17d82ef044e178443e8b46965713fc5958dc508da2cd62259640965717740e38b370c86095a593cc9d29e2328243ec6fb05de4ef446a45dda0fa21f46e685c1038e1bec38685dd09fe371435e8243174921f63218b3720fa371227fc87d164e091427f4b2789fe08e483e8e0690fb2c9c43e8643166e2cd2593c24109fd21f68d884fe8dbf1bec38685dd1c0e08e4384870f03be4314a1486df2716130c3c582430f5b34ec3be8703896a333236fc24d1b4513fe27f8039164e41f4593870309fe461ca3b82ef0df61b8446a82f90e121eb436f887d054e0acc5958d2b1c4a37ec2f68269179a2fdc3e18bf2965713fc5938703230e51dc37d86df10fa1c3459e8b3f0bba53441348b2a967f42e427f4b3d89fe0ac41538b270e06461c37086df21721c3437d85dd29a250a417786fb11aa2cbc5f6860f17d12c9e593887d09fe1a946918467240242e46fa8dab0a8709a42a14b35a19e36aa593c4ff10fa42e4590d201166e190c38686fb0bba2dcc59b847f285257ec47f8903115a432459589e51bb655cc8598da693cb00b4a65487d89fe1c0c38686fb05960b2443e8e0d166e190c4f290b9056a0ac46dc85dd0b822e245c08347171d2796381887d1c1a2cdc27f86a5217236e49008dff0efa27946f684052b4d279661881de90fb13fc38186fb05de1b7c37088d510fa42e48c3870d0df61774590487da35213fe381887d05f213fc17d827b234113fe3818b3d0e0627945938d1509fe0bec17c828110fa1a946e98dcd0c5a461ca3b8dc1167e46143438b310c3a24348ae8652964f279468a87031ba6119c27f887d0d4a461c59e8b271b3e2d6c331963e964f374c87d9477167d279617d82f90e060a0443e86fb05de0bf45a98b7f13ca2cd470f86db11aa10845934b358e0613fc5a98b7f05f60be414082ef05960b2459a85ed16622f145db829b179a0ed43ff835317e92cd64f2887d16a651dc27f82f90e061c246fd86db26061eb47008da71a422cd24f2c70310fa13fc5a9947716ae2dfc17d82f90502190c3728b4308ce112c5af89e500f236024f2c6430e121bec95e878b1ad21df428989e52acd2d7e2f691851662189414d8bf3100a2f325a1c64305f60be41408b5f05f20bbcacb8c310766365c1cd8b4296bf190c38686fb0bba36e410a85c1165d2d5e43e8b5328ee13fc17d82f90e060a0468f8b7f0e0634cc2f68b3116ea08546878b5b0b6e198c6958687121a45748494b538e06461a5a1c7090df60b2c1648bb1177e0d4c3c58bd2967f374c2f68dc0967b2dfc6e982691a292c9e5938b3d16e22f6c331860117a92cf6301860d16f2198c5f64b2797ae2dd45f986630c322fa227fc2ef09fe0bec59344ff90fa108443e82ef05f6089c27f8b3383d241f227fc70310fa0bbc17d918728ee1b9417c828105fa534459684ff100a2ccc70f8ded1bfe16fc2038c6f051e2f52599c2cb05922ccc68d8ddb04be17b45e68bc5068e2eda599c2cb05922ccc6fd8d1f0b7e097c5e58bc3068e2ed2599c4070bda2f5c1478c70965b374c6de8dcd1b52370227fd4d105f60be414082ef05fa13fc70f8ded1bfe16fc2038b7f17a913fe27f8d2b1657346c6d48d1e89ff01e427f8b6b165636a46c044ff8df61c3c17e948b28fe168426a84c309fd2cae17d82f905de0bf469580792cd121f6381887d05f60bbc3738b27a19e089a43ecb2b164e1c0c43e86e696571c0c5954b278e062c9c595cb2b1b892c9e3818b2716572cdc32186e6964f1c0c37387031c1a1c0c17d82f905960b2412e827b16562cb4593866506a62cca59ac7030d4a0bec17c825d214209ec5938b352176199443c8b330f7a0a82383c77d0e0d09be137906d008a2d6a43ec643166e0b341648213042a36ac43e81ee964310845af4b13844230c2381c70d0df60bec17c82ef240217e438186432652114436886cf219e2cdc02c88d5076a089c6d58dc51c22198c1ce821516862cf43008b3e8e072c845898e0708da1b543818b7b07d11c0e71282ef0df623549008dfb1c0e0a1438682fb0bf20be438182fd059e176c6f3840716a6) (ReplayFast.packedGroup 6 0x76478c90cf16f3229c78b4b758892429224ac2771e3e108424a4b5f9e460ff478d82771e3e076478c922704b2096c8d08e3e892b0ff413b8f1f092a2176a278846892b09dc78f83fd10ba0ef42248b5f08d21254331907c96bf0ff442e83bd04ee3c7c8458f1d16be38fc230885d1e2e076478c8f2516d71acc5a14b5f9e3a09dc78f83fd10ba0ef4224846f092a422c3318f2524f6421a42ec3fd10ba211c1fe8f1b04ee3c7c0ec8f191ab63564a628e3f219e3c8c591c25b244d217613b8f1f21d641f21fec2771e3e106c42e86a5288a12b483685b707fa3c7413b8f1f1ab63564a62907d1c7e198c7918b5f1e2e2dac792846d0daa0fa4793857716452dae23081d916863c625afd06d04ee3c7c83e91b7288a111c0f4805121aa050242ed06d07fa3c7413b8f1f03b23c646ad8d59298a531c71f8f2524f609f435985ed04be2fc22f9c2f105010ff613b944f1e3d00fe01f85f307f9124613b8f1f03b23c6435286c90922166c793427783b23c6442e8f1b00fa38fc9ff8f1d08aa09dc78b86cb1ab635645a1966b1e492d4e8fa848a968717b412e90fa90bb076478c82771e2e149610a840b2a5909de86785251e36113c1e381d91e321b2c6ad8d591e4601f402b80591c7e00c49ff8f1d081221748b788251e4a4b1c9f1829123fe09dc0a081dd262920962f6825d104921760ec8f1900fa38fc01881e91b6914960ec8f1908fe557c2924647880a116435c80290782428467c8871215e432446583d50a46122a322c50d0c8e1dd42bd93a51209149603e8e3e83b3076478f8b530a4a102ca748f1a8a4b2d4c7568b431e2e076478f93291e46170435e8525218a08e40dd862f10ba0552292c1d91e3e00e471f93291e461af45a18f170b822d4c756845b1e360f04ad088ab114643242b988c709162d7c11c805502461914292888696bf076478f93291e462d0c78b8f1b16a63ab401295fe96a72d4c9bd8f1a96a72d4c5a18f1703b23c7c9948f2316b71af4ae74b578efa569a5a9c0fd03b23c7c20584091e364a0478e4b47806e10648464b43a50e2d0c0a04099a40607dc04c917e9687430421b843126323c6c0ec8f1f26523c8c12782211ab6356407e8d9522fe3c7435e8019006a480c59f862f048a0b7488188ff29ae36a492d8f211e4a1ea413886a2967f18bc1229196967b433c78b41d9884200e471f94611e2e4ca479180410896536483e8ead1e4a08e401281bb249221c416a886503b216dc2e583e11e352cb688a944691071c6407588830e992cae19688d496431514a548af5099922d61c995929097127c05084b8893b4c6c88293c2881b211442590ef116a132c206849d079e130a58ec54d070603aca538af591b624fa576c72d292d24ae0899162864f1cb419382e481bb0374a1840e78196039a43fc0cb093e0284265910701cd1eb63b291250cdd1c3e2db821e8e0f08f49e947038c62117c46046df8c5a119c46045dd848a0bf60dd85cb0c5e42cc49590a911560d4c54941198bba0bf408c826f007242e499492011c0e1b7c11c95731642348c6d5826921691b7e08c867505f61c3490085fd0bba09bc9948e0710fa1bec85c85e305f200e414182fd09fe016415c9175008a50a4ab98caf195a19fc5ea45dd8842046433a84ff230e1c3437d887d15ea178417785dd11aa21fa2eec4ff28a10bf617e826f007221f468d81190cea1c3437d82fb05f20b2485c93290082178c6d18de71a860a0c16a826928522ed217ec11910fa09bc27f87090df60b246168ddf166e1aac32190b92716368c6a1877d0f160b3e16a8c468233046443e86df059e30b46ba8d651bbe48042ee8dda823309bc08c82cf2652381a167c6df059b13fc16641198dbe13fc08c82cd884258d208cc64307821b7c137803910fa1c3437d82cd03be348c58990b908c2178c6d585cb0e0e077c32187090df60be438782fd05960b3c08c878b027a1df46a584c30e050b366ba826f007242e4900938b059a348c5898dab1ad62d746a542cd8df621f438784c30e1a190c2f19573059a351c6d392a11ad10b361668d370bbb04bc2ee42cd8f5a0b340978d5c8f5b12d416485cb05aa30aa36fcaed163a09bc01c887d265248049c58e070dbe377c68d8de31bb6350c22d83c30af2143409b877d0c5e469236fc70904de1bec994878b10fa1c3457a85e31c0e4e2c16486df1a9636ac16a85cb0efa30fa36fc26f2652381c38486fb0f1621f49c5870f09861c3457a85e3240255cca1486df0f5a42cc45588691656115c2bc81249657499c6a74b1d89fe585c5764b13a40237d257ac87d04de481c110959695db09bc5768d8704e6365a576c26f03be21f45768de31c06386485c932920fa0104a6c8daf1c2a08e46a784030b965022576c2fd04de00e417c817b03be21f438687090df60b2c1648aed029a2c4c58e90b92652178c6d58e070b961e2c57a4b1d89fe0b2c16784212c1204848db804102812c4e43e826f1bda09cc6164aed84de00e469182731a6521f6135826e8b2f165ca67426b84d613fc17c82fd05960b3c227887d0082015c576859d083650040a084952c1211bc0bd812095db13fc20d849890fb113c38486fb05960b2443e92ad2172435c02b8e070f1636ac6a5813b0efa0b546b5833b181921f601c92011bea0f0c69190b9265211846d590c51c0e)))) (q (q (ReplayFast.packedGroup 6 0x204a314c44d07bd16d69a285f9079a008a280c5892c9512f612b907c887700a45ba440d8a263cfa155c407114d055e081859d08422f7c02881572186126427f8bd117ea1be20abc59d0842040c0288629175a2fb4afb8157044e00d402541578c5220741558421020601442ce8bad0932141c5f695f7282610ec2068805036e53b436a90bf0fee1404395915b028613fc24d961d17be54ecaca8be902ae1dbc45985b50e2212f409184990d4a0b8c0fa844b187d22ce21081031666014240ec42102061674028849917da57dc28387f722b62eb428084ff093610ec93a8bdf078e534496084bb03fe467c1138be912350aae210810300a216743148bad0932141c5f694ed0daa42fc36d88050fee13fc24d961d17be0aac37c85b517d20ef40f481eb23622df2206c46b18710aae2ce84210932040c028862929da2fb436a90bf0db61ed428388050fee1404395915b175a13fc24d843b17be0aac0bf847f0df22fa40b1876f0e224a6c25e85db05c620744598a99068e0c3462c8c6718a62a7ca5e83eb0196103254ccc8d18ea180c64a48b3983a30346218bbd18662a7418b82c30e7e07f4147914a903b2074459834d182e30443018c189167300c5ff8bfd180a2a646078c0707d6032c590481d86a60d746288c4b189a2efc62486830a8a415237cd19f009518a62ce842101b618a437c8b968c53112c2ce8421093230ac36d86d52bee2fdc26d8805185a310408181b70e9613140a186a500a2084c93a953b028e124c21c907d04ae07a40f381dd29a2030409d802b021618a47ab8efd20860234a3790008c53101c61d88b3103a18a42f68f6b235a3c42620d48b020616740db813b0246050c2ce842109321a94a9d907d289e112c9068c3f8472124c2298c3f18820f0c6368f391e963d3c3be850d2acd31b63178da90b7e496475d4c419d6a3d1c3178b64987f30fc3178c41203a3a0c7f88c658a2a46d2620d21f24ad30fe1e195c89877509420383ee985b1084a3f4bf78842167406d810317ed30ae06d859d0842040c028875517ef14242528b97a886112c2494b9397262e5a5fac59d08760bfc17c8303060206d48e6838b17da2fd437c84a52cb92fd626a94430ae12fb628091590a0d2fa61c2838f28c92f7e3a495c4887710eca264bdb8a2604bc12695e30a7522d610088b497b3338c67287cf18fd2f5e20c85f127e52f5610a967c87f31d243a383f8979b33ac67687cf19092ebe17a82f102f52eb619783310a0d2e4e5d68b950f6e2e4a5d6c7c30f7a2eaa5cbcbaf172e1f3c5d64bc3a6e647524decbc31cbe10cc5e689bd00b12f365e18e5f1caa092c5dd83b9088210fc1e68439003e0f245ea83b305fe0e141c4838702422f34a588e6104ba27425eacbc31cbe2eec1e38e570792396422083cd08720bcc1788279179a36a47304bcd8bf21a743f986a2979710cc21c96409787567412a8e5304a62f0c72a83c7114e395a5ddcbc3078e395c5dd8e531796177472f4bcb97964ca472a4bcb878e395c3698bcb17862eec729802907ae0a6c45588692b3d2f2e1e38e571776171c7294bc5803601325ddc6d32b3a2f0c12a8e5f049e39541e38e57051e489a5dbc5ed13bd2dc62038b708da70f1c72b83c91cb2101c3698e5f2b3a26f472a83c71cae0f2472c83cd176e1a945e28a23077a176c0f48bcb0e5e1ca44d18bbb145242f45b886d50c1e23fc0008891251d2f163698e5f078e16fc72b4bb78da6397c35f8a26937b0f1c72b8bc3176d1b4e5e289bd0da608f472a46d3978a110421986d3261e2eea369cd0d1a161dfc7318bc517961b4c51386c720fa396a5e5c3c91cb20f345e54bc5978a094c72a4bc5978a34346858665144e1dfc3648e628eff1dfc3c09192978b2eec1e38e57079239645e28e53179a08e4129937f1ca92f365dd8441086619bc4de86dd048e39525e2c3c91cb210cc12a93bf1b4a2f147304bcb9cc217d45e2c5ed14492eee7318779078e395c5dd959d17862edc1298e5e97870f1c72b83c9080e39625ddce631caa0ee41ce8a2a976f08e412782fd1ca52e9645490b7115615cc09b877d0a7a2e3e2168650971314343ba92e497031ccc1714b7b811a144c25a92af114622a4841883f216e4ff25bcc00325312dd62e3939096e318bc11f9138816b02d49d540d381a630ea5afcebf241a12d47c04b3d8a1a118c9d340818816020242ec50d2c49211e2bc850d273117463ba95e315fd151e20f81db8b26076a290d5af11bd145e20f9134892b08842a3909500a207bc39b916c87bb12b41ee449184720a148628f95092256ac72f449180fa41f47d3446980fa397a20ac46b0a2e11121fec55d04f509de83685d12889076613b81d91e3208fc11d8b3d1e4509de13b8f1f07fa21745af82771e3e125420a8f2516ea2dec1fe8f1b03b23c6412a8b78882b211c71f84151e3a11845bd81d91e321acc19a85ed1166244caa4441584ee3c7c2248415280209dc78f8469082a4ef4793844909220f245bd88471c7e076478c8f210a423c9412f879117022e245b88bdf0cb61eac3b384449713211c0ec827c97032f64a558cc08a4309dc78f8469082a4ef422483c9092a1b4431b8669244a1d7c29086f90f0d2dee13b8f1f07fa2172423c3fd04ee3c7c2378b7b0806211ca1f803d2462242c2698b7f8aba05da5bdc3fd1e36) (q (ReplayFast.packedGroup 6 0x7c46a38295135a18044d9910b21fe267c196835913450a561e386050c1e29cc88590ff13ee0cb40e48a23052a3ee26a3c9c50c0a266a6a2c0a11da1019e05080669a87198cace4d3f947628f43db8a3e9a7741f43744d37878e0f247fc85ed1fe134ae31287cd146e2984690c4f9009119ce1e683c7004219cc39485e09a3f13f40244d158c0228ea687c3c9079a17d41e38ddd1bde17b43578a7a9a0f00848858d5503dd340e3038a8c98b331645418a7b19ef183c4d8463988660f341e383cb2a22178431c4cf1888210cc87f88d50e5219a2676c2ef0df62352675c75d2231337e53f8a7d0f9e289266bca8b0c1e26d2669d31122fd333650d8a3b0f9e28f265cccb9150e2a0c3e78a26999733245338a690f962992664ccc9150e1f5c5454cc98fa21f345414cc199821f1c3ec8a8c998b33143e387d3151d331654487bd150d330651687bf145132e665c8a2b0f9628a265cc7d90fa62a2a65bc7d914cd32d665a87cb0fa625e40d48a28996b25f454581a90fb228aa656c66d0eba173a555c85310de2aaa553c329154d329e00d804a89c710fc21c84e30ae131661e683c7194e26bc30b862114da316453e4ca7879a0f1c303860b0bfe26cc62c89ac98e3181c30589b298db18844d74c598e5209425e5c2050bf90bf65e58c6d194e41441e4903d18e210cc02c823918b243047f1840705f931665e58c6d194e31647d58c710a7201ac03c8e9e994f31b45e58e111c2631647d58c710866006c21c80572652325429c839b00f23a7c038807328a624ac2018a05240a4d74a8b8f092686413264ad32907712f2e83e8c7118b2325429c83b9196a0954653839b079a0f245e586d10cc617d45118a250b8e3f6c2f68fee994f41f465a825518b232541dc853918e20f341e38f7f195a0b5465386630bc21cdc4fd829f13d932d664a853920fa08e46388c59079232d47d18fb5195a18bc0138407227132d662c8c95077214e421983cd003610e41e4839b0842012c0268493143613ec8a08a290c1a2892658c9ed06a62812656cd9d1d99329e04e82150b8e329cad189ac992b41f411c8c7108820f341e3843907920104a309329077a32b415191412b460ac434e8cb1194e32547ed4cb19e263c046d48f14995b006c8f14cab94e226b43108a72994f0b542e389f698e331b41e3801b205646dc83e8c710a720104a3093291dee3f441de903505aa17044fb80b52b460122638c3c718b23e6463880791d1931c663683c7205637cc6f8940c98db31c429c932918e214e462c8433078e0f2402c90c1047232946538c6d1f6a0bf47bf4ca780f600e47548e971ce6101417e4ca59f3201ec01c8e8c9947110421c8ca18e8e0c0c183874504f21a8a638c07f18e231641e38f9918da433c647c8a71efd31c6142847f18b20f1c03f8f9900d601f44de4c6d98b20f1c1e48fa3080a3e62633c00f03a1316662c8c6d0a7210cc1e390c11fa20f241e38c59204631b429c80391d1a00b40ab902b08aa10cc1df90d726524af477b9035103e3d4262ccc6d0a72110421983cd003610e41e48c7121ae016402b90c1265208e409d91130072323c8a082a30562319c34e802d192a4a4462c8f14992b3fb46d48fee911f0a8c34e410f867606ec447829b051e07440878860991f10cc1e383c920464af486b8f5b18a63c0263bc54109a931c600d929498df52fc18f80cb222d31b60ab8433078e006c21c83c918da40ac81186cb081201f495e805721ae3a347a881231dee01c49d0808d028640c48e7943d277531b60ab83c90036444c2198c6f0426102c03e815708664af486b8c672abe54b46364c6fa07a4af402b90d7080e3d8c091962d1e1131b621992bd00ae435c79b81232c5a3b72633ce3d18a6394262ccc531edd31562df8ba498a704acb164c518e5e176a580c4790a322c02480c44d12013136065831f22461d32624c6c10d6a40522d5c4370b5523de47b80e2988305649ed4c3f8b0a592a61dc26915f10fde1fb85f4987300b49a74c338a1a15eca254c2d88ae58a2615c4572cd930a63638538984f2074881869898474fd42634c119ff2096c7454c0f85fe17e46e84c0d984e181c6114c07886e19742d583bc966352540604b2f9662440c59742518bc209442ed4c03855e01422fbc2ff0f4617da5ffc037041e17e25fed44520da12b42db95e30a792fde5fb8225043a467c6dd4bf7883e539a5fac3c111812fb68a994988fef19943fb878897d3117c8d948b5865e22d23c2c75d0e4e1f8c3c24bbf8ffe0c8415695c697371d8c3c54b519f4e3e445918e5a89731ca42ed40e793ce1f3c4f14067893e039c03384b8961706440744acb8e2a1f343a64aa7870e0aa41dd4a9f8ff62caa1b3c8050ea90d960c380631cb50d0e06593c2819f1ca465a872d18521cac6528727198a1bd43a7875117d22a9c5df8c7706ca0d4c1b38b9b18aa2b2c1c28343076e2a7c585817f16a2033c0e6849c977f1cb46148727177d2fa63958ca50e4e331427d852d19552efe1ae8cc4819f03240678aa709d2329a5dec66720dd2e5e0c780e296eb1164aad4b3381961272590c28f06ea0e8a54fc329055e0ed254ec1a523b92a6619482af0765246e1c382a50765236e20f804e85db1d0417688db09990dfe39f81fd06fd22ce19083b4903b1a64106869e8df31e8436b927d09ca) (ReplayFast.packedGroup 6 0x2a1c547875522820ac437a872b14fe57044f38d9b09fa2b326cdca4d14020f1c00f8963018202841478ede9b2f1ca42f14d8180ce1e225ddc18500c62eea6beca8315121edc5434d79803601226bac44108720e1cb214d6f942a1f2c50b49c58c9227126b5c43300ad35a6219805905660ee26a1c0c9093934ee2af87ae8b1f10cc2c78d3b05660162196c3cd07920cb269dc0670b1e34ec00d8d432422571a6a9c2fd0866015c8a787890f99350e1e683c9061e17e42c780670dca34ec220801b08721a8c1c59211076934ee1e683c9228202bc15a86e48b1f10cc6a1858f1a1f0abc02c458f85fa019c1e38d3b1a1e350c00d86bb0d5e40cc2c78d531acb50bc0244d5388664ec26a7c72f1955350e03383c72a4234ee03382fd0f121de45434d2b8e522caa687c6bb0d8e409a67bc9b5147a187453b464f94e2193c5434cab8f1a32aa3e6ccf70f9a29ac3db8a688f9b1f043e68a8e99ef2a2c54687bb14cd33c639884c28d230f341e4869120d533b619d8f48937726ec0e481cb13ed33ae6758a8f0f9229a2675c7d50f7a29aa656c7d50fb62a2a336c66d15161f6c5344c6d951a1ef45454c11982209a412e8e74981f274c14f89e08ea3018c73a4721873a0e7c7c0466d8f9e1f545334497872a4b9a14aca3722822692033c29500ce1994ace432d8d1e17d2187c2f3218d08a61e683c9150245044db40cf879a0f2451291411345019e14a83c9079a4ca41148067019e0c3c2fa868f0bf2084c17e849715162a343de832d1451125e1e483cd265208a414a8067019e0c3c2fa85f905fe0bcc3478747042613fc17e86251a7e0cb424b84f924b5125ea5c8bcd151e1f54516432d85fe0bcc00d911307750c3e10982fd003629f46958a7e819f019c14a822905fa033c53e8cdf14fe26bc3db91291501033e1e683c9019e17d2144c3cd079229b48a089ac819f0f341e491410d1e26cc4da87b7136d019e14a932905fa0f341e480670bea45042fc93e10d1e443417982ff21fe2354067828907760f341e491410036444a144ca2b1346288c516861d0f76286c27b8a20819f442c01081f305fa0f1c18780cf14ee279c1448fb9039a2802067c2fd0faa1ef45358a7909ee1874067430f936a1ef44db4067a2160a5411489f900ce199439389c7153e0d645124067a21608a44fc82fd14fe1c841878a810f76298427d84ed09c22574523806714a90c3e1148a7f26520c3c8b08a24861f442c1ae89f8852b08a499482fd08820f341e38439079219b414a86c90d5e36f47fc830f19e20bcc19687510bf2464c34c8a250eba1f4c53f430f85fa0a5411483cd0792125c65c8cc119d6173c8a0878d061e288a2e7ca7d0c2629b224bd329078e0bf414a86c90d5e3fe42c78229079a0f2424b82f3065217e46368a7c8b1f11041e684390792303a24bd32907690a561149329079a0f2453d91410bf20bcc17f8cf10f1a0c3c1da8a2684530a542e7858f092e0bf414a85cf0b1e18e42f39329088210e411486c90c0e34dc5148dd118e30ca41da4afd83d2089a114c2fd052a19b42e7858f0c72179c9948643078e29c45418a270c1a0ca451c8afd04522cdc2108dde95fb0bf42208433078e10e43378a8703d21edca84822715120bfc1008afc8cdb110421c942b1a1d08a633389c90e5e464ca49876313c208a4509463998e233dc541458f99e2163c1968a270c16268a2e7c29505fa173c3a1910b19da33c42c787510c7219b4656860b0fa626b433389b4995b19b453889b10cce18445438a390faa13dc532466d8bfe18144d845cf852a0c3c24bc6010bfe2a0a187c39926520bf418784968b1f0cc46784497878e0f2c5418cb914e61b2466086671b7a36fc656430f8732190c17e83c707961d2c3ec87db0f8632e45388a651512199c3a2875d0cda173c17c8b371bbe163c19f429585fa008427f8d43052a0c3c6a9849703ea44bc3998d3b1aba353c30087c314f235863a2875d2325353e6a182951aa6125c8978d3b1aba353c17e4d5d945218045114d3b9aa60a542f39329015e34ea6a9c255061d3456566835d13dd02bea499129015d2b3653b860314790c3e14a8d43061e0bf456686011a2a28a46a7c43300b2199454587bd151a4bc41a68a149a2b4ca45aa4acda6520bf45398acd14462d561949126959b10cc3e78a770cca01622b4c56916aa28d22b4c6031a290c3e99482951a860bf41988227061e1b440ab84211a6e2b342b483a11446180c50d4569878e0f247c785ed1f2d0c3e198822705fe4f743aa872b0dea1c4c917910b0bce0bf400d8439003e0f2437480af067e354c6ac8d5d13ee3584598895b061e353c2b480769ac30f1c08184fb161a297a6aec3c70c0627bc6ae8953020613ec5868a329abb007c0708b3127c6353a6acca2f0c0629126a9c7550e5610cc88582fd087e0f1c00d8439003e011c27b84e500e62cc42b68d531ab2353c5218a4d0faa2c3450e8d5b8336015a6acc433078e28044fa87d5161a015c0cd89ec9aa710cc1e3896312b21f545868057033625426a7c3c701423bbc76f8d4780fa38c2187c9f7148a256c52980678622019a14acd43052a19946a386050c1e184453b8a73146a442c27889f7148a0c3c39084e509fa294c033895a9a8f26b43018601134a26cc27889a7136a13dc29689aa852b350c9948021092e))) (q (ReplayFast.packedGroup 6 0x7ee00d84ef0095078e0fd8a0100ee28ac17e81170f1e07cc6be87cd06ce078c176436783f629fc08b8cd685db01dc51582fd022e1e3c0f98d7d0f9a0ca415a8227038e0ee40bf81a30356265c6a1896283c7110421c82f305fe078c15a820107761a8c2ce86e883c70bfc17980210036084415681e3009107ee08b8a8b05fa1e3c3e683cd00360f248a089b50c4a348451e41f38f7e1ee454541178f1e0bf40fd811703e613b41b384b906ee280403383c909c213dc27d8a5b147a258c1e8831114ee44341768a7e897313b416485a486ef0bf43dc811703e613b41b38067079227ec27084f709f6295c51c895f1a8a0c4488682ed14f50d9e52687b9149107ce0f987b90f7629920f9ca870f8a29a208bc2fd03e6045c27e84f709e2258c2728a692216293452d8a010a8a032c050831111f223742c4964e822f12e40f98117147907ce25c84ff03f61e3c17e87bb03e6297c27685a509f612e44fb84f709da29144ad8311146a138452985b905120bb61f5887e83e71d6417e87bb0e7a019c38e81f309fa13dc278895909ca442c5218a5105da27d20f9c2fd0f7607ec00d837703e6290c27a872b06ce013a2dcc01b0426013a1bbc75905fa1eec39e806707a20ddc51945a58e86110421f801f09f61cb48c9876f070a4b0c05f8aec86ef019c1e8871d09f6442c270895313de28c4176c49f0582171c2dc86f1263507ee3c7807700ce0bf45158cad0f7213b45138a1d032712e427b8a2307a2286a03bc06705fa0e6403b878f0f7a32b43a88cc509ee13b425c8a3d149a0f4453b40778732064c03b81fb178a2a2c17e8ccd079a0f248a0860d19bd07ee03b819315160c6439d82fd0cda0e6465c8a8f065a13e426f84eb19be258c52d8a4d0196127c0c780e9108a43bc26588f90a8217bc3d78a1705860dcc413419380ee0f240c98d55221a12e44da8a7f0c162a1a0c9c07700ce0bf453b819303f62b320c9c07714ee019c0c98a6903f713dc51e83d109da29320c9c077151e0cb453f873f22162804160830d022e28f42788a4d03f61d5427284fd0dea296c4b195c10196064c4f393c306ea07f484741fb94ee18144da411794ee019c20183d1149a1cac3aa8cf680ef0bf43ea87cf00ee045c6758acd2a3a1bd43aa8672822f01dc3e7806709da259c08b84f70d2225bc27083950d2654745c287b10dea1d5c3b4854109f61d542d28d9f06ee0bb44d38a4712aa29040fd8a0885db0f444d68a6d12b6294c50781fb862a07ec06583eb05860bb22d2c9a5145e28d44a98a31140e28dc18a81fb0e3e032c3a0849f05860dcc2d2411792ce0bf43e980671a8a045a4b3c2fd0fa60f341e58729097225b466240778f9e0bf4033807712ce13b46c08d59198a13dc25c896e9ab30bf43e98067088210e41e48b8509ee356488684b90d3935666ac8a39134a28d43478605146d35666a2868f1ab20f444d6861114d935666ac8a469b03019c6aa84f712de360437a875492df28fc53c83d1149d01de3e7807712cd19ce4b78a5f097312e4339496f93560cb43028a6092cf0bf43ea910b06ba27d203bc96706c201da339cd550ce5259e3e782fd0fa60f341e58cc509da29244b38a710e5225b687b834d1425259e17e87d300ce0f4408bc4f7147101de39187cf00ce008400d801f09ee01dc4b3896d0972045c1e884ed12dd01de3e784f71b3601da25cc663097101de00d8d9d009a006c21c80770732019c6aa84ed1b3e2eec4ee83d113ad367e4c783d11315367600d843900ee0e644ea8bbb1311366e3e784f70036450a14ac3cd07920a523e7c2fd0f9e0d3450a92f10ea1365e038827c9b030e5ca6a4d4594e20f445244cb7878e0f2c39c84c2995b33ac5168a2b0f762882636c4db145a1f145134acd959a2a1c3ee8a68959b1f4c3ea8a6491a71ccc6b04881887e007c08f8d3b02351d4663687cf0f862a3a391c1231ad51c8630d8a7689730f341e384b889b7136c3ee87c714d5163e2c78cb714c9163e3ee87db1505136e54487c914c912f627b81f389f6329a033c0670b1e039c6c08a2a80cf019c073c77905f9019e6c081f31ad6163c17e80e700ce12f426d824f078e1c8226dccad14d2069c26d8962897b2a2c1e683c903d2450453b860119bd019e17e8067078e163c65c810b048a2732073c43300b20bf454587c3151e32b4534858f1972006c21c87230562039c1ca869304022e14038828081cf0bf42c78cb90e460ac454587c3151e32b453483c7003610e407384bd033a01cc4cb828f0ea112f61588067078e15b41478e751f0201ec25e8ff28e470bf454587c3151e32b4534858f1972019c26d8963034e15b439180e71776265c1cb884b81a2157c0bd4723854e1a4c372456d803610e403880730d262e1226dc0e11af107ce6b58d812b3a07cca4a81f31402136c3aa8067109629dc1e3801f0e5629342b6896311022cc405085c11de515b61e683c909fa450451e860314fd136e5008067109629dc39189b5039a136c17e843f078e10e427d8a6909d215ec2c48fcb1ee606642b644db878e0f2c4b1888109b61cac2618a5b013a208606588209103258c1e3801f149a2cc46a2484b879a0f1c6cb41f380ce0f341e384b9038e008453b910b140207cc3918acd14d213b452684fb12c64c6c44088d309c2212c52d4acd85fa0f341e487dd0f92) (q (ReplayFast.packedGroup 6 0x1ed418c87150e9a24b44978823113e2c844a580e306c20d7404e89b92b46273a3ead13301ce1fc43f583cd079245040e5801b0096039c3da87d5142e29f451289df14c20c64590911b1595285e50b860d1451285e3068a6713c6121414789c582063e123eac0e70f6a286c4ea8a3b051e0dd418c8715074652ec44d44e181ce13fc0e5801b087201cc10089c509c2285c3ea8439003601c40398213079208a451f940f0096088c45a94ef14ba53cc1f58d82942f084c50b8a2d045228fc0ca8a6b100618345464a178872006c038807309fe1d143f888b5139913860e589c50872006c03982010faa13824e6c9cd031e064451049cd92a206544ac44e1808e039c3da8a2d12ca063c18b84e11006137c5468a5d13771c544dd44e181ce203c2708a6a938b10e400d807300e2039c3da84ff04260ca440288090fe653bc5358229151a297438a860d147e011c4b2831f032226ee06593c4934b0804abe499b803610e41c483870aba26641b289e887fb0ff413e496d840253ea447ce75080a39e2327c07707960f2406d84d50b2255ea326ce6900fa3f4a30fc07b1cc918261fe807280ef01dc0738a2a864f039c0278a8e839710cc0e5832705620162193c1cb088210cc1e683c7079245044478327044218243278a7e8c13110421983cd078e181c2ff896c864f072c11084410866072c46e8669111e187c02c83c9079a450410986090c9a13f427882af003e2cc419389a5133629da4d2c5ff0b7e171c4ae8a4713f2028476c499b94460d744fb488f8c3e0f241e681cb22821104219843914f6266c54188dd0cd229c42df85c704423f5c2f69189111e016246ec44108660f341e388dd0e5207a4645499b950e0f241e681cb228229ec2208433078e180453882211349187e1e483cd039645042208433078e088430f8a8714f6266c541860114e226961de85e10cde1cdc15789fb06ba289a4cdc3c9079a072c8a0861f14f62a1c110801f11ba29c43018a39008e13c4ace82af1662289c193835d13f5187e0e5822107920f348a082130866182432680470c3e181c2ff899b11ba13c402c8a4512b611041e38439003e0a8c598869d13ba0c9c33f89f701423bd24cdc3cd088210cc1e3896d951629cc1de85e10cde1cdc15789fd06ba28a230fc1cb07920f348a08221088210cc1e38a7f0c3e193e2e783bd0bc219bc39b82af13f20d74512461f83960f241e691410442084c304864d14fe019c220843311ba19a41448649057a0f1c81384f70c2b122453046098c12187c30a8a7d11ba0a22326ca370c0e17fc51d88dd1469192e32589cd138a2722325c64f0c9a192c53b45a18b4257aa4b3c01b1a3e013204bc0d1012d254e00d90fd1af1248615289da8f1b19fc540472186ba0d344f542518c92413a0e5c2510396006c026804909f213cc308c9ab0a5a269a15ec59b2bd5094621990c10396039c1e683c700360f2412882bd0dae1b742fa83bd14da183c3088a731a3e28d215ec1cb01ce09442208433078e0af439083bd11ba3164337472194e2182c53642bd8396039c22083cd078e10e41e485f90bea083434f82bd0fde32ac99483bc84a311041e684390792186c302861d0c2e09443c68a7b0bf217d4106869f0fde0af2128c3cd00360f2436b85f5146e347c53e41cb879a0f244da825114ee181430b8a7f150e17d436b81ca84a31c84545844108660f341e38729124209442ed930f1a0d24863908a8b11bb1ca41e683c70bc11c864da8721124223741e486d724f6254a490c04f151e26d4490832d12a7183c53f4921936a23763108a868e431c844da46f1825e1bc2459d0ab27d121fe09b8e0e904f00a4a8247d5872a2c6a1b3c38b06cd1f3e2bb8c6c8adb1fc42b647c78d9a31223ddc40b16b510561e584148e070f0c38145df806e177a3dcc44912411ebe1b095b88ce71f1c339476989fe4aea08ec7bb02391d462398bd68e7b111c579473b8e4e2a7a01fc473007d09fe1c5827e802b009400a472d825a4ae2395c4632b7d1c7e84191fc8e3b009c61746f1a17641da339c6a51a0119b6a9c90c48b73102c5cc416f8e8605ba2bac40b26650ab6123943a8397039c00d81cb00ee28ac0278a8f071635ac0d48d648397039c03b8a2b009e2a3c1428119055a2a1c17e8441086629a4664857505520a9433795eb091234ac4e689b5004229dc0f8864b03963f7a2bac0e700ee28ac0278a8f050a046415682fd01ce29a4664844108721a742d28575150d16961e683c9228115d607383c9221a29dc30b89b4855b0e2c3a2802100360ab415a868f0422006c5f541cf937626b44cf81cf1335138627884b98a5a293a0c9c4ed143a064c033437782a207621abc3c707961cac261415d82ba4c12176c66303e707a41de41e3870a22ca08bc2010091013e08b807705fa013c3db8a290f1e07cc6be87cd1ad20bf43db843f003e068c0d4811b12f20d5c8888a14809f0bf408b878f0f9a01dc2198a2b009e06a402b404f85fa045c3c781f31afa01dc51581e306421f34027848f087e10e42d184df293215d2027c2ed149a01dc51581e306420bf408b878f03e635f427f87cd00ce34fc1e88a770e6e0d9c961804f03560eda027c01b003e02fca4e804e85db1e3c17e811705da1f321b3c441087e0c0c1c28ae083c7045c17e878f0f9a078c52682ed89d6) (ReplayFast.packedGroup 6 0x450453f801b009613ec3068a8a823b039c08e859b03e505e61898179288d0cbe1e583c901b61352183c43f003e0484ab7811e852b0c7c3a64281863e0c5c51441f3823a10cc21c9136823b039c1e683c9228213fc0e58441087e0f2c21c81f30f1e04741408047052a0c1c0bf859f101e06d40db833109e21d3c27287110ad61dbc1c781130706031c1b0832f06c652a449e884911b223e44aa831729790e0e00d8439197a05f4100807286c728842968a1c860f0f241408047023a07cc07383cd2282072c183880309be13ac1b1838d0706287a1c6c75901ce1ed41e683c922820de40c7818512ba25844a483190e2a1d34491893706ea4f344a58675040253da1c1c0e70f6a084c0678a2912a2287438a8c4d013a02844f6949d1ab90d8e07387b507060d8c514895118de28721b1c49f071a0d341b1894e893f039c3da8a4b12aa0c644dd436381ce1ed458e838d12920d8c4958946871b127c1bc80e70f6a0c5c06594bd108a213c49b90ef125e4f3426594bf0bda29f21c1c01b14b2287c4dc836304020d344b88a0b12560e345b14307852a0f241408047023a07cc3c780e7079a450427f81cb088210fc1e58439101e273419884f10e9e1394388856b0ede0c1c197836194a214b4520432f939a1d6407387b50a8a2884530895906f20c5ca5e8845126e0dd49e689db0cea2692183c3c7003610e456f8f9300e601ac86793dc852b04740f9878f01ce072c17b83070e86089c407859f078e433c37388ef19450a061e683c92282084c0e58433052a0bdc1838743044e0a0418ec1e900b10a5627f83cd079245040f9811d0426072c00d8439063a0a5419786750d06275465388b51b2d0cbe00d804b03e604740e584ff079a0f248a0831d14361e3c2208433003610e4197838306c201cc35189d51cfe402c031807b13123e2c0cc805686c30cbc9ee835d13de079c1b089be8707084c14a8297051e26fc4ea93dd03d2079c68a431d878e006c02582eb080e102416f8ff3020628947c88185051e264445a89de85d7006c1e4804b08720bac20581031ffa3e6c03c94591d1d0bae1e383c920363fc403f81031f1d0b7e00d804b078e101c20485ed1fe640a4081962f1f2201e4742411d823a006c0e5804b05be0e1c11442df823a006c0e581f30f1e012c1e683c92282110421c86a30dce0b7c867909a85bf072c00d811d00960bfc11442818ad20a2451b861914f908a62198a9d00ad04761e4804701ce2024402832903e60f348a084ff0396006c21c811d00e601c42ae820129de08a416f8a7d0502257216fc1cb0652039c4028809008e006c21c811d0aba13fc039807129de140c11481f30f6a0b7c4b08a590a8a032c175893721de51242f684cc85d706444228b0b01c60c4404e8cb713f90b7e0e5832901ce20144048047003610e408e855d09fe01cc03894ef27ba08a40f982010f6a0a044ab854505be248ca238601129a07ac4ad42df81ce1ed449b949f2892253c33a957c8503039c3da831f1596248c496893710462c2c17593cd0cea09ea114c0e70f6a299c4ac8a510e2a0c7c3a6892d104652f40bf83b2823b0f1c1e4804701ce2024402832903e61d643da83cd228213fc0e5811d14c2299c4ac8715063e1d34491893706ea276c1008387050219d436793cd070618044c68a5f29de4364281411d8792011c073880503e61d643da83cd22820f2c08e8a7d12ba064418f8acb124624b449b8823161652f406382eb14aa31dc3cb411d808e039c402832903e61d643da84ff039608a416f811d06ea26544f1896d29de19d425c8a5885bf011c073880512c2064416f8433038e138418e89fc89c324f4424893b22024c6c1888a4b297a136452c42df808e039c4028961127a2124071809d065214b416f8a4b13fa136418894bd14b108a619484e1032208a2270c0e70f6a0f341e384e1127a249ca238601129a256c0f587370bc113863ac80e70f6a04744a48375129625b4a77867512ae12e62a2879286eb1a0c9eb42298eb2039c3da83cb07920c7c5658923125a24dc4118b0b297a031c1758797279a150433a868309aa2764100906483e7039c10981f3100a20243f98a8d14d608a41ba84e1008e259418f8acb125a208ca5e8a5d09b212e2270c60d147d0dd6109822903220dd44b241f381ce0f341e49141042607cc27087eb0fe227340238603019e28a43068a1a8c0706545308a670c1a28ca270c213145a08a40ca818f14d625944018a8d06eb18340238a3e83e7138407383cd0792450427f821303960dd451682290faa08043018047138a07cc10080e70396167c8a281b483e7084c1148433078e0f247c08f830bda3e2c02c86cf1f1216fc0f98a78938b0f1c1e484ff042608a41008603008e100c4e289bd00fa3e6c2f68fa90d9e2d424e2c441087e0f341e5859f036e06d4407892b0e861d3c6494603803628fc0258441087e0f341e586030c1a29e454687290e861c44988838d0edd1f5610982290882006c21c89e90d460a3c3ea8a3f009634dc20589c48fab27a407387b5008e259418b89b916422a3444d84e5109252f452e437581ce1ed43f587f122661f540238375145225445108715063e1d344968823297a060c50f864f130d0dd607387b51372299c4f18961051e0dd418b83a311362124a5e818314b2193c4ca49b981ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ceaf58439003601cc0e581f314f629943418260831710e4220869f151229ac0c589e8818f027c193804f0872110434f811d039610cc406880b018e19a4175836715122a044f48a7905260dee33f837486cf10e400d807306ce27844ef89dd0b3e19f43248ea7202a01e47d9436786ce29ec53682930d020dd6324901486cf0d5c1b1ca8306c3180453843578bfe181c539430780f63e2a175ca8714fe0b7e2ff8a76818f013c21c8441013e1a7c08e80c7150e29fc0d5c6071515031e04f804f101610e4220869f023a006c03981cb018e0be41b3838507121cdc17581ab1512340c54041ab823a06ac53d899105261a040fec0631cfd06ae34181ab14260d4c4fd41ab86520c1c14986071e860cec50a40c78f6a10e4220869f023a0bac21c84410d3e047400d8073018e29ec5418a8903fa1d64341838106ea34c449e82df0356068c4af883713250b7e19483b2818f0ca408e829305be19fc3038e7f00c6031c4ca42df85262a043408e7f00c62644063c1a30765027e04f838b00ee031c3f685770f4a1e8c1c8801f087e0e5c0908439003601cc02781cb03060b7c1ab89d313ce0d344e843578792120408e801f087e04841e383bf18220d5c0318e7b1cfe39dc7218631080a14549cc867f14fe28941a68a1086af04744c989910c0e265216fc1830872006c03982bd1e7a402c73c900702a20a044c040c78e8a027c17c83cd07960e2c03b879f0e22013ca1b409f809e11041e6843907920c1408e804f013e039c06387f50fde0b7c175c9e113c6181c4ef42df823a013caf583290872006c03981cb03e6299413082df00c6264c0e584332ade015a16fc04f039629ec21c801b00e60f2412e85ed1ced0a06134825d1cf10986219828120163a7403c806304c23ea2140c433078e12141408e7f1d1601fc4de80570276435c14ace4f18a638ea140c43300fa01ec0318f8b04c3356c4c941f38872006c03981cb08660a4c0c58a610cfe402c73f807b00c63e2c6ad898c83170a4c244900b04d239e208ec3cd07922f2a063c09f01ce10e400d8073009e072c21983c70792060c08e81f306ae289c06389bd1f063e040318987031605d415e8f85080a122450d8a2126ba13ac5af8a1c8317289c16f855f1f0a122451040c7839604640738745009e0f341e582eb144e039c10980c71cf60af473c858114421fb406786071451031e07387b500c6261c197817b02ea287c06380d10e8227344a887ed03160a04514896b0e2a0a540898923140a0b0c1bd826086af07cc0278183023a027c07381cb057a10e400d807307920d5c1b083631cee01ec7fe4363878e223c03d84071fe50d861ab818f0872006c039844106c239e42d2869d04d2402a1b0c439003601cc220807b0b4a1a7473f8361008e28e433f8a3686c3257c33f895c86af10e400d807308820f341e489bd04d23e2c182d1410d390bae3ce87110b2250da16fc5952bd507ce0278183023a10e400d807303960f244e982df1f0606140ca830503e50b7e4e9804f0306047404f81cb05d60b7c0c28195060b26042af89da85d710e400d807303e60b7e1e38f8113c2039c15e8f85080a12244ea89db008e1fb44dc89e283e7063c0c2894b21e226020c1cc0f051e0a4c513411d813e039c2cf81cb009e10e400d8073013e039c2d0811d088210cc1e383c9102a169434e81831fe24af486b88e106ae3b8425a8a09069a28720c1c04f01ce20542d281f30396110421988dd0cd2060a0f9c61514f5060e2f68d37202a1af4ad4411d888210e41e48ffd1cf2169434e900b04d22eda04fc439003601cc02781cb150e279c04f8077023a060c2d089e7150e0a4c22084390b4a1a7453f867f2015060e244859f14d1047651580770f6a013c543829303960f245dd8997023a0af47c28487091228f453484df0fda157c0238a5b151605ec4b180cb0c260c141898a77220629fa08ec18f032a258c4258a68813f279c0278a87052610e400d807303960ca404f87f52bd629a42448e7900c6265c1d984331ab5027e19489e7009e2a1c14984390396110421982fd0776027c54585a51aaa1a7453f86690f621f1c33f85972015027e17e8a870e96332c3918cb4809f04740f982df023a027c52d804f03062a2c1e683c9228229fc0e580cb05d601dc51587b50626279c34980cb0626125c4f34313831e0c7c39f81fd051e2c842f2889b0dde249c14a42eba252013a0c1c7eb05d5013e08e809f14b607cc27f83cd07962a3c02787b5030628ac1bc831315161d0c27b84f109fa1d3c5348a4d12c61c442a280cb0eae23e457a8796862728ac547804f0f6a1d2c18c880f09d613e45268963297e032c0c7911683070474547804f013e296c0f98809100a29a4545818305bf011c4b141838a8a013c3da8191063e52f40658845109e43bc49784c90dda0a5204fc1f3023a072c27384e509be13644b18a8b14d229340c8831f05be280419183130f9a0bf4a5f880f125a208c0c180e3132e027cab7897c862704740f984e712c61394545831f09b2293426f8a6905d61ed43f994bf0c9e24b4a51899685d744a403b42df95160c7c53480a101c6213c4978b87295e1f348948a2a83e7047451e83cd0792450453f84ff039610cc21c81f3092629a424282eb07d6296c3a482de85d70f246fc82ea83e7047451e83cd0792) (q (ReplayFast.packedGroup 6 0x72e0e7809e8393027c109801b00920cac0d2819f076e0e2c27181fc82f30f341e387b50ffe1fec4fd8a830e4a05e40e381c9039a072c53841fd87160e1c17f8439003601c413f80af079a0f244f089931aea2a2453295eb030e17f40fe953306c909fe04f821312a5073e1098d788393084c01081ef079a0f1c0e7872f0bc619844fd81c91391072e3978d8e823b0f341e5831d19561d1c0c5872f21f102be057809f053a1a9408c8213009e04746a78d60823b02bc04f86a5042604740c5c3cd0792062c2fa411d8d4a0c72057c09f0426259a04fc441079a10e41e4809f0f6a072c057811d04fe0aa4182427f9aea31c208ec7b5023a0af43a5804f04fe0ca421980591aa60c3c12a8226857b10cc687411d8866343c08e422983fa1e3454441fd8d021a0c53d411d823a013c13f8329003610e4ae383b500e60e248978a8314fa2a344f189950cfa0a4c0fe40af83960f341e49141013e1ed4057804f013e072c17582b50f6a12b411486610dc908a627f804f1ac248bc15a83290f6a10fc01083cb0872007c1e483b504520c041c482bd03ea010c49280bf229e15c4a3d4351803646e215ec2bd009d0bae027922f056a1ed4010872f0e6644a411481f5057b19946a94229856a1ed45aa41cb813e013c0e589b704fe254c11489ab13621f5c4b389b284531d743a283cd079613fc3478711135e1cbc39389ad0c0226ca0e5c04f013e072c4a989aa83971f0439d89b2820b0af42a4897e813f027c17e40f385be03c603b804e813f0f241e6804f0ffe1fa40c585f50ff60b7c03bc72f03cd013e00d804f009a012407884f909e61844027801b009a012427e84f309f201dc04f80f3101e0cb40828a4b0c1e291a082c0f301e2041429682ea820b013c00d8049009a13f427c80f10a5a299a079c04f0036012402684e7020a040c27c80f100ee1ed404f81cb0fe603cc2968a5114d62c74aa2898c81e7013c00d8049009a13e42738077013e1fcc079804309fa13cc07887b50396290c5208a4b149e27c42a29447124624dca53837104510bae04f804f0036012402684f909fa01dc407832d0c1e2982078c04f0036012402684f9009e006c024810314d203c45158195009e26d414d801b009201340e583c71f0213cc07e8a4d096a3afa078c04f003601240e5832b05d60ecc5348077013e1fcc54780f1009e26d40e5843f003610e41c3855d0712279c2b8899705160c9e0318e7a85d701dc027801b0092072c1d4822880ef013c00d8049013e072c03b83270656040c8ab42bd8a82151419789a881e315042a48545132e0cbc52d40e79ffa17b4805409f813e01dc027801b009a01244b38360813f027c02780e7013e0c840e583b30602010c17540e7803601240788042813f027c0e5836305fa039c19382bd19962a1c500897d11020d444708d6e86c7027c02782eb063a027c1e683c90bf20bfc02781cb0036013488991dd06c313e440a435793c628a45dd8994863b18e44d78a7b0c4229f2175c04f1af10af617e8077229e332a0f3c3cd078e178486785da8317110400d8439003e0f2440e85b50d31031e06389b10536289a063c29d053e268a04fc967009f072c2208439009e027c10080c701ce062c0f383872b3a07a415e85a50fde1a6413d42bd879a0f240d5c2bd228206aa15ec3cd07922a0c128d14104a1079e02780c703ce027c10081cb088210e42d281f3057a1a620f9c01b08720ff20c5c43300b2062c32181cb04ad079e0c5809f0402013c0e5832303e6079c11341f388820f3432581eb0e6e25d20c5c04f088210cc0c586690cde07cc191935a83e710cc02784410316031c07381f30cd2237440682bda5e20af20c5c18b0396095cace42bd8e4232c20f9c18b013e08040e592e0831710cc18e804f018e039c1ab81f3088210cc33482bd013e08040e5843903160d842d283311ba20bac13c436181ce0f341e4880d0d2e0b7a0f9c7430e8a20320c5c3cd079241ac10083c704fa01ac1759033204e062c19881f283171ae40c543578882013c2198669057a027c10081cb078e0ca41ab906500d637a417543578652110402784330cd20af404f8201039610e4a15913b05d7381c1e3801b087201c403588851fee499481342bd818e039c02782bc85bf06ac0f9425183560d8453d41f386c629ea0d5c3570b9d031e0278a8707920f3404f80c70d2e29fc0e581f3053e28ac8b081aa818f027c02784390882031c10083cd079209420f9c0c7009e027c1008441079a10e41e481f304a317e434c41f387920f3404f869714fe0e540e58119009e10e422080c728562a1c10081f300ee2a9c19492a504f107ce08c83cd07961e6c388874f0355062e0358c5d1fed031e04f83cd079241ac53f804f150e031c46e81aa818f027c1e683c920d629fc02782df150d027e02784410872027c34f811d018e23741758441009e10cc06388dd0cd210e404f869f023a072c0c5818303e62a2454089e906f629e20f9c04f013e10e4220869f023a031c46e818b030610cc33481cb078e07cc1288a7b14e21a0c7fc85bf202909460e5804f0872110404f869f023a031c46e84330cd2062c0c181f3064e1a0480a86bd057a402a0f9c9e113be277433e8374831711042198669064e10e434f801b00e6072c40395eb031607cc4f089db13be277433e848904a1) (ReplayFast.packedGroup 6 0x1be02780d301421d8c0e68757032a10cc02c82b50fee01bc4a689cf04c20c5c49c8b2080df0c341a380bb1272284c50c806f13a1098613089fa856b013c05087630dea034c0ca8a9b04fe02ec44d892703fb1d34a23871703ce27da05dcb21139e0d1c4e840a181a60bf40d2804f0866016402183cd079243845de878b23461c4c39380a1051e07f436a85f50176278c4ee860113bd02ee17e81a50086013c8d180d321c21e2c3898727014207f436a847f05360a1454d8195259209fc3a6892d11e6163405d828b840207ca050ca9b032a028496481cd0746226c493874d04fd028654d828b0142226a145c3a316420de44f440a19536249c424874d149627f44b080a1172d07f617e81a50086468c1e683c9051e0a6c0fe8691228226720fec2fd034a010c027843300b2468c14280d30f161c4c39386e70cea2a6c5de844108721a8c96481cd03fa09fe4fe8229868e28520fec74d124624dc0fe860115022ce450841fd94f22ce450741cf9496291c3008a4483974abc25a8c548313009c3968f5e81a70bf40d280d303110696027843300b2199411487690231034e027843300ae02dc17e819500860f341e487570ec607340698813034a0c341a381fd142628641d18899126e01bc3ca89d1039319d433e906b142106960ca89fb13e2280c14f81a5127a250446c889f07460ba4a1384e913e5034e027843300b2015c3fb80d303920d1c4fe41c98ec6073438486fd032a0c640e78923125e24dc44f8b2107460a6c13f40d3809e10cc02c87f70ec607343ab8195079a0f2c00d8439079228544f58a190632511c49181cb126e45043cb85410a8a034c5054189809e10cc02c80570086006c21c878b177a1c9c0c489fd068e2854a0892c900e20d5c09d90e88313013c38986fb0de610cc02b80b7032a0c643a68923125e24dc44f8b21031207341d1829b05160724504428b8df61bcc13fc347133e280c4e7949b116a260a0e4c43f08660f1c21c89d11342283c50c8047116a124c50389850ae212141e885492049062618c8195009e10cc02b80b70e9a24bc44f8b21079a0f24a0892c9039226048a0818905362672130ca03034b0f341e4806f0f2a273c33a867d20d627e204fc043009e05e404f81a48453010c02796050efd07f6021804f03060a7c9648a1283eb013c39787270e6627dc4fe861313f507c619d8f3c839f02dca23874d0e3227c20e6c37906e628620e5c379124624bc49b889f0f2e0e8c14d80ba8393006c21c83cb087e15c406983190e9a248c4978937113e072c0e48b2113d1072618c83790a8a07243cc8a470d06275a0e5cb2113b107262a288830f3226443418980834b163c5108a290fae289a0bcc7cf09b62882082c297053e2722079c32f141503b62a0832f017f287c2a28a2c817704144db40438866010c02b409f8e4e3582021c043013e013c64a8788808702ec05f804f00861ed43ff87e910021fec1d38a6514d6290c533949113ea511c491893701da228450640ed8eb60d3c0378921138502ee05f809f009e010c00d83b90f6a20043fd8a4314ce524439880af016e27d404e8959288e24b441180e3030226348aa956e816f02dc05d40bf886603cc05f90d51af2013c04f843300b202fc39881790aee03b4af583cd003610e41e48329055e2a640d2891b05fe15746ba89e10bfa08a413041a5809e06943e282fd0ff6027c219805901da0f341e482af15320c0c17c82ff1aea1dfc2fe825703d20b7a0d2c04f013e10cc02c80f3017e1cc40bc857701da57ac86a8d790912266c54c41798fd22132076c04f0ffe35a205fc43300b215dc04f804f008603b405f87ff0ff657ac5248a4b091205e41c48a990c42269a0bcc78f0aee10fc21c817881e715dc04f8043009e10fc21c9121017627c4076878f017e1ed43ff87fb2bd629245258489288e248c49b80f302f3262c2b881870a923e92079d4111412527c2a08545065e290205fc04305fa35a405f40ed813e013c0218a4f0fd20bf46b48c9501da1f5c3c28a4a817f1f1452440bb8e6202ba04fc04f033606940d4817f0086027c05d8a65148625644c694910e6202bc06489f5013a0c44072884f125e03cc3c3875d017e29aa079c7b50ff6511c53340bf8086290c17e87bf14ce13c41a840bb813e069402780bb017e0bf43e287c10e762a0a05fc01b009e0f341e487fb0092450407940bb8086013c05d82c929221ccc6b08a4e8177013c0cd81a502fe010c05d87b50fd21fec50180bf165a2a3205dc04f008602ec076ca4915121d7494640bb85fa1f5c05d40bf949e26644b28731015e0324188910e8177010c02780bb0e762a3205dc75d251a595c525409f809e1ffc17e81a90086027c398872f0e4e290c5228a4b0f82293c894861b134d027e02787ff05fa13fc0d480431ac2027c0578a43149e1f04525922f12cd02be1e383cb0985027e27f804f1ac21ffc21c801b033601c40d281a90086008488e87890cc2027c0fa8049009e1ffc19482b5224d027e21f84390ae2008405d94b5177e290c4c58a4f138207c44eb8549056a0a1c1934043813e084c00d80af009e010ca0380488087013c0579121095a007c05f80ed008502be2198057015e027c109804f086607243ff87fb02f227ec050895f0656069402c891b13c20a2c08c811c839307240e581a51ad1))) (q (ReplayFast.packedGroup 6 0x4044b1784030c5e1af447d865681a71aacafd89050ae642dc465853f186a122a068c77d17b5033ea6990070b0e16dc8b784ad20da100c20995b10d7a122c46291ab09ad031e03d8e7a81873fd40358e7a8157006c04a848302364cbc0bd8baf01a2036496f82e10179029e0558003014d02fe19181eb2a1502ee18790648173006c104820f004502de00d91d72b160cfa057c729097e0f8a050c4470836508a04fc035042101de01b847308320fea037c413287d019e06184f30179013e0978eb880870ca454c81e9223d007e17782f9003d00862868cf8803f046414283ba803702bc05084ff013e0bf40378043009e007c00d84f709d6292c3e18a4f20ea4f1c2b68d611316275c3978bbb0b26449434781ce803701bc00d915f003e02bc050809f05fa01bc021804f0042292c3e18a4f20ea4f1c2b680bf1316275c0638504804307ec037401f80de013c00f859d00ee01bc050848f095a02bc04f80670086013c010896f20ea4f1c2b68d9d07a2367c5dd89dc8043027c033806f0142123c05782fd00361f0c8af8020803f12b4057809f00ce0bf403780b7017613ec078801f12de1f0c010ca3b07a229ca00fc0b7009e01bc05d80af014213fc010801b003e41d49e38d610e66033c6ce89ef034e0d6c05c40cf80de02842b6804f278e41d4256809f00ce02ec07880af00860f446cf89dd018f040c5dd40bf813e01bc02783cb07921d742ad40bb994e02de057806f09ee137c27c80b7062e0c644b040b7815e028404f82fd00de013c05b80bb0e5e02fc539895b14a60b040c787c3068629e44229075278e263c4ee832d06fe29b205dc0af0142027c17e804f079a0f1c05d87c3190e29ca05fc72f0e6627da05dc0a109fe013c6b081e714f102de05780a109fe027c17e804f079a006c1e48049228202ec05b87c30c022a0446989f8816f013c4fe80b7064602745c040bb813e019c2e380af017e180452c80bb12c102fe0578a5512ba02ee0c78b32816f02bc05084ff013e01bc02789fd14b22584399818f019635840728a8d108a43bc47c80eb0a8226542d1819d12f244741af89ca815f0284021809f00de064c02783cd078e02bc3978c86815f28a46ae8a230c36033a050c043015e289c02780a1015e2a0c05b809f05fa010c00d801f07921f0c5448d6105de0bec08c85b5050a031c0828afd05bd02de1e683c90df61cbc128811c815f028404f82fd0086013c1e683c90d92330408c8d61023a1cbc0d540a1897a01ba04fc04f00de1ff43fc80a1013e1ccc2f383cd078e18e416f81eb0bc1027e05780a100de013c3f387fd013e181c544409f809e01bc3fe809f0086031c142843908821f9c05085e70d320a2c0c1409f817602dc04f8379015e0c64037804f0ffa1ed405f8a1301a652941d140d3831a06144bb9411132502fe0578607014102de05780a100de013c3fe80b68177027c05780a100de013c3fe8347016f181c4fd40af813e01bc02787f9015e27f4114806f009e1fe405087fd0bce0f341e582cb0ec602dc388872f05bd02be037804f0fce1fe454680a10ffa2a0c33e809f053e1ed41e683cb05921ccc0578a150ec61c4405bc303068102be1bc875b0f2a250444f80af062a26cc54a834913950286037804f0fce1fe43fe80a1031629f2057c3a30696063c4bc940712c10286037804f0fce1ff4050818b14f5028604f806f009e1f9c3fe83cd078e184c310818b051226bc39785db0bc2199c0f589c706b227e204fc06f009e1fe43fe8043144e28a43038621019d01be027806f0866015ca038059152a35e2037c04300de10cc02c804f013e28b43ae8bbd1446028451480b70f121f9405740b7808601bc027843300b2027c51680a114521d745de8a230cca02be3098a2681431d7439392a6813f010c037809f140a28842198059009e10fc21c878f017619940bc82fd01421e04409893d127e249c47980b70ad602fc05740bb8f1e010c037809f140a27b4510804f087e10e43c487b5014224f449f892711e602dc2b580bf01a61bd405780ba816f1ed4021806f13da006ca238a2909ca13a402540af80862884027843300b2015c3fb95eb144e122407680af016e435c4e68fa481db0f1c81287b50086288450e84b50b1a3c0c07e89cc81a7013c3c487b500861e2c39380bba88e28a2050c75b06fa1e3ca4d879701da261a04fc0431442013c2198057003610e43b19411259201c44c389d3030e018c369813b068901be027843300b2015c03789f5061a027c05087f714ce1c6c3a6892f113e0d1c5069411259226344ed81851641028605083471419028604f82fd034a013c02187630142468a04fc04f086601643da911d013e299414f811880df013c219805900de1ed43e487db0fba44745449659150501be02782fd034a01bc3ae87e50f1607d40508347009e10cc02c82fd0eba2ef43f287e3142a284c3098a0e8143013c3f28043072257d2037c04f01a6028437a87570ec607340378a9b04fe07f4491893701760d1c5018797293615042a28983065e27ca05dca190f2e15042a4854501e62612037c06f009e034c0508763039a1d5c0ca843300b2010c22084390fee02ec0e48285018e1694100869903e50726186804f086601643fb81cd032a0f341e483a3068e22645098a19126e07243ca40bb93f62534130829f2941) (q (ReplayFast.packedGroup 6 0x6ec0c98057086210d421b81951d920b5425490a8832b4ca4016809521b64cbc2418143066e4bc41a088eb122e1c147d982590d4602e42fc419383760904202813d22d23b220a7d329080a0f0c22d81d90a62103c28981931ef608848609287049e10c421b81951f6602642db82370c6a18cc0a7825904560ae469c86a50dae230c24585851f69053e2028c531d9236346c882c100064f3c840885510ae4324458882d07a62e3457c814f11ad0b062028d9303be0f5c45180fd105222b48bf8af9282a0064019803502a2179c16e830b2c723eb415ec7a90d4508de28988871182228c42d8b7907ad02661108098832b0f0c134863127061c0c0078877046d064e1208c12831b05e40598e59078611549948e5f031a4c6472985c10c5e431411c95890efa076432b9357120638ac4329266831b4ca472f8e57031a1af4163417981660b2c1608195003611fc03e8d7b24a6048c8628239089e11541e181df02f218bcac481d90d7a102459f811b11fe2b8c456920d13ca12fc25d91e11f1505e600d847f00fa494c09190c50472113c7c48193037610240bc93571d7e009416a82df05ca12243588f8b25d62b7c286853711ce237c43482bc85cb006c204847f00fa11542a18f8b25d62b7c571850d16a50b7e2568b5e832b0b2c16080b305be006c72a8e5f0d8a343422784550786077c3179589167e076447f94d7032a397473082e1a14618f431f929b24190b7e72a90c5047211548678e530d9610245a18e610036433c7298e5508fe085436581bb218a08e4929844f26f638ac0a0802505aa4bac0e88adf10d2232c9dd42cb81663e0c03e8e58858302cc160807d1f020b2c160807d1f02101422a83c30efa0b7c75f84b5255e04dc45490b70a7e122462a42df9f02077c00d8d7b0bba56247b881d9027a4d7404a8055086a03ec0558483275a4cbc0b38341233e491465e42cb80fa3e240c9807d0376114402c8239080a0b2c8b48ebe8597114402c823900ae048c202813d03b20cec60942c99b662fd2160ce570582397c72a86c5080a18bcad98e53058f0f0c22a84050c5e211c72e8d0d03be2cfcac4890303b2432428d92af1c5604f404a93ad01fa4cbc07d8167058b565492d42c19caa101486788a71ca5063672b8e53080a063215ec8ad24ce07443029414856b4e549334097812e496a145c25b2a990a2620295d284ff12d429b426181fa5542128c6c50496083e3be8bfc823b144c5a495ee816700e400d811d08f600c49f192c70166113c8629253041e081408a811104ae1114a41905d0d2a1a340f2804907ca13d43b54229867606ecb01420f8166494c0a0937b0167047423d847f01663e0c7c092ff080a557c1028f7103b2090438f9500816704740ef847f0166360c7c7962f2abe100c4538f748167047423f83c308aa02cc995820500d63e547c986c50c5e2cfc286936c840b006c9638451084e045402b40b388aa11fc0ec820f0036076423f811d27c60814018940f080604bc289847b26aa4b1c148805900ae095c0a08637084e03f4910822705ea0cc40bb85630ac2156428184ad016616d434c86a50d9e2d4c2c28c8f1f310816867955f0409083e228806b040b3e540f9c23f0399073e3b68344834f1df420f8bfc834b14342bc853a823b069408e9535034e3e0c7d086c524a6048c8628239039e2a8c46281f303b24cac7ce93bb0efa100c5fe41f3847207365a49588834f0f0c9298123034e3e2cac481d92656570c7c341a7839a069a0f3c5b7251107363628194834f1b141e192530246431411c862f2b1207649958faf0a1a15e442394d7080642620d2c47f023a190c0358f8f1f0231747cb8195847e10244124179889e069a08ed535023a06547cf8f8902f23ecc31883c324a6048c8628239033a10240ec884726563eb20cac11d2a6a06547c181e71f15065608e90cf218a08e4a9a8195034a3dd4318825d1abe06ec10a81cf10e233e44328007169207440ec82d526ae3b0a0d2c6b9219e494c09190c504722d0c20481cc832b494c2278fa1032a06ec3658215081206940d3d26b02810696862823926564d5c7d78ecb2776009416a9650823b11fc0f9953508a2433c02c8239023a3e0c7d08f8f1eea18c412e83c10376073c92a411d88a2015c0918059047211fc08e81931f0210140148f8b08a206740d281d915c63e1c9ae850d034d043e01282d5021d047608e845100ae048c02c8239040a067485090af0c620f0c0ec932b0c8e08269e88f92840b3e5c0fec405114d047622880570246016411c90cf032a04747b98405039b18c41e1819d108e07320fdc02917a907d616a812b021d07ce97f8f9483cf18c41e192530246431411c84090d62067442381d926563e1a0e7c5130a1a07649958f9c839b3de499581d8839355ac93341ab907a029a0d3caf71d7d06962288f8b08f2016402b823902460674a2d81d8833b18c4289833b1b661c0a0cacf7d219e3eca0c9cf89219e3dc20c6c5dd1cad062e3a3960a83070904933417b847e12420bcc6c50d723eca08ecf7d0d723dc208dc77d0caa469c47d4105a6ba0762079c2c5058e205a078c73906460b92076c205220503ae93783e081cb147c8f340d98e6a484a069d4ed28ee5344a938db709ba5662067c77d026a113c6e5826f2b2201649ff90070472033cad8858701a6) (ReplayFast.packedGroup 6 0x14cc7948c371e7115b676f8eb11d9e0cec60085a68a330f0c28c856d1dc63cf42038c528adb0f0c28c8407114e3cbc6298ed48ad71de48f9855a8ad315e4286855f889a040c20f8c3125820f7c93a81ff006612b425d8bef09aa2d4c28386c70b3e14e22adc5850d8e122a2abc103083e30c493a83df03fe089c25690c30aee14da2a2c1ff044d14ce5d18c531f71127e2028c52821f08ec08741f59cd638d424f80251cd639e472481f51c6914c625a82d518ce02a2297c07f012d14b67218c531c5d147e7de80791eed147677180791d8914667778fc9004a3f2477793771e91141609b839d0ef2474c27ed3f1061913e6b0993f106d513ce85382ac86ef05341bb44e7812a04e496a409b88a2026c17544e58e160b02271c83b10c60eda270cc531c99136e28e82c089af3b648d68f32899b0de4ad28f84897b04dc78144ab956e2ad43098ab884eb11448b785330e620b843c3409b88f600c49f1919900ae09d408a814125ba056c2d780230956026a25ccbc3087112ce17f91031ba1127e11e8e78892f1b1c82d43f189760f7a18bce43062e0fc2248c6370d9e1a62247c7a7123912162e184b307a5111695a84eb2555110e0768bff11b511062899514887f506c45743878c760e1a21ec0b90b690c76288831c887311349444433807239c2213c59f2739103e046812b01510ff601c8e6c87f70cdc97643ed9d124b74816415f82be57b21f1c13b250d0f5e289825087a31df42868bfc879b4ca4788438b87160f4a1e5c911201d0f267378e89169a42a21e3c52f1cf90efe862841f186207a483643bb8b0e025a1dbc025026e091c16a8c67048e0b5493443b5aabe4ca471c43b388a24d1a1d6c0391c590e9e72881611ed10e8e0a2833b024e59921c8d2d111890e3e45981b6857b58e415e438d81ea575c89f438ba2ba18bc70e935886ff11dc1bf43878a320b020cec12f0339082e00c8033041607ba1c1c13d012a120c07d932f066e467c9f381b900450e0628d963086ff146431f82c086fb3d0c09e8ee886071df45c7832c82e70c241818173231d0dee3cd843c86f30e6c1cf853886eb46648c19355267a05da1b9c2f305f90dc648a921686cf18f494d43658c5e0d8e122834286c300e49958ff486bf399c01c8fb886b73f2c97f8e6c86b3390497f8f2a86af3a2401c8ff686a33a9c97f9032869339bc97f8fcc86871df4227944507c212b42db91f909ad0cbe3be81c8865b1df48ce432b8e7e1d041f6432788ee110c8c5431d8c6a222a18cc4ad2aa10c5e00493ce862b04d428043118062503c9f1430d848e0b543bc836e860b102c95941eb883e07aa10fc02d043d07ae26080fd22de014493a81eb0181006e00d8b008603006c93c42fd8036597a06ec01b01b90bee00d88b683ff006c0ff42eb8036109a174c01b0aad0b9600d937485c3006c3af42df80364e22163c01b2145078600d81e08583006c22242b5803641ca0eec01b03b9008e00d8022832b18bcac691cb0329087e134863117d1082611e825d0c624afa0f3c241249105e6a358e208167568421188a30c164c7204bc179031a116c04b93291f3e02cc862931904723dd431781931d86170415a81948327431411c9357039a0762059c0971f1e0f040bc93291f3e063422d80b31eea4a1c12784950246100c10f8ec3027a064a059c09702f24ca43dd8f9e812f06340bc80970166431411c93292632113c9bd94e9041210240f341f78b6e07220f3c77d0582113c1e181f703ce07220fbc01b0c5e116c76586bd108e07dc7634209803618bc1e1845b0d7a102404288471efa07dc7bc41958d7a41e2059c01b02f2025c99493191ef643146c9818d24a6048c11c844f08b6077c05994e9081206547d98209058e15e41708fac858f3dec76482d5058d0b2e8429266858f113c20f920d097e0f8407584ad05ce16a45a98c1f09da3032104c01b1ef606547d9850d1f5a07de851841f0b55065622d814f8d62150a059d37b012f053c0bc818d0786116c0ef8195016608848609287049e12542188435086e048c09e8403058e35fc3be82450c5e07dc32b88ff120a15cc41488ad110e42dc10494150bce0b2c61f853f194a15dc04b941f04d23e5a165c4030a461af408d41f7844216dc0fb920315da45fca038b290c362eaa163c4950806048c11083c308b61df4122862f0b7e195cadb88ff1206001485d888721924d241e982590a460ae4352811a843f1df425a8027255e22a441f90b7043e14fc2db8489174908de122862f004e0202059c195029e05e499480b31ee61df411b8ec115f60726317824103910b0692491cb2bf908de3be8f7304824ca409e935d012a10d408f833715f629d2059c195029e05e405981df080a17746bb8237024604dc02a80571d7a10c421a90db265e120c055816725e20d045a586f505821364275856a8583482c98b9550846f17743be82371d7a12d495788ab115215cc85b8b3f091214fa11bd329027a4d7404a84352766047c997834111ea16fc56b4195829e06341e1845b032756240ec414f82f24ca47ca8179265210146c9818d03be053c0c9822121824a1c1278431086a10dc091813d1d9212d495788a3115222b485b9415187e179c7da809713ca3eca04bc6d70d3a1a6415f8dd104da4bc41d6809721a5064e0bc9329080a063422d8f7b0482)))) (q (q (ReplayFast.packedGroup 6 0x124616a8e2e845304dc2af4205801201a20d8c4c50a9d063609b96128137144c097856a8037006c0d8809b08a2081402b805904720634aba8fd2831b4f8c12c92c70286048caba82291ea5026e0d8803900be006c248845100ae026c09f9363031a01fc7dd4491836200e400d8451040a015c963809b0246050c86b83110806124425084e3aaea017c03f818c894300e4ad088a3210655d4b008f3a8923114404d90d7088601fcaba80390622107c7f84443aaea025a21ecb7f00e110ee8768855219256820d8c1b126520dae01b841906d5108e27984c687474d8c717437b80fa3e021b5c03f21390ce62d8840083634ca40d8801b06723a3c7fe80791f350ce600d81b1012e4ca417a832b80fe39da17ac07b012d06c65e8845100ae048c86b948d2652006c17a81b117a2040c22880590472015c09190d7291a4ca400d920d087230c496084ad0b6e084c015832b1fa63d4c9b08ef886570cac3268fba86570cac198802505aa074c433883f216e02a461f808d1eb50cc603e8e3286573cec9b08ee083632f44081845100ae048c86b948d2652006c2cf81b105de0bd617a833106563ff47a9810f1df10cc67968ed31aa2314a195c0290a4a3cec770840b16f50bd67e38f471dda043c7f842ef8206107c0668c31258200d4019822709aa2eb2162ce8519da3fcc8158f4904b60daa150c4c710da09fa132c4b51845082e01485c7081644b461541f58d9630a20dcc413250248d401f909a8123115c22d8e908037433c105801b01220a4423d81f507ce18dc018807300e2157412c8451040a015c02c831105d60ecc091823908060bbc13280fd26fa084c113833105ea05dc2b085630ab2140c25691ff004610f40dc84910d321334352832b054221ec43c91ab05890cae7de84231fe50bbe048820b083e0c42162c71f0a023d8a155d435087509967bb8f8505563e4200dc20b03ea0f9c04b807f01220a4423d803100e21574228820500ae0bac1d980fd26fa089c198832905ea05dc00d85610ac6156428191ff087a124429c928d06f2162c5e694b91901082e01c8091a19e0242079c2210416334a066c41f097618a2048c1f5058a0bbc994845100b208e40488e6b1cf20aac74240918a3e06ec06680791fe6101c2e390a905aa0242066cf8526763e42048c4072b42228c45694150bde2e34230832b005200b41e180f3210622ac857824103760e8c2118817042e1284066809104ca0ce40a5891685df113493582ee861b0cec1b542ef83ea0b1499490c50472494c091844d0c6e05041778e6b1cf234946918e5b1c6a0b540128215073606ec18b81d110ce466c186836f06d23a7c3b883370cd2173426d920d06f64a6a177d0c505de0c5e331843885df07d4162932907ce147c28e802d0c6e11349298141058e07e4862823902460f0c18b840307c218a42e985cd095a16dc01282d50376499c4308867102e20fc04480a701c201448a381ff044e03b40c5869b05de2ebc97895f8862f0b5418b83e700f2401c2be841f241a10e460f8c2509de13b42e6844318190c5e0dd802505aa00b48628239089a0f0c6c58d871f0a085412d84e303a220ac4308af92176205c0a1822f0112483421c83370e6a1734afc42c583ea0f9c22a809700fe01ec16293291cca223c73a858708a201642e395a1047222ac45190c90376108c4349083115a231c0aa848b1c5e182c9ae8316858b113493581f507ce025c03d932900fe494c09a85870812399422684550c6e07e4717814105aa0b1c73d850d083e483421c8c1f095a13bc27685cd088630345a9427984e20e9415d41f5a19e07d2106c57b0a1a157a0d8c599036104e607a81390b3e054a0d8c4770c6e1b3c8e387a109220834a7e827882a7025407d81af0362054c162455f896a009c9f5436b847a04bc1b594df111914ce286813716a51466095810e83eb07d422890d7013512e61ae8cbe83eb4ca40fa42cb8376090416a8025059507e622682e70e72174c1f241f582fe0f0c228948d00ae435c02c81230472146429981f508aa12e47328d171a2638bc7218409004a0b540468ba3067606ec9e7802f10b2215c43490af112623240e8822f06d2156c0fc44b988aa10243658643166e114402b8123291a157c2b48d091c82085427188c5277612e472545698d96190c59b808d021e34449e7885711924eec25c8e6c8abf1b2c3218b3708a2016411c80570246435ca468d051c5a38a410a855f097238da2afc5130af24eec5a988c5095a214c43183e5279e16dc00193908a67114402b812321ae52341e1802d0a6609bc2ab855f1ac612e4204846107ce15a479f455f881215c41e18451005a09bc230805702460f9c2898ba31b4212e42af85791f7d15c6a46845121ae09bc02b81231a823ac425c84090a2611841f38ee50af2157a2abcfbd1dc62e8c79e453388a2016411c80570246435ca46807d0a6615c47978215004a0b5412d81bb09c60744415886110ce2be485d90b70286357c21685568ae3114402c823900fa14cc20f808d00fa511483684ad0b6e15b46d58dad0972096c8408fdc8adb009416a82ad2cf602a2299cd4b1a9a3b5475b81bb0676376425c8f028a3314640fa84090a6614b62968e748a6714cc2b68e4126fe39122b6cc53021e399a299ce2d26fe38c228cc3c3005a146403e84090ada) (q (ReplayFast.packedGroup 6 0x13cc3d8837102be0bfc178847d219e089c91a444583621ed4222860316aa30c2221c4ed09ee5112206c1d508850b263da82c888031ed410595430c0a15a2105c7b5041615c214bd0c50361075695681b18f6a006c05d81b126520a5c82590070d6e3e942c785a303a90a5e14b858b265206c405d87b50036168c20086b503a910062c587b520221b340ea4297836202ec00d8faf0d6a4ca405d81b11f0e1ed42c785a307720a5a186d165098d06c61868583036202ec3da801b0b460e7c2009329077204d43bc96131906114446f9125210632143c8900b00f23a74aaf8fe121da14147b0935d1e0d100618681b101761ed42d18583003640a4206879108a2094c20090c104823f22221c7b5003617ba206c5830f6a3fcc81486b707421e44308430d836202ec18644018f5a2e82186c7b50b46163c00d8fa90f220b2400d86af1f5106c60d8807f06190dc63b287ab0ece0b02186c30d0f2202ec0d886cd0afe1ed400d85a30f6a0e74308430d817606c4221801b060f01f4730422d845a316a0d8c57f01761ed400d85a3061a0c1c01c81b103ab0ee41bc8c7e8363006c04b8f8b036230b420181d4860f15fc3da83070f220b22186c0bb0f6a006c18680390bdd0c3635a8307a6520c1c73f41b188ea00f43c884570afe230c0d8868b117a09642f390670aaa1002164cce72a864494105c5e50ac102ee05d94050416006c164902520963d74a918779025e4c248678f031fba12d458f8f450a790b2610580bb00360b241b8840d219e0a1412e830d1e62191c30d8f54881b0e747b39309219e16143bc812f0a263c347f384fd0a750dc67a59309219e3bc428c8fca8593006c05d820b081a0dc435a85850ef2006c1b8845900be18c498490cf07fa090430a8f3f025e144c19d82c88c2b433c9718253173a2ea40d490e917220afc5c5946b068e2e0a206d469205e16147a587790a2604bc29d923311bd0ff61fe8fbe86e300e4808420b86e2082c35b87910f6a006c1ce828504ba1864a558c9b061e0a1412e95bd17f5082e1058371017618547f983c1280a4c2479e8ee318fa386a0d8c475007a1ad42bf84630f22232c461868b122622f42f39217080210b40d8420b81761ed400d815f04160dc435a857f0f22339c228805703520e7464d420b881a082c30b461b8832075230bc3710afe118c05d8039280a53cc79c8403013510361b8857f0176017c867835f078200e4984861682bf1ec4a55815e843700e46df803102021ed4aba9113217e3fc410d9503110a52acaf643718176006c1b8840d073a433c7f08247280a4c247b08f070a2a04ac16a833b238647ec1b4440d86e202ec00d840d041650149848f4f09f3146477a440da19e501479a833b025e08f427c43718176006c1b8803920150dc605d801b081a082c1b8440d8036103430ac039017510368678fc286e300e47fc40bba6520dc405d8451200e006c8258e9904be0c3495e8f5c81770dc4994840d0c2a1adc3c882810f6a006c1ce8619295602ec64d461997f6550c5e74615881a0dc49948ff3219e3ef41e08e790c271434303440d86e24ca400d900b219e3f8400d84510a0a435c783437186e24ca400d8613081a1854a46825d061a392a30ac07d081b006c99490cf06e2184c7fa8fbf1cf60f04a46840d0c0d184e808807d1d450dc630986b50afe1144867837100fa435c30a87910fbe225c4a146159cce141471843718c2615fc228932906e239d41e0877921ae185471743718c261ad486793290c3218c4134837103cd18662bf84511f720f0486b86179d9e1de430ac631096a2cf2309c57f08a2433c994801b0c26185473890d70a0a38ea30ac57f00fa184e2288ff91cfe523486b8f430ce23ba2308cce72a8631fa305d363206d181e23381bb0c6209a412092548c0b02bc5954603803617bc30184f30f620bfc17882271861180e00d85e50ae213b427b86288bff339c588854d19a117f682f8ce289574a0c25585fd0fb61f2467e45fd89564a0c64d87c1192d17be0fa85ee8bf315ec82545f58bda2fc22f7c6af0d92402a25ccc73097230922f2c7b10f560bc437a88d48a971acc2a5448f88ee123a188c0390621010e15780428bc708ec5b540d98e9203620cac24303290b9617293fa8bc31b5caf9409188aa0242057c41f015d173e2cd87b88b871d0446b45b58b221be22d8c6ab16e916be11f8c648b4b090c53a45a188ce23aa0bec30102f9165e2c9945685bf1bdc38287868447088c8cf82de89ab025c7cd426d8206141a079c26d01e5037606e84d48b1f163ca98857b0b123e922cac473006e0a6420c803f29e915a6671856919c9163ea988e171f5516062c38ae28ae3339c67287bd18fd006e867801a816302c4abc45698f6e339a2b1c525193115865ec856119d21f6464145618fa61f443e58c808ab32f34a5c8ce90f7a320214cc7492a550a5e1ce8c7e850f156414c8297050e2f3a2acc55916ee0a3c5c84559853e0a4c5b7435d86ba2c1462f435d8ab20d741a98c4a8ab330141a68c148a9f311467d835318d114966048c47068e31aa1c9c39707261a7a280c7a10b32204a255d28321be338c3e18c7e873312ac1cc8621246d0e6656c861715a90d3e1cc8b7d0f5e30741a78c4e89e732745938cff0ce61f2c64f4399873243745be44238b8e108a250c5c70541) (ReplayFast.packedGroup 6 0x53f4973415b8b3e040c09f921524c206dc0ad9488835f01ac0d281dd035e094603f8468835f011c0ee85790a1a01ac0d2825100fa3aa40d7840517a23a4a0d7cd2f1c0e08a471c813f035d094602381dd00d60694063807d1d5215e42cf83bd169a1b2c66d41dd80d6069474d81dd00f23e9a0eec1a520a209445e88e091c0e0d6c0d7c05501ab040c2cf922d035e06dc1d4919f24b6077406a959486b704fc09d83119e0a3d7cb338c5284a33f7c5e89667114d06961ad8311018e1004128831100fa011c1ad80c70272143436284572bc24eec462915d26b210acab841398d8a115c7468d1d1a3608fc3be8b3f039a241472290b70272069409b8e30880301fc03e80972aea395a128c31100fa0d6c0638251008d0fde201811a84a314343628457077a10041fb92c5123e096420193bb118a21bc12843f7877a2d341fb44018a1a1b1422b82231f8e17041fbca6f26e1088e2868457078610249ea41538206435c09f938b086210dc02a838d11a213ac0a9921522ce0e4c111925a86b70c4402383298d8a14341e084572bb5092628482490a0d0c9643f886d255d0c460638047064a0c441948f910d7e092c57343298a1a37841948e852aea0b9480d806520520f0cac143298a1a119435f824b0416004c215957111fe42ec9a543119f9214341de86bf0b8229bc9b8846308ba1194814901b1d0a1064188432580d6011c192850d0d7e16fc1948e5b0afa0b5a192cbd1008e143403583291d1e117419242ff8b7e119428682fe8653143423283258d7e577217fc3c126e10b7e09b826485af0cb48bc90908493129406e40c78372031c29780c705be06e416b807d24a6048c97a9385007639bc71c8e4d011a092216fc1b9008e031c16b844f0d8a107c90684bb20da03ac2d680dd0a5e113c20f80eb0e1a1bfc8368b41007649ac90692f5020630c4960927501e207fc8738033044e0bc41949167237a473419f852519362c0c2a68c7885af0efc2974251847e4d640099348818f031c1288fa7007601e474d42c9806e129c25285df004509460639253270a4bd40918f051ebe02341df8fdf0493107c906906d095a16dc2b6420b8c5e4db459f40c78d7e031a0f9c1cd1ea5031e063841f02064bd45e883bf241a41b40258c312c3a12ec2db803501ba2fbc28385770b3e3f8c0688f62818f1afc06381b9889e4c7ca7f90c5246a06e4ad640c7808e107c83685b70076031c232807909aa0f0caa3403b883e41b490690c524a600c48f592c103d2426ca0781ff23fe00ea0dcc1e90371069e88180ed15c9031e286906d0b6e3a3c1e1845d26e1011e02381f3201e14e408c80c701863fd422d840b0b7e0f0435e8dcb00f63e1c3dd8fbf019e3b9409c95891e7d033e25a8ba5255d031e02381f3201e1af4063925325ea048c79f90c50a2608e40d340c7a01e3e1c06380cf1f0d07ce023820b00fa09440cac195205a01ac75041958d8a065474385bf08161eec1ad9091120643241e992af095a38dc09f838d00a9065603594051bca3d2c0ca82e528d207ca0cac6c5077a0a5c7e58a6f0492302c817819527c50946023807d041609442ea8ea084a3011c03e820b24a64bd409182c91c96144c20f825085931754105419584b2065214bc5c10b7e3f2a0f0c03709ba035c0f0959884eb42440e9d39503a5082e023820b00fe2b7a105c06b008e082c03f8f928417011c9ff852e83db02a4421853c808f401c82486bf008e18b40f69025078216fc0358e9908ce092ca0c958324b223fc28595231e0642ec24183370e0d07b633a900720921afc0f691c9089e082c7ee90e7042a17045b09063272e33bc2f6903684174124803844f283223fc45f86750d7e0a5c3b0876305c2114c2a5825d0de240dc7ae847509063a6413e84bd00f22b0c09d8fa483db4124803941911fe22fc3be86750d7e09743438bf9206e4ffc13e4047a092401c35f8047204a16fc0358e992122240c86484c71e0607b47ee85a70c1507b684889032192131c78180791f4a03d409f805511a20e342019580808f07b4825900720921afc8e482751fba439c10a85c116c24244a5988ff041630f4456844f22de41b474c82d705aa4e5c2788403008e40dc6798aad189a2e3213ad0490d7e0b2413a8fa48593113c03c8e9908f60b8414bc78b21c217641f2420b889e11ec02c82e1177a43848b741eda096401c82486bf03da1df41058fdd042a17042278b6d19ea02fc62382d524d63c0a105c20b200e412435f8275967e23fc85d8e0505ca4bd474c8f5d06764182105d0071f4a3814701841f2c5e01e474c41eda00e40940358e9903ab412481285bf0d7e1df41259091175233d447f8903077a07b40f488ad2192071c62384c71e06365407e90371562101c5c68485104106c610a8aa08337066c0d882ff03aa1ed40cd85a30aee11120cdc01b0f6a07542f7819b0f2215ec164419b80361ed40ea85ef033606c42fc820b052e197c333827522de41b416f83f709e217f2105c01b0f6a17bc20081b08337066c10582ff0361066e00d87b50416449420681d50afe06c486292530cce0c9483684f109560ee40cd84d90bfd0dc622694ff2b5a355a17fc2ff0cce431217fc32509d641b2105c40d03aa15fc3da801b05fe0ee42d1820a85ff15fc0ea840d0362006c222840082bf06c422687b50036))) (q (ReplayFast.packedGroup 6 0x14cc0da829d0b32040c9d48541094e0fb47418e4507861154ac444a7894e16c67238c531c65129e25384e189c2162e0138b70894f1b2c22a83c31c7238a42df8b9e853b102414e41b5821e14cc0be859902064ea45e892dd094e0774268802d036a162c7fb8ff91e72144c40d458b805a077422d8571269e22bc45285290aff4abc77345719dd2314c7a144d19fe23cec6298ee0836b1e842cc832708ee116c0ee826f27520f0c2a788af10a622942b88f391dbe4fe49c781430c564ce40da881d09a115c61e192af1dce3ac428988e528c5153ea0a924f1719129e03e817c853b102c741417d821e05f429c829d00361144a4690cf2016435c79e8c7d1f7a07c458f8ee3011a486c94c429d8a66402496e8e79053a4bd40dc90c51e7a3ff411c854e8313040c20f8c3124ea41b40ff8188853b40243be8ee31fe60a7479e85130b7e0b7a14ec59902064ea20bec10f02fa006c228948d21ae0a748298f63094e3c2214ec451219e435c00d8599053a15b62288059219e040c21c841f186249d433381ff17de241c11344ab895640a22b4ceb71c6a3c1c233811c853b4b7413e8bd1094a0a242f686b305022fc42fd90bf006a444a0bec10f25ba05f48288e9f053a4bd40dc8f63207a15861e184612b110a76815829d1e1241443c4877d026e15847b182658a2616fc13245619e1204dc09d86bf15b50a7682893a3027e3d8c3c4877d025e2b6c149829f053a2b145649493157505f61a7817c8aab3be475b8e350a9f11840e6434f877e55020c4cbef044e439c483417d821e14cc2cc810327522f4496e854102fe153c0c491c918a205f425a81cb20721afc2df834e82fb3c1435f85bf19b605f4556454fa04e3a147a4901b0d7e118428983c3041506265e8818920723be435f85bf075312d41a7cba5098d06262cc889d02064ea45e883a9102220542a787a511c21d4c576834f0aaa08e46d4840703110ea61d483af0aaa072e2038c531ebe1afc0e545559e0a352c125877d24b61afc2df84072b4e2ea467a81e91da9153e2cc81b52476050c7838575235a3d82299c1030b324c4c86b813f231a142602a80d504ad1366233845f1d1d05f647b858c821f2f440874117806e09f4494954b0332045a08ec63104ba0474a37410f89b2007422880590472015c09190d7219e523400d810f0a7205f40ee81b7836e14242a78532836f06dc7f8454f833a3cfc2828f388a673b9476f8ee11d9e15e441345099ff23ba4808850520050bbe2bc8532821f007422890d7219e015c08781f909b20164a46801b241a10e420f85d505de1b2c276927b0cce197423e81a9259e12e40e785250a9e1834648410f803a006c42884d908a2015c09190d7219e5234087845100b2015c86b90cf291a08e409181fd0a1215342aa83c116923d1a2aac63104ba33e492a8fd51e5a003c395454d8a2614347aa45098472048c1e1819d0a123cac0108f4a8a1314143238f3083fb054c77d8eb51da614345a48cf882a7067475986471d5d043e0fe810f02a64082087c10f080a14146298f66821f3f3c0878f4e8a0b15e428684050abd07f677a8eff03fa3b6a26cc01d08a2015c09190d7219e523400d84f117a2136227ec33b27d913c68058fbd1e7a3b8c0f895230c4d1366234801c897b3d8428c8fe089573d24253c08d28dd11a600d885108a2015c09190d7219e5234234840d20a640f42f18fe288d3214414484a508d240947ee84231e05129680d8ef908463f4a234c6b30bda0824201840729e63d247778e8518221a82144d0291e0e108c7f041b79ffe3b84aea8f3a82a741042ba8eff0af2143411440c7880e4abc9498334808f20c457c401d82a6031c0238539003a3e240db900900f600ec73e41b7a01201ec1e3401d881a402408c83c71fee00745e89000803b017c2bc850d080a373c2cf810308d23d041448ee7027e485402a922d036e03541d4801c88d3040c6e7813b00aa48b406a84e704523b9a0a9c4a7008e11a40a980c7037200ec04b807b08ae494c0918e770a1a0f0c25244a782a6031c234804700763e1473c81b91ffa0f0c232850d24a6048c252d3672419121603d8e7488d311a4aba8047018e054c23484a5094e01ec73a840b0909129e3be8f810782129c9b18f8b1d7e04dcae144a79f0210643a886bd081616fc65f8c51195d12962868f851fe615f49b18ee3026616fc1504469808e1434063811908d215e4252806b1fe20f0c2538ff91fe20f0c0ee85b0894f36fcb1784030c5e1af466c44a582a611a404b8047018e01ec73b888f090b517485b88c90d7a55fa234c153018e011c7fe80931f09054e0638539081a054a222c403090e2ff2206c3bf02f91006ac48f3882a7011c06381530a710ffe0928fb886b704fc07a88d100a9054e2cf81530af22f440ee86bd14c609263178cd883bb10242058ff082a7054c7f992f503723cf47fe83c308ba56220bec1b90b3e040c618841f2582587401a8bef0491054e0358bd11ffa101c73c850d005a206c80581030b3e371c1928ee321ae04fc90a8153086210dc9168393003b139c96a801d02f9074e3a383fe835f074c32c41a580fa395a063c0c7008e06940d79035204e15e422b807f00fa3e5474494051e9a00c46f490271c0e2f44081859f203e444c20486cb09162314429815b1de64fe40a195ed258e) (q (ReplayFast.packedGroup 6 0x1b9c6508188817f02fc0a994050002043c3da815b1dde07cc00d81b483e7378400086a50dce409c172819b1f91056e05f92dd02b601aa08bc1172589056e5e8846882a7000427f93092a6e4bfc0878de102b502fe00081530d4a006ca4690cf08a2435c05f81b589563bba05fcbd1047a02fc14484a5034717b4203821e82a7054c7428bd1203611841e190271bc2000427f86a5021e1b9c0c48eef03363f2406a958902763d220cdc24b05aa08542e082748313000408784ff027e14220a9c15300021b9c08784ff0d4a062406a813b17a22244188824b17a215542c581f281ab035402b4189a1ae04fc06ac431086e015465080d482bf012c0288035044d054e00086a517a2095c11e8055027e054c7358fdf1aa22c8a0a9c4231e0a4e345ab410f8dd6006c37440e78de61c042619432819b101c0fd40bb9fe6402c73c8f3d1f7a0f042898606800302ec066800100360dc205dc0cd0002043c48580ba819b00040af81892516039c000815f019a006c087925325ea4e1486281230472054c73b90031e763b8422d8513011a2d249c141538336054c0ce8e4282a700b4a65840902a5066e1e18fc31cfe3d0c7748195805a2e8a0a9c8b1118e4eda073c0010036043c3da815f0bde03347fe900b01ce062473c8153256a100c10f4153819a3ff40c48e79005a0f0c0a941898baa057e00090cf02be000408780bb25ba033400d859308a2523486b88e503123fc479d8ee10b0a144c27e41898312223c296418983121ad413e858504d22f920c4cff91e86127c774415f8002043c05d92dd019a3fcc7fe8e79078200b40a9c00108a2523486b8556819b054c2ea800102a64a2c000864303122cdc00d810f0f6a054c2268103083e10e406686290ba64b0461880350eaa4b8411382f705e24a742a982870cce13cc0af82e91202159413641898002054c94581950002043c0a981890baa3a3c73584d90bc506560a98195251600020cac00102a6017c0ca825f0036043c3da85ef073a040c9608c31006a4b8411385f3179d065600d92f5270a12f4783418980363a7496e819b2095054e00090cf031201f4000810f01764b7400d8451291a435c02c8239032a11640a9811d1c8d054e0a981a3033a39120d1c40528cd06567388e3b0a32393a0c4c001219e000408780bb25ba006c3da8451291a435c162823d04fa02fc2b48779096a12f412f86b717f22f848988cf0817f3a7472484d9023900061a78000810f046c8d3842d23e6122a000c1950002043c0438ff7078e1de43da87890b0a116c5e881dd03ea026c2ad8ce5197e3d0446284eb114a37ac2bf4001810e043c3608195000243cc3da80bf0f122a142c2820b17a206d42c9845b03ba3fd4aec848a817f043c0ca8001010e2f447f884551f7243cc36087b50f12093405f84030b82038a05fcfb906b63b7c0bc82ce8003043c0ca81890eee1ed43c481c7010e1b040bf8bd102062ac40ee8585000233942c995b080031b0465f858519ca122c27b84eb09be23144618cfb199e335445288ad063e12bc06594bd093a211462385bf287243bc67a800109960fcc05f860f16d90626043810f0d821ed43c48777031106560878087032a068c2c28bd1203e115403e8e89280a102404d8f4c8347043c0ca839d0f6a1e2497f80870d9a2f44448840b00fa16143bc855b0136339464c88c51c9a068c45291c5012a4abc71c4195810e043c366819500fa080a0cac087021e01f43da87890d9a16143ba8ce50b260ca40ca420b8f6a1de43c48ce48407080ca7992dd0806065461688c522ba1dd46ea420397a21b3474185850eea1154101848b118a45746ea420397a2078e2048e8283ab39a471985cb075106d66df826f021e39d496e82e50186086c7fc40e38d821dd4ae5855a810f06d4804810f0d7606d40bf9009021e1dd43da8789010e20cc4248ff302062ac4071813715b604ec1328f3c8397515426341b5836a075408787b50ef21b2478281370f12409c56d813b17a2072c81c41d5821e1b2486b843501ea043c09f87b50f120e743bc8adb193204bc0ea8f5e836b043c0da81e31dde2f4480d83c30eea1b0c3da88910f1204dc56d813b1e92144c10541e3836a043c3ba81030d86435c21a813f0f6a1e241ce8adb193204bc7a481d5ac92078c24141b5836a4bfc5e881d51d1e162c71a41d5821e1ed43c486c304962f4444881b525fe040c17f81d50b264ea40f981cb0aa906d609f805507822f4408786c30f6a22443c4835b0eee2b6c0c4838d09d63394293814e831316fc1de8cf482fb15ccb13414fa6a223fc6ea410f821e05f40a781890a72494c09192f525ba0efc0818593241a107c61892c1097641b45ef820317de141c0da8643166e089c4808567218506d603e8e5107ae3aa20c4c10f029e16641df856d0311053e0a7853902fa043c96e8bd10206164c9d4807d1d1a3a5c7288405036a13466298e3c836b4b742c98103275239442898bd11d2e115474683c10a72435c2288ea90d8a576a0a7c10f0b3205f496e8bd102064ea40da801b08a2433c86b80590472053c14e852d052a3a0c722819d1d150a5636585b1052a07ec7208c531c59053e22d807d03ba129c7f88ff9029e3ee2253c4d10ae20fb62f686b1043d06d6087859902064ea45e8817d25ba14cc0da829d0a5a043c96e817d17a2) (ReplayFast.packedGroup 6 0x2d0487380ed0dfe24c41a2869b0bc20e5c05780c9032a1de413184b919861f6463a40c98efa0324131c4870ac503263be84b9198631d45528bdd19762c2436080c9062506561e18fed1d523c4c0ca8f6c844f143413240af815e1d5210bc33b048a18bc4378aab00c608ca08dc11b03cd081e23c96450d0d00be0178155807200ea08dd4e1030500be188847f023600bc0aa809705ea01fc9568e7e82ab4ab4000402f88fe00bc1038000805f116408d8311012e0eec10382f5042e0f0c03f90cf218a345c689829d0d6217b41138e6504724d5c46288c303764b4418e90fb1c5e124443188ad02aa143c1318267004a00ba10bc32b012d081e994811b8622046c04b847f000209ac97a844f2632107c2d581db01d611f427241258806076a08dc3110b0e049403f807b218a494c73e8e7f1cee08e4091862d0d56102408d41258b0e0c44092807b26323a54753843308aa05a2092c1250d5601ec0b2412588b2161c1889319218a494c11c812300f604941e183171cde34a46968207037617b42048227027a18c487d9399118a230c71c826704c614442878863115a009416a8155005f532c0e885bb0b8a00bc10b8874862f18b42c383f706c9049622c85871d2639a418b840302490c5e749862d06850c46209906d2b5a5112180c51b0581047611e811c85ff22941e085bf0d7a0e2a177c3bb0a750ba654988aa85cb00ac5d142cf912e4972162c58501350aee335853c856b114423c838702d648249838074815704f49ae8055086a02aa14ece7f1c860714732429588fe116c22b80c284f3171c799418986760914b2940db8c5e062201ec03d08ea24a421e80db06720c020b7c6d7076214040b7939b04f20aec3a982010b2e58e2144c4d1074d06ce09d81b2843f53f41414203889e11cc208820320da0fe410f41d38e92074a143c6b1092d05963588ea6822300f423a8929258a552c2ae816502220dca0c4c1290a2609140c4427b826a04bc0ec427588fe1a94360801c84db1a9400e4265881215aa113c4092a51087e91e85d901c9086e3168269048606ec92a800d24ed081e73781c51c99080e20883f083fb4e3c45741f39eae07cc77e41ab835621c20fdc77d026e07d612680868313062419641f3a6c23f5a0d7c2d5035d0756208944520da113c238837f28e9073674a801b1d2507162898631163e09048578b49111106de09b8ed0836b11d401e84d3099e10f20d8c4350905062619d88e882e309140e6415f848a116c0e641538efa172c9b48153115610b4aab4153a7ea4da209cc3850712543a08bc4790062114499581712306015c1d9827b25ce488410382b482031df40a7400180464ac4080802300021b9c18b90c482030004087801b0046040c20f859f02021e8423b83bf20da057c0d385ab21ce0ebc3a991710d450406000810f081a008a05dc5c10559008e080801b01764b740118451291a433c984805700b2048c08b823909e24b74a798403036d040605d92ff004604047f883c31fe64b7402f80c308ae3fdca028400820355d405d40d788aa50b206ac45b00d2233424540bb804602ec73a80d500361144a4690cf1ff2016479c8fb90472144c5a4860681ab008c05d8ff301ae39d4000810f0d4a1b9c06a88ff0ae6420c45688cb27763fd45e8815312223fc476f8f39171a4fe42628143267103567fb86a5167d02ee06a801b0176008c06b8451291a435c2968bd1094d035601180010dce02ec08786a501ae035473e845b02a63b9c25a8c5305de0f2c7a040d580021a9405d80d7027216fc0678bd10176000437383c1021e008c27f815302021154ac48eb10276035209cc0bb01ae008c00086e7021e1a9409c8fc12b424324463815327763b9c8078c5312223d0209cc0010d4a008c05d80d70b7e573c06781531d9d040601181531dc1035e0118bd103b902ee01180d70036523486780ba81af008c06b80010d4a40242df80cf02a63b8a06bc40717a23ff205fd4e32141008e0c48139280a00c400084ff0d4a008c86795750202042c448823f017e4b6c37340bf839a359a011c0bf027250140c4802300364c242288057022e035c02c823925ba51a40d8811d1e8d06c608e85e31e55035e7a784f91f9d008e09c9405006200040818049021e1b9c2cf8291258e4f8c12b822725c201543a9813f22e247240e2802301ae47fc2814189827202fc00086a500d6557c00d84512612016411c940525ba53cc2018bd10902062425a8c5305de3d9c79886471ea906265e8848103fa229c76d413997a204e20adc77d010d04e60ad80bf0272006c867807d1d06399c74584550bc504e60ad8001021e1ed405f86a502161b9c0c48891047e01f409c8e87039a24447224189817e056c0a98d470002042c352807d169a399c01281b082b702fc0ad801b08a2523486790d7031201f414e418980fa0a520adc153000202fc08786a50206167c448815b275206240da840b255e22ac03e8573217a3a4a0dac40500fa13820c4c3c100fa38e4ac48e2882b70004352810f1122054c37380bf09fe056c06a81230276062425a81b50a9a102c5a9807d0af23a420dac0270a0a01f45b88ea0831301f471b83291c71056e0ad818900fa07547494189880a01f495790c9118e4eec75087bb1cd9056e198840500fa38e4af28e2c82a7435c21b84310002))))) (q (q (q (ReplayFast.packedGroup 6 0x1ecabf88c5114a50e4013840b00fe0e8c06b40918076033c043847f010209d497f847f0002102c2df80911caa4eec462915d212102462df840b08fe000404b807d26c64eec1868ebe810f11fc97f8081010e01ec23f802f00fe030a043c47f00022b7a040c08108fe4bfc048840b0d7a08dc0ad80ab02be161c122808682bf39740af81d882b738dc03d8ec682a7093425a813702a5005e07a913f21a213ac00b80f725a9038e07a8225055e05a2040c0810123102c35e83c104910206142811908fe4bfc01780910442093c1f1953f2226040c00c80350066480c0f78aed0e6e0b8c2ed89250c5e091417b82f122ce1c148e48081239a0cfc5c980271e1d02462df840b0d7a11fc97f8bd1012208dc0ad813f2a7a477c11c85dd01c63fa20b4c1ad0562139c644916315a60d2c630415bab9e3b5a067c0cf02b655d4035c47f050a0004035415b88fe034614280010a5d033e01d802f08fe033c068800104ea3fd47c0829502b61434017847f00023e047f881dd07860652068c6bd01a103be13880f281a32d1c0b4803901de05bc04b80d1078614342048195a5f655fa0b7cb4702d24a1c0919607080615e40f94169807203bc017901d078605a41f195891e95056eaba848481a300e40178195012d033e017847f01a2056c7c082950b0201ec73a957503ba033a0adc0d1007205a42bc80390d7a00bc3be815b006e10649b1804d042605bc03d82671c6105be7b98afb1d8209340d7415b8d7a00bc04b807b03c607d2068c6bd02de00bc23f802317a2040c068813b23be015411c857902b60d6c2738deb09d603da0adc02f034a17047e381b70812056a0d2c02f04463f1c7768263039103460b78bd10af203441ad8403277623148ae8b3e81a300bc23f80230072024406885c11f8e3b4420481fa81a300bc1118fc701a23d1a0b7c02f08fe008c01c8bd101223f2c80e829708121df412680e30cb240c447f91df249a420c09f813b02863bc49fc8f4a82d300bc7c9807b1d0d03be017845708b63a1a073d287049e1252035c07f01dd00ee23f803b0002039c035890b012e01fc01781dd01af035c23f8001012e161c35e85bf02dd039e073847f0076000448580970d7a01fc23f80011216025c0ef8541005e36fc0ee8ff107761154245807b118a39d4429847906c24d548cc96831e7256540a193f926fa3b7a077c02f0349039e23f803b01ce01ac485840b08fe000404b807f01ae11fc00083bb012e1af424588c5114a42cc30f40e7805e11fc01d80011216025c073807f03b9039e23f80011216025c03f847f00020eec0178ff108aa033e01783fe810f1df409a8086807700ec067890b250e048c12780e72a7e0eec24a840302d1039e4859287049e03bc04b83bb00f6048c01c84950806039c71986bd0b7e11540b7c48b118a46ac8ae830281df093c8608221050a046401c8541005e0f8c0ed81030b26444c201918d003200ac01a9203227a07bcaef9219056e1cdc576814301de096410f85db02de472410b82890b0a156210bc45b00d20bfc41540e78b0e4abc2af90c9084a231ca8d40cf8076242c073809707761eec2df847f1aa21af401c802f08fe1df409a80cf010e08e410b948700f639a41ac845512e6110210bc07b0759039e3dd859302064ea4142811903b6100c2df86bd019e085ca9e80e6842f16fc35e80cf0efa040c11c9627120643241e984ad2866039c09f838e81cf0eb40af8eae8077039c01d41f38efa07ca073c90b01ce093c943849508060eec091816881cf00e44858227250e048c1278221050a046401783e32a7e076c081859322261af40738403005600d489e9219056e050c12c821f01da00bc10b81711c89085e01780d500d2161441582171ea105a63be86bd03e500ee01c8285005e00ec48580970776089c03d835f02d23a0a0fac77d005e01ec09a81f506bd00ee081859304ca435c09f803a83f700bc24581fb118a3cac8d5844084cb040c2c993a90072242c113802f04ca05c475942658206164c9d4890b04c9099e0178039050a099a132c77d0072089c0178265053b17040e4426786be2d340e4426582e23caa131c7792045089e017845508b63a0a107c2d5184107ce122808683c301fc18341d39f2e01fc7fc419580f63a0a072c3b10b6902be07a90d7027e164c01dd18d071d00be01d819508fe02bc00081df005e006c0dc809700fe373cb358e7c807702bc0dc847f015e000404b807f032a02bc072803b1ced039623f80af0002025c9298123218a08e420f920d20da12b42db858708aa1af420494db09150366239917d0be200dc20981d320e2113c83694450bb2036416480e524e607820cac07b08fe02bc00081b9012d032626980c881db1b5c9cd40c992621652057d319015e11fc1358039005e006c22780570246107c939906d29d216ac07580c9058e1bfc3a885a917ee025c2f0858f00f6024423f801b0cea073475082271d51032620f906d24e653a48628239089e015c091847f04d600bc00d85ab01d6439c16386ff0ea216a45fb80970bc2168c2c7877d068632a42168444815f2f44017847f04d6006c0579385089e431495e8057263208e4091841f0a2e076c01581f30d7a153410740af805e11fc135803900364e1422790c5257a4c64081841f0a2e497c601906d02f203ac01982b10546) (q (ReplayFast.packedGroup 6 0x3c1a0f7c00f1e11078e0078d4c83c3003c76241df801e35220eec00f1dc5075e007902883a7003c82541cd801e401a0dbc00f1f0906be0078faa835b003c7a441a5801e3ada0d1c00f1c9106860078f5e832b003c7b0418b801e3cba0b7c00f1eb905a60078f6282cb003c7a9415f801e3cf20adc00f2075054600790368223003c77c410b801e3f4a077c00f1ff903a6007903c8107003c04140e5801e3f22071c00f1fb9035e0078fbc81ab003c7f140d1801e3dda061c00f1da9026e0078fe0812f003c6d54091801e38d2047c00f1d3902060078e5a80ff003c74c407d801e39aa03dc00f1a4501ae0078e8e809f003c74d4045801e3a7a01ec00f1cf100ee2e0811a805f1acc0d140238b8e085447e83d8803316fc69e4017801e00047c2400f803200bc00b802300fe11fc01c8001001e190c59b801b1b32025c23a845100ae045c0888374804711fc01c80010816003c00d802308a2557c02b81171f86404421d934306f9005e00c801708fe003c00d93290002078473f402f8032005c23f800f003600bc74580390002074a00cc47f007a0a1400084e3001e433c022890b08fe00f414280010d72006403f80171ca600ec72e404588fe034401ec01908fe003c00d802f2652000401e955f022e55d40ee847f00021604a9488c511862294ad088971f7d00f623f800f2652000400c8459002e39542c3840b0d62122c46288a52b42433c7324019807a00e400c807f08fe00f401c8001001e006c01781172aea1ac47fa81dd1fe24eec2868390807b01ac00b800f005e4ca473a401988fe000400b800f0c862cdc00d802f012e35fc72b811708a2006401e811100ad008e23f800f003600047c54017802e0066867800e802f01ec00c8017008a020402780230782184c048404f80fa3e1a022d329001d00ee2059673277500664858018804711fc007801b0185006604b8017801e00bc23f93290045003e23f803b01aa4bfc007828500020942007c47f01aa4bfc01d8017008a035423f92ff009e00ec0078b471d26101422a80170b0e093c9438d2f02fe0f0459b802f011e38e407e948722fe02647268019006a00cc881851301360b741858ea90bc20d440b28e26811f11fc06a92ff0076013c0078b471d26101422a80170b0e093c6978221166e00bc2dc94f906a21a94045c2b901de0afa027c07b002d003e00b847f01aa4bfc01d800f008b01ec73e400f802e05fc23f80d525fe00ec0178587026a011403d83491c724d8c74983bd169a599c22a95a12192231c2ad8ea9001e3934055813d282d003e23f80d525fe00ec74984552cce00bc1a495a12192231c2ad8ea9115242dc4519083115642bc2c3882706a204d40bf83c10a26221c177862b009e3a8497b951f001e0d541a983c8809f460412c81bb04824c02022c03b08fe0354017807b0692102c06a858704524abc21288ab29f221a416540178216005c07380450832025a022d2870246039c201824f0076088423f80d525fe0f8ca9f9113003200d490181ef0e6e0b8c49282f1056e0a0c0768045076a3ae4789845b0589011606a803b096a314c9578f6d115242dc61f4017821600ec0b48bd101c605bc04580170d8e3c4c8ef8efd0276013a00bc6a500762cdc86b835b027e54f400b843123be0a8c02282870316035a027c03b01aa102c23f92ff166e38e475c804f2b421b1c01685131146039484181512375022e06a80290076102c23f92ff05aa4abc25a813718a61c7445588a3115221a4456883f015202240078009011e022c0ad831b01d2211487784890452109428684c902be0fbc8e28159207d05be01d80d50816040c3638fed0b3e49348ef816f028604ec26b41698076035401780971ef610649b183bd095205e4764840b041d038e01d847f01aa4bfc5e8840b01c605a40ca81a1118a122c22c845508b607320d0c0d500522294182419597a2040c23f80d525fe00ec59b85770af216140b78efd01ca00b471c416f86b604fca9e9621002d03967858f132522076c1e686d701c905a606a802900762f44205847f25fe0b5425a8137255e314c38e88ab114622a48648869115a20fc85b88c7015230fc9dd8089001e023c045815b063603a442290ef0992057c09d91c523be056482b415f9eae2e34726415b805207440eb823924a209e2071cbd1005e0ef401d80d50816040c23f83491fae116c0ad8ed906b604fca9e801723be08940718fed09ce161404d827882b711fc017803b0692116c06a813729f2314c28285771e664ea47f2410b807611fc0008f8881ab00bc01d847f01aa0a14000926481ab00bc01d835703422f4406a40d7a446435c07a813f21a210dc45981ad25aa08741c9938681ab00ec0178ff7021637a459b810301aa093cb2340d5807600bc7fb901f08120d5c01683c3077a3f3406b903301aa1b1c81a91df027e04ec7798ba31e99035601d802f06ae00b41e18ff70216056c81685792776336446188ad282a035481a87890ef2082c65f8cf509ee180467d40d5805e00ec7fb815b205a15e41ab810b0b3e49348ef8143125608b406a415b805e00ec0858b3703b6164c07290350b0a082a072c33301c9035e017803b07da0d5a067c6d721a617dc40940c380fa3e2a048c07d1ee1021e3bc8538810300bc1bd403b807611fc06792ff010209d404380910816) (ReplayFast.packedGroup 6 0x5bc2b0815081270f0423295bb0125022e127808a8127024c0b24037806e0a669fb801a852b05c479c427387e60f5202dc7750d760e4402d865883bf17242de853f0a7a0a54288850f1175072e0a980e282fb166c8b540c98f421b5c23b869f103a58e486987532b3500de01b80c902fa072c0ef8ff702ae01e47ca41df806e03240e581df02fa083621081571f1e3e041e18461089651e4a1186bf1f263e6428693cb029d077e0be8421089651e4a1181df00f23fc20efd1b702460f0c0ef80791fe9077e31780790a1a217429c88df237d072e01b80c904e605f60be800107dd05f61148461045a072c10e877d02e205f41f181ac839708b40fd820b0452072c201862f0efa09140be8221049e022c35286d70caa088c3c488ff120a16241cf8b29115a233c3f0860f2829022e110808a8397039c3be817d87960392064c0c904e605f40e58ee702ae01e476441cb889646dc83e8239024610840ab94792846422435281cb00f23b1c0cb8ecc839714e477281978b7e17420bec0c9006e09cc0be91b70246112c210815728f2508c0e58f9f1f5a065c7da41cb80f2400459d900e82fb032401b827302fa12d483e8239236e048c225846d0842055ca3c9423092615dc0e581df1f3a0fdc7d141df804e16fc2039139085a0a820e5c5391f063e1c0cbc407041905f625a907d047246dc091844b0842508c84486a500f214e43ba933f02fa239a065c62f26a223fc32840c9819200041f68001062200dc00080cb09aa162c00b40f38b6e072a065c31f004e1df412280ca81db144c0a2890e819718bc2df84072b6d032601b80c90196099c1449667255e171c45588690305032e06581110166030a065c5bf019612d40a984c7174a042c6a888a30d4a1aec45680d50b22153a059c4070165032e2df81530efa038c28682de80c7168c2c78be700c62c52064c03704424a1c860824f024610d40648267050e009c25a966707aa228c45488ad216e2e3426280cb050658c413c8c53062a06841f18274819708349a1827901da09d2064d2870246093c11083c1006e03240ef811108c218bc2df840701e605c43be8245034a195cadb83e311fe240c482800503c242ec45688872192217c1188b8d282a14441e982590bd6170c29182b70292032c0cb40f38c5e044423081e304420a1408c850d29ae222c47f88af072250540f785e70dae178415c80f3057d033e317838a8193009c07384031ae100dea2783f107ce0c141de8037045a03942e08bd1043a0cc45e883f880ef01e413a4037877a00dc1b5403f86560cca01bc07709a611cc20c93f3007e1d44485803705320f9c18283ff04ce0a0c1448bd10b8e03249e4804b04ea137427480cf04f2160c25a8cc687ff16fc5e883e7060a0fe603b84d308e610649f9803f0ea2242c01b829901924f2402584e9019e163c3c4877d19b90fc6a2783f087ef16fc32243f1968e0fc21f9c86d267d0fc6000890b07de0fb4188862f078216fc26388ab114615cc42e90bd03990fbe198821c87db09d403c8264816f006c2368449069618dc61384b3016d0f669bc90c4839f46440e782c087af100c62943cb841e0ed40e443c98d4a1b0c00e43c78eea30ca1ddc1ad0bba062a1dac5bf0b8203921d7c227035a0eb62328170875303a42b08168874f1aec2e843a38b7e56da1c9c7790efa3ed21c8c7750d761942082c44f263203442e0877d039216940f0833b02090e3e03c8250868b18dc00d846d069650ac1a294d0871b105c93f4139812a04e409e8b44871709143bb95b6816718bc2df8029048606ec059912a87132d740af4387a2f24cfa1c2c77904f10df623b82fa86f706ec06143399f063dc419c8f8086ef1acc2fa428b82363b0a0dcc49b0601064e86780d1065206e426a417b858a361c233827502f61ab40c9821d07820a2c06883752832560c47f850b21760e0a0c9c27508ce064a1bac17103b10dce0a091b686570514195430188d60c021b8c46b18f50d869658bc686bf4b4c173873922dd0d66223846b082a24021a9c28701b605920f8c35303e2089a1abc5cb26d20934ada43558286086a1a9c1dd255a083a1a8d4190efa2bc21a4c1370691008e01480228437119c10d4117a652045a0cdc6bf0335036690080d88033101c00c42eb88be152a093c12705d50d3e845801a86971b4400d4349804e14c21a2c44d09b5082622f8208819b1acc06642e185c21e0a19fd179155d0ce6016929086670ddc11b41278892006a084c15f001e05140938108866301e4131432b829a05ba194c45f0bc50c7e03c80ee840b119c35382430a8506ae09882d50356079a084c20502110c762db811a83e3039434281ac801f003c0f8431b801e147a18bc00f09990c4e00795228623003c28e4281801e0a02186c00f23b50c1e0078cec860b003c5894303801e31f217fc00f209d0bd60078d6c85df003c70442e3801e37da16ec00f1f510b2e0078d848593003c6c442c5801e362a157c00f1a490a56007858c8513003c7ef4287801e40e2141c00f209109e6007905084eb003c7d34267801e3c12132c00f2011098e0078ff284a3003c8054249801e371a11bc00f1f4908b600790268453003c80d4227801e4092111c00f205508760078f90842f003c742420f801e3bba105c00f1bbd07ee0078de083eb003c78141f3801e))) (q (ReplayFast.packedGroup 6 0x55c0009329257a06b40c4846702e208b2111c285006d011e13480470e0507ae128833501dd030620f80fd03d61304028927501820c8c2a242218a1a382a108c0631f4100ce0198f96841b014427d862283f71084b1e401d8dce00720eac90b02dd067e2f483c483231cfc3a083f505c5062601981d682e7228c46f82bb07b505b69a78407087d059e0928c52829f0c3cade4139a83245e4196412983e60674088410f85fe068414485130676442458f410da656089a07fc2272ab206b2075c2dd283209d2074c5132b05018e01980631632018c0199385003603ac13380e9003603ac0d0806300660efc28b828900560f6207bc00104d6151a075c063000200cc03192b1006609ac03180332632431422780e90036107c618851707c203ac11282b10546069c87386ff233e1a6c2f083970efa190435d83a881d3018c97a803281bb0f9ca22906d097649b487385a90b5a2d3c5b480dd07d62d6206cc62f26dd02be31793b480c7018c019873d015e00cc16280631b0e075426a802d08c20f0c227837f003609d420f80e924d609dc0ec81e1103e0342057c0f70066107c031890b00360364227927306fe0c4403c887d049209dc057831a81f7113c07440f781b2018c019844f00f221f412480e881b300cc03180d9088e106c36c8adc81d3107c16383df06fe0d9a06cc03329d600cc031801b083e4c6422785ab058d02deab4933e80c702dc019806329020dca05bc03300c6028420d846d29a2549ca6480b707d241f4277805103d2095a05bc0b724020d12031c03326f6018a064c44f21ce0f92031c063003600cc3a8844f01b24e5a057c07904ca0e24077406380c600cc227841f0036016402b8239024602bc0db823704ea0f241e840af80f2099407781cd07860c12031c033241a12fc25d841f20da113c00d826b263253a402b82e701d6439c0d386ff0b5a2fdc06e82f104e2178446a858f0b46141c05782b900c502be089819f06b9021e00d822c806f055c00040338066055c0198001006e021c0578032817318bc3be84650a1a21749d388ff0af609b459f40878066000400d8037006603e4043822d044e54fc09f953d21ae03942138239086a088c3be862f037614341d7857b2aa2595425683370a6a3d1411a4087803600dc019808701f204fc21387892a7e0d6c1de840301720a240d082790b8e04bc3bc8ad681731df42df8ad7025e0eea043c0f9027e435c21a953f050a0464273932f28da0bdc18f80f680670a6405c94790172021c01980c91f2a513c10640c9819201e47fb40c985be01e47fa8465052902e6043803307dd02c60d6877d060e46bc0b84087806e01040198037045a021c05880b9035a242c2b082288173039423b821d041607ec116813d275e146c0b3848306fa093409a877d086e03241118789161a0e7c5648abd15a20acc1528d3b0d3d02c60198037010e08741168db1035a144c4858229078602e2043c037045a017c05583ae8067021c23b803300360d2c22485508067021c019947901620fb448583c101d2076426a81b70a261df423086bf029d03a61e0807902be03bc28980b988c25552058c03701620ef428d8095027a047c07e92df017a04e45cd949525b203a408780b904ea04d41cc40b98b7e02e2074c5910f42203a05cc3170efa3232058c037027a017c925847705f610dc9d7816702da146c04a813d023e03f413080fb25be04e45cd80b1021e16443d091e9070102c6a1595950616467c17e80b921620842056c18902e100ce01b8041010e0f04153803304ea068448581450a2604a414384610676043442b882d085e2be43158259045646041c2920e811736cc4848656806700dc020890b05e6242c01b808b0dae1e24020830d01fa017c0c8803306a61624074403380821a9436b84610efa03f448582850232017c1d484070b120e7cae783310066320c5f680ac806703f4485847704424304073824f22fe10d421b84eb013202c401a803302e603fc88182bd233d022e01b80411216022c179c1d90ac21352045c0371216010407e828502320bcc193808b0b7e0cac08581650efa0cce19d85a4865716fc1de84610656101c2a788af114a169c198c17103150cae3be87890752162466e42f380be16443c4877d07521aec1cf8ab1193206045f68b2483234a1c1de85bf152206040c7819115662b1c567859117d90a9e04380370a3604f49978095023e0bcc48582a685e711dc485832a854f146c09e932f012a047c07e9487250e4b541a082a705e6123a195c057086e0d049788705160d0c7e13084eb1695024e1e09246810f0a64049844b006e0104236805f084203f48db907d289e425ca11947d0156048c88e83b904721a941768175063e021c7c48fb51f3e0e743bc840718e90c7e02f8037015605d40208087063e0cac1c98f9d0b7e101c659432b8b5e076218fc539032e3e1a043c5b300f2021a18ac6d528a10c1628684650519024e04983ed05be00fc1e08305002e08dc0ec84650a2a18bc11f825b24c649544158932860b0c1403c81cc860b0b7c232807905df05c40af42df806e017c0554093806e017c9b180ab007e05d404986d70b46163c3c48b1505731df41c2409380be00dc055830d012608dc13a83ad03b1024e142811901260bbc14181a1050e43b442a90c90b4e022c14440938126) (q (ReplayFast.packedGroup 6 0x9d4867807725d2048c9b18013032608f409240a38c86028c111802a814700ac03c803b02f6004a030c093045900ae009805f0502119c03081cd002a05c4015815e80c300ec00984670a8201840db813f01f24e14974826304ca0f040b880b90632057a030c54100be018c13e8013050200ec233817f029a02ac0af800f02ea4d8c0b88ae908fa099422881ce8077004c233803b0c8601840ee8015039a028c06b863103ce046c43b85b7012610e413140a3a19e00ea030c03b00020184867807780f20342030c03b0002004c03c81e100c201dc43090bb03cd01de03b8423043901de2288215076d01860098841215e079a01dc0010026119c01d826505de0184000803b04ca004c02f8281048a2cfc0158dc304d90186000803b04ca06dc0ee8905216e51740e688ff115a004c3168467121603bc1e180ed02be0014031840303d500ee03088ff120a42dc03b88bf0026097c316877d00f225140f081370076058c11b403b9052119c01d406180c601e4075403b8a1a533429d800d0a9201a201bd32110fd00ae00980051216100c8c280ee8027018c051862f00c600ac01b809b0076065402f80130efa02ac97a80f903ae55442568356805700dc00a802b002500de031803703a606cc16e838f00c2018c01d81950c5e36c40f9877d048a039c98c840303ae009c1d1403780c2018c01b8063007606549439319027a075c0f983250806039a030c063014900ee031803b00c2029686782fe80c3018c03081f3011a04b405281d322a2216c232803b0c5e024c0c493190b5e0942052c06300c207cc0d9801505ba242c0ad83c308c218bc076406180c6018423281d308c2242c0ad406180c602940e9801500c20b74485815b07865612052c06300c20b7428980a5089e11440eb82ff07820a32052c06300c20b7401d90c1071d018601d953f000100ee031803b0056074c23281fd00c600ec984812e8077018c04d81f3025a023401d81d322a22154864806103ae171c26340a385fe4ca401bc0370189018603181f3011a04b404d803b03a6454442a883d004a483425682d5015100ee03181f30a26041c0d9801505ba05148a68855219200eca7481888077172c263402b80564dec0c4402b80c6026c00a800305ba18bc01580f7032900ae00a80630136090c0dd80290b96146c015848324160cdc16894c327cd00ae00a80630136090c0dd851b095a00ac260848303ae0cdc174936880570054009c06303e6026c3be829c800b146c00a815d105622bc0b3802b121609a403c800515f203bc073803b0215001609982690c5a119c0a1814b029201840c2818103221df41228199066e0b0c19e8121011205649a48005002606f40df80a3108220e4449935106de143c16982d910e9028e05280a3096e12c4b114159a17623fc0ac4199a3b208ca015c16708ce09a40ae882b00560054001890b02222be4188818701ce030c3be8365250a083a015d3af028601a4015914882d318b445588a90ae642dc6e181df0cad059e0ae890d04d20054001816392161a1c26a415d802a45740acc6a7167d005600180f304ea242c1438159002a06820acc06305fe144c0a28046802b0564079890b050e00b41e1806305fe000c13a851b00f209940738135051206ec0f3824110e616848cd8143030a06049d6826705aa00541fd836882b303cc4858287005a0f0c03182ff0c62119c0018275083e08b461c816d252201e44578267051209949c7824f290e0682084c1d502c903ce001806301e60424097c2dd00f24ca412841098c6209a423390cf08a2000c994890b00ae0c6c02c81230472357c43990af10ae20bc0928263036e03bc0848af9027a060418884b50355049631882691abe42bc4178873233621c4432883d0376119c03c821d09aa0f04014802d15f206744448819028607642858089275a0484188833705aa0d2414d836881ef06ec120833b28e64902079d2ad0006018c86780c108720c6c18885b7023603161c782dc800700dc0d9815701ee164c031815900060314a9f9309031606843be940a818b000c031859302b2055c0629329034103160ab80f7044604640d9800300c6164c0ac81a505ea18b43be81530316093c8608431086a057406283ab074a0ec4185816916ce1aa407940c58b26055c0318159000603dc1118119036606940a9818b218210c421a815d250e093c31682f500be091490c81630332086415b82bf043e1a945b385b724b1000e0b385130b2606cc23380f702ae0f04001956d018a05c4133410f849a57c2062d0cf0c0e030a001c12f02ce018c2c981590366119c07b82230232055c1d583b1000612b409280f92a7e04fca9e9309242a03143c4814326b6070408785cb066104961d883a50756059c0d982230232055c03181e303de1de49948103227a496c3c482670dc6500c15486a90c81000e1d8812f0a260f04105812507820f5400193828417228c4548887216e18b429e877903de4c2413c416781ee088c08c8166836703dc111811902ae164c03182511216056c230820b03e604940ac8c53032905660ac813b0366310495e933118c5082e9d19309032a07f60b882fe83b714a445740f783b61cf407b81db8b2608940ab820b03121144233822d0c5a00045e8810303b608a49d48403078600b48e081fd035906ce1d881b2844b) (ReplayFast.packedGroup 6 0x8447d9825526523df413e8f8b04b64dfc7cb94810cda53440fc8ecb0b36198c16a8fb70d922ee2015c00d0006055ca27803f1f3e00b4019802b02da00bc01d4033801a000ca278157007e3e7c0168033084241f4031805f29a2549c023946103ca07a47c4827d24f6014404f825f0c6217b435984f5165e2fa43128bf2808f00340018157007e5204764803302363dea01fc003236e055c210947920fa018c12a9329007e011c015866d29a2549c2cd8443229e198c33384ef24ea01442a282f10f6213cc29c83291efd011e01f9329000641f412a8157289e0f3c0178338807f000c83e825508ce00cc0ab9479289e3e747ba828b0c62079ca408877012600aa019c00d0006055c2109479289e41f42db906d0066011c01f8f9f1f3a095428686071ee9011e00184210b6e41b4015800d02ae41f40318fb304aa171c7be403f805a000c21085b720da00ac0068157289e41f40b6802f00760954994833880773e240208ec880570034001907d02ae513c0318f8f1f2a3e5c12a93291ee60ca47c0400d8006055c210944f001a16dc836802b00670f041e18f8e8057000c210800d0b6e41b40ab9479005600cc2df8f92806718b421085b720da41f411c8157299a23fc01994510d4a465a019d07d047218b4a6688ff1b8616fc7cc402b8006108400685b720da055c2df8032801b000c0ab842128f2513c031844b007607ec2cd945109261a94229800d00563ebcaa38f8a801b000c8db812320fa08e41e0842b078600342148f8f0ca63e741088f832a4e23fc482825f095a20a445f90b700d21a242a485368077000c8db812320fa08e401d802b07863e747d186a90ba100ee8db812320fa08e47d783a71f6d00ae316800320fa08e499388ff117e53347ce82690d0d006600c88bd0441006646f88ff155e0f745c440158d6e554a009d27b06ed004636d82da80130f0c233935f187100168bc8dc28007004c01580050022000c1e0800925c604ec00c400980120054141850d000600441e086070025000e004800500064c249c2822c800700440e3802b000a0a14009803b25c64ab409d800303e100ee0088009000a004c1338015045a0a0c97a8685034100460048005005600ec008803f2632433c116403f85124ab4072403ba61254fc1444011878200ac00280090026004486783e304ce005418181a11c360a0a008c3c10056001400480130512030c07992e3026e038c09d8e1b03150026002800300760044009862d08ce0184004877d03ea030c286806680131df401d80110012004c316802b000a119ca9e813f01f208e4213803f0a1a533403388ff1b86035201fd40b01c500ee0088009000a004c01d938501ca000c303850d044d00ee0088009000a004c01d92f501ca000c303850d00ed00ee0088009000a004c23383310033000c1898606802300ac002931907c6004400183ae8023004c2338171000a00ac1f1953f0026119c0d28037000605ba004c02b000a004c23383c10012000c00883e3075d004600984670056001400483c101ca000c214801121ae10d41d783552759004600984670056001400483c101ca1df4001820f05aa04dc008813b075d00464bd80df12d1002697a9319270a0c0c1af8331000e05c40d240078efa10a400880070c860b540f689ff095a0322002c019000a00fc00494e9043900260098009007e0054316803b000a076428984670782221c4519270807f001400c803b00121504009846729d20054316803f01da042406381ac807f0f041e1890b045100ee00480050032004c0f081a50a2605144858047022100260028019007607840d281f5007e00ac0098467265253a4133820f0c5a024c418885b28be002413480688077001401f80190026119c1348631007653a404293f910ae20b4034800d01d902160b782cf035900ee002803f062607649fc885b000a00640158013265253a413a821d07821b7a002c019007600140158013265202140fa82670a1a05348f7811104362d1c061408580564ca401d80050026021414182cf045a4c6420f8289063a41b2042c02b003200ec0028013048a028c0528b4701ce100c04240a58026119c03b806101ca14340a6821a814700ac0099319083e41b41b285b70afa046c07140058146006400980151216001420180a500260914042c085296e08a2052c0850221028e009841f000901de11381cb03e901860a9803701c500ee01d821d00564ab40828274807700640f081370056004c2338027096a00ec11b850d006e09d41298061031a06bc36e889702e5018644b88de806f14341e0862d006d00ee00c81e105960b2400a877d0a8212d409b8013048a00140b48403255d006601d801308ce006409a827b04ea18b403080d100ee4d5c10e40778efa0d5c295806680c3006409192870055006601d802b0026119c00c82750efa01841ba406787824db40874061827a09d4943925301a2502c10e40198076017c00c80150156018200cc02b0032015411c8057086a494c943801300be1df403b89052336028c04a80ab000a047c1b680668147004c0158019250e494c3be807711fe42ec233961f066100660098269027a00ec233806102e24d8ca758165035a00643434061802618c423381a1002a596ca75828310b6018203bc3b52c1d00ee994802b814600ac03c803b0002)))) (q (q (ReplayFast.packedGroup 6 0xc3be83330b4a068c19b81b126b900ae00185b70b9641b410b400d8006001c03e9329009e000c3be8153042e07dc8364007a50e093c00384030929001e00192870246093c994804f000e05fc3be800d012204f40d180990c5e0914289833b0b6e022a006c0032652013c3be928702464c6410b824f255e009c25a88ab115215cc41f862f048a1c3c32b400780060204003807d26320f8ca9f821701ce068c1eb8090800f000c0408007001a4ca40274019921601aa006c003008a000c00682170052172c0a9809106b6100c067400d80061dd42e0938503920242003c0030102000c0068091038e4ca4027813702a6085c1af92f5000e068c08182e5258100362cf80f50762523a004c4ff08de2cd2001c00300120104a30802b003200349948ed8801b006401580030012518401a8467001a04cc016841b255a1cf4a22963d1fca12b47f6857d029a1de411093370a7d00b600c802b0006002401a800d28c251e401693291f9900b6a309329059e3f9200cc00328f200d4316802b00060024a30804108ce0034225802d1dae053400c8ed107825334aae4019883658f400c8edc805b00d43168003001a00b42be802f08360d8a017c00d0056000c0049461006a119c8f78037289e3f1a016c0030012518401685b729a20a5a016c03504d218b4015800300125184233800d0efa091432b88ff120620a485d90c90462131c0058fcb084201a40c383428057000c0048041006a0034225802d0066106c39e944507c2494cb1e84ad0b6e048c015802f0efa0724787402b80060024019873d005a0104225841b07c216dc015803502363c2a019c00328f200cc016802b0006002402080351e1640b401284b50b8e0f6c45188ad1872513c81f4033806600b40018009008200d400686a70b82011c01f81531e1e1dd4a05403f808240c444a8ef08067000c0fd8008805b00b400180330836112c1f085b7023600d2016c00900060104019841b2c7a00ac01f802d1e2500fe006814d0a1a086c01a4033801a0534286802b000600240208035007e00cc10d8ef28067000c83e8239006a0f04019403f800600240fd802d001a04cc2be850d005600d4001944f094240d41029022805b00340a6803508ce000c11088ed10de2aa483e402ba65200260068079000651e401f80091fea000c015802c801300fc6e580090a7209bc01a8063001a000ca40841b20da511477285b70e6a12b4099802f201e175c94e805f001a000ca40817f06e5017e7df85cd1dca372c137817f08960d7c1b0837907720b547ff927b0bda3062017c33f267d002601f8003008e0024016d44f1ffd0026023803f00123fd4015c02d007e00d4233802f2522403c8678fbe8013011c00480030b3600fc01a800d083641b42db8187005643148078239264e23fc4148c3a8013000ca3c80610006166c01f900f001200ac7fa4009801a00fc030900f026a000c2e78fff0db6166c01a806302fe017c03381751e7e05140048b110cf619e433b8aeb162e2c3c1ca848c801300d4289800880cf00fc0018061201e173c7ff802d006a018c02f826904fa166c560813d02da3b92030c03f008e00d43168467001a000c22581471ffe41f4210802d005e08e41a18ff4808f51e4001403f801a01e4001907d0472017c031827d001a05342be8541006a119c3188269007e166c29c822111da23c44378831126900fe8db817f15d605d45d781132ade2f045e4818f069a0d1c54b8be7280e2eca01dc5ed17c500d6031803f0076019c7e1800308960184774935d1e86003401a94792022011c7fc91b7024641f411c82ab2cb5019e001803b00c600fc00694792022513c80183c3219e0c1480a4061807e00ec0318003001a51e480880471ff2513c59d9002808f46dc091944f200641f4a40920d29a23ba42568047202a175c01581f90cce3f0c2cd914f05aa14e41bc921c808f148494b403f800600340319479006a00fc023813328c2010483e842103f64ca40bc823900ce018482c902f0b120d92033c7890842513c83e817f20663fac821905b05aa0e7c3bc94d101ba010c60e4061810a0e9c1978fee807f000ca30804100c651e401f8f0d079a3b6c83e91b703f6172c11c8060807f000c006806328f21084b1e803f0266518483e944f265208e48c484072082411c1d39042807f12d4013813326864164994827320a900d601f803b00c600340019479006a011c7fc94811dd1011e02083cd1dea3c3420d857d06c900d6023800328c200fc1098063001a41f4a27842103f601349948051006a17ec03b86a50566019c7f3905920aa170444a4067800646dc05a907d0472003403184650afa024c033842b22f5024e8198feb20b648341cf82d509de3052033c067010b16dca6885c11f9d01de210820d0931019e28680d8808f00fc109803b00c6000c2258ff92022106c90683e101a641f402884650a1a13bc2db9003005608e424c83c3202a1a9406c403f842600ec031800d0006011ca3c947d202200fc774404780c6000c0208047079a41f4a3c91b703f616fc11c8f0d00c3048c1d38f14808f000ca3c800328c2018c006803f1fce513c99490410166415201fc1330a1a15f49a1861d054100ee03c800c8067119c670402f880e076c9a7402b883619b2006c0630006017c83e944f0842055c11c800d0056) (q (ReplayFast.packedGroup 6 0x4e48f78066810f00140018007236e513c055813d014d0016001800728f2055c0448239289e02a42868005015a02142be8138800b001c04482390c5a001416d86a516c90016003947902ae46dc0918089047202c40438005016902c6003944f011208e4a3c82cf015301dc6d4807e8007001c210963d0d4e190c044824f02120104142947902ae46dc09182390c5a194c48290b7010e517403b800302a603aa053c06301b202141e1845f01d10156003841d20da16dca2284ad000e46dc0918089047218b4a3c8055014e0d0c2bb857d093201f43708068814f001c8db8123011208e484988ff120a42ec85b9297214200d2048c6430cea112c14291b7289e048c1b8806300fe5114256932c811341f4003408780f62bfc05a405984ba065202ac3871b8501262f68208805300a402a804902fe001c01c80d7047a016409e818b00ea002c97f95750036042c0ce809a80eb13040064049800e05fcaaf804880ab001c0bf80550093055400540298092001c0bf800d0982002c97f801b005204d425680752aea045c2ba934103a501d6003817f001a130400592ff003600e403a957500b2045c428813d038a057a03ac0750472001c0bf800d0982002c97f801b010e55d408b81bb26760542043c00702fe0034260800b005204d4256803103864d0203ac00702fe0034260800b219a4bfa024c00702fe01540aa804880ab001c0bf83cf25fe114402a4059800e494c02b800b08a24bfa02ac007005a01540058675078200e4aba955f2656214402c81dd018600840fa4059aabe55d401c82cf039a054406680e2805b002c0168087012100b602a800b005a01d4003402d811e12d409980312a2e074caaf8059252e4d0c04d823911ce238c2018869107a00b2043c1f300eb006c97f40558016001c1d992fe80170124072800b043a0034256805503ae03cc01c9575219a098c03a82291b4a1acc3738ba680ab04d40eb80f30472093c12a8263045a0e6c1a8850d021a0152005c04900160392024c0f3009200e41314049848e012410e839b01e60154043822d03ae045c07f4055835a04d4058818701b50126024820f050a071c09e805525d2095a024c21d001a12b405380e101e612b401882d50262009404e839b050a071c025804909d603c405d8841081e02a40d68089265607fc11392e10afa305205dc869215e02ec08d40a785aa04c4123839b014e2104857889306de1df408dc0872142075a03ac2630496091c03a4113a436474203ac22d219e0392029c51b02d611e402982c124124cd403a41118c860f22001c00307f9043e00184908213000c5a641078006349a082c0031a2d040e0018e9281f7000c74440f9800639f207bc0031cbd03d60018d1881e7000c10b40ef800638f2076c0031c7103ae0018e3681cf000c71540df800638ba06ec0031d2903660018e4481ab000c72740cf8006390a064c0031c8d031e0018e40818b000c72540c1800638ca05fc0031cc9020e0018082817b000c73340b9800638b205ac0031cc502ce0018e54815b000c72b40ab800638c2052c0031c75024600180908147000c751409f800639fa04cc0031d5502560018e60811f000c047408180060202049c0031d19022e0018e8a810b000c73a407f80063a4203ec0031cf501ee0018e5c80f3000c03f407780063a1a035c0031d4101a60018ea480cf000c73b406380063a0a030c0031cb1017e0018e9680bb000c753404f800639c2023c0031cdd01160018e52807f000c739403d800639a201bc0031d5100d60018e6c8067000c689402f800634d2015c0031a6500660018d0a801b001c01c8001001a006401592ff005e034406b809b022e55d40718851023a0b3c0c58261018500be0038039003200bc128802b25fe005c00081172aea21440e681c5059e057c13081dc805f001c01592ff219a08e400c802f037655d499d815a805f001c01592ff219a08e40dd80be805b47ac1098348805748340038039003255d411481d7001a0394194826280330034003920d0072000400d92c727c64bfc0a18259043a08b413180e50476563485d88ff04ae0e6c02a8123167e02c499583c8801b4834005920d000e00e4aaf8263219e08b4000821d03ae315c316824b283245ecaba88ff044e08a445f82068017001c01c955f04c6000410e839b219e08b411f862f258e050c09a80b12656089c1e4917a800f003401580030016013c003803d0d7e424447f88bf217618bc00c807d0496000404082af00f604d4056917b034601fc28d890b070601ac04882eb24b2023c07d82168057000c003803d0016013c35f88590ae6424200cc0030016013c2e08007007a1afc84889032192000c005804f000e00f40cd809101824d8c10b85a700d50036001800b009e16dc2df8b73042d002e001801b011e001c01e800b042e10e46b9928b0b6e024403e82ad29c24282005c0030036001c13e803d011e097411e800101020e6c09a800b01fa00340d19559033a006403f400d827a025402e8abf017a0c8496a400b8006001c01e823d0036023c000808101220b3c03f890b00d6002c437890d05d5002e0018007007a006c047825d0c6208c4005816c800f000c994804f000e01f4015800d0bba107c10b400d8006001c03e9329001a013a015c003000e01f4994804f0806003600680910056) (ReplayFast.packedGroup 6 0x1c2cd80112902112c001800122d6022a000c00700060044a45844b0c86166c9ae916b01aa027c28984210b7e1afc00080468023001ca3c8010803f007c07d4013806e16fc04940118022009c03b804300c611741e18013000e112c0be8093000a03ec3ba850d000e11b459a80890d4a08e405740278086004c01380eb00fe101c95788ab0ae6001403585bf000e112c0be805b00d1009e28680270182117400280ed000e112c0be80ef0eea001407683c10b7e1aec0654027800e112c00284b5004e040c0228403255e4d0c4548061216e24645c4805e808b001408184b5000e112ca6c942300ce017c3ba86c31712239c2b98dd4804f009c003844b000a055c2109423080e12d49a180b5078e03da00fc7750125004e0098011000a007c052800301d9007e00f808b000603ea00fc00708421434225944f236e0004091827f11be225c1e0850d00ba037422e93508023004400980070022106c07580a100d2012403d8133000a5114a6c94d100d612b403e85b7047e02da008c011000e007c06980dd000a000c081401f800e532400f95268087513c0034011800e106c00880a1008612b422e83c30a1a0114024800529b202cc07c853901be04cc9a9933e80932c640034045850a007e003846d1eb253442db8447014212fc00282e10a1a106c59a91b701120fa43528001024608e41dc84ef00a249d40f48545175e007c2e880f700771de42d9401f806e007c05a40118022010a000c5770002124a008c4ad07ce001c20d800529a216dc2868157011201140f4931904fa014493d84ef07d2126400886a5008e000c07c825d0075011e04a805d05ae027a022c007236e048c0ab850d000a11741e18045012a4d9402e4045800a000c0238045065203e2022c005000e000c02380ed29a2106c1f381fb02f249ec873803705aa17b43bc8c428087549c003403f800a03ea01ac407009100ce23782c0805f00a426a402b82ae009200fc2d70a7100661dc8c9880130b34004846d15dd002627f91e505f21c243d9859d0b360024083802b003200bc3c884ff0232007c1d08054800300040ab8011800211b423780210022004e01f80a28023000423780350afa02d4008800108de15f407b800108da11bc2be8003012900060108025000201e42be808080030084000803508f600e400e4001806600040198021002615bc0e6403f800a000c0354035804215ec01a846f0b12055c03d403580421ed42c7802580660002010c47908d6001a009c02d001e4c240058021003611448678057024600a411e82dd03b2034412e94df10c24ada007d0cf0042006c0168029004a003c00582dd03b203440138b1f05aa21c441e840f095a0032007c0250042006c0168005001e039404b809b03160f04095808d28de1cac06b816101c5003e01280210036001401a803f2652057c0078012807f00d401c8250806b0a1400040258042006c016820f03e60dec0d280c3163e0904438887310ca215c012909f03b9009601081a50676001400d92e3024604a4ae89242804300d4228935d2652006c0168005280a002c1e08451004a433412a8029002e55d4068823710a2008201ac2b5000900b60aa8004804b00b416e4005807e001401a907d236e4ca411c8255024600f404f827d009e009416a81bb0106010c0228337042a074443088672176466c117828f06d1010e01e8005006a41f4a2791b7010a022ca689527083a19b493d866309da06a40218622810b001401a803f20fa095401e9329013e108c0274083813a10840bc4045806a0114a68808b0b8e2ed41478c16808b198c3338045053e149201fc005006a00fc01e808b2902029201fc005006a00f40528041013e513c83e80dd047209549bf804e807b00149fb80358036023a002d329000900ce01c8006800b0014044401382262c7a002c00702ae001c00280330842004a019c007289e09540194013800a001c33a944f04fa095400986db0cca0ee41bc80350ef209745e94035807e0ca402f4013800e112c009935d000a513c12a909708d600d401e832900fd00f60038005289e0954003846b006a556419480c8806b031caac8034802700140038675289e09f412a8373010a020c01e80b9006a097416780bd29a2198c0094085889611ac180865b212d020e003825502f2004400280070cea513c13e83b906f209748508bb110de0b5448682eb0181011660d8293176100ce022832900c10016003944f00ce03d412a80bf023208e42258005010a1074a688c07034e199c1ac807d24d6001c05f944f00ce001404294d10b6e17b40dd86310066041406f810f06be060c621886110d61dec3b98083033e128c41a88b8800b06ec2e38005080e043c85440558d6e326a002c00708964d740ce80ce800702240018005049e015400380410112093c20e906d0b6e055c022832f01cd00160038003083a41b42db9445095a46dc09180890472112c31680050efa195c48290b70a7a14fc289850d0aee033c0dc807c800b001c001841d20da16dc1e780890472513c84988ff117e055c00282eb01210016175806080070014001800728f2055c0448239236e18b4043813d01ce03ac06f86ad22f5021e04383c10006001ca3c8157011208e4a2780a908c614340539583016502a603e807f018a117cab040a78006001ca27850d0afa))) (q (ReplayFast.packedGroup 4 0x10c06840538022070a000c0530001000e001811080bb000c3048000806700cc000405b80da000202bc06f00010076001801c80ab000c0a740178006005a028c1b50001013e00195408093000c18b4047a81a0002022c1270001010eaaf800080831574000403fa6d6000201ed2ff000100ee8d080008073501400040378522000201ac065000100c60398000804f000c372401f80061b9a00cc003036d004e00183b8802300c4000400780e20002002c46f0001000e01c80018002004c0028011000e5204020800328f246dc0448099013e022c051812304721b240cb4005800e004c0ab800100220014020805d006e03e4372878928821acc3bc80188027007c013803d000e11b40008011290200d400980370a721afc0088007291602d4a40877d0f120ee41bc8c99191a092c5ca80fd08420bb402840358022001ca45844b006a03dc07e94790f120ee49ae8175007500d635d85bf0eea0044003948101fa10840289479289e46dc0448b350f12048c11c82ed19661744203807e803f009c01e80010022001ca40801f0896522c05680fd28f21e241dc935d02ea16ca013c0110082001a000c011000e52040138001007d009e0008007004e108418a4027800e166c00880fd084207ec1c684990d4a1b6c07c805d006a040a000c00703f6) (q (ReplayFast.packedGroup 3 0x5c00e87b500261e243bb839d193201548888bf918d60cec01a40138f6a005c01c82dd046e0124009825d179e52ac00a4009800e00140158274800f00a4002c02b0896001400491b7002200ec00d8421008e001c020803702fa016ca00830902ee045400c401b800a004401d842100ba080400d4019806600643468026804700c400d88b5004500d602c8016805b00b4027402f8d7e005a012c035002d008e008804a8037004402640038006005a005c0250015003e006800e802f00a400b4019800a011402e400d801a00949b1802e801b0094014800d00ea002a006c00d095a00f400d82dd0032014c35985ed0046) (ReplayFast.packedGroup 2 0xa000c1a780008007006c00140058842000e0078001800a00f4005802d005600140048007002200040018d87046e0034101805100ad003600b84d5004a0f0c2868100800300340159253218a00040a04011800e0014009802100560b146c38011083e008c01f401380120014017801f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41359 : (runProg 6 (evenMask 217) (s41359,get4 s41359 0) p41359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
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
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h38 h46 h52 h68 h70 h85 h94 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s41359 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3306,Z7657,(R u1 Z3 1)⟩,⟨(R u91 Z967 91),Z4464,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1817,Z5589,Z1817,Z1817⟩,⟨(R u52 Z2649 52),Z6598,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u8 (R (R Z374 u4 4) u6 6) 8),Z3569,(R u8 (R (R Z374 u4 4) u6 6) 8),(R u8 (R (R Z374 u4 4) u6 6) 8)⟩,⟨Z1199,Z4708,Z1199,Z1199⟩,⟨(R u8 Z2020 8),Z5735,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2815,Z7117,Z2815,Z2815⟩⟩,⟨⟨(R u68 Z608 68),Z3811,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1388 91),Z5263,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2271 108),Z5872,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2937 121),Z7264,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4200,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u27 Z1571 27),Z5437,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2444,Z6314,Z2444,Z2444⟩,⟨Z3195,Z7424,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3331,Z7739,(R u65 Z33 65)⟩,⟨(R u68 Z1027 68),Z4528,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u108 (R u68 Z1862 68) 108),Z5611,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R u52 Z2665 52),Z6704,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z475,Z3620,Z475,Z475⟩,⟨Z1223,Z5006,Z1223,Z1223⟩,⟨(R u57 Z2080 57),Z5752,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2857,Z7164,Z2857,Z2857⟩⟩,⟨⟨(R Z670 u69 69),Z3854,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1421 91),Z5304,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2325 u110 110),Z6136,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u57 Z2953 57),Z7302,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z810,Z4268,Z810,Z810⟩,⟨Z1626,Z5493,Z1626,Z1626⟩,⟨Z2481,Z6356,Z2481,Z2481⟩,⟨Z3245,Z7459,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3418,Z7789,(R u68 Z175 68)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z4592,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u101 Z1899 101),Z5643,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2748 u85 85),Z7054,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z509 u66 66),Z3670,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5108,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2158 108),Z5785,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2873,Z7192,Z2873,Z2873⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z3886,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5369,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2382,Z6188,Z2382,Z2382⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7340,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4336,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5525,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2554 52),Z6458,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3270,Z7509,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3488,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u21 Z1160 21),Z4656,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1971 37),Z5694,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2790,Z7080,Z2790,Z2790⟩⟩,⟨⟨Z565,Z3743,Z565,Z565⟩,⟨(R Z1355 u94 94),Z5203,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2255 108),Z5843,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2905,Z7229,Z2905,Z2905⟩⟩,⟨⟨Z759,Z4112,Z759,Z759⟩,⟨(R u30 Z1515 30),Z5404,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2421,Z6246,Z2421,Z2421⟩,⟨(R u121 Z3137 121),Z7375,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z913,Z4408,Z913,Z913⟩,⟨(R Z1761 u66 66),Z5555,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R Z2591 u116 116),Z6540,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3290,Z7544,Z3290,Z3290⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3310,Z7664,(R u1 Z9 1)⟩,⟨(R u91 Z977 91),Z4480,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u52 Z1824 52),Z5594,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2653 52),Z6620,(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨Z406,Z3575,Z406,Z406⟩,⟨Z1206,Z4720,Z1206,Z1206⟩,⟨(R u8 Z2031 8),Z5739,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2830,Z7134,Z2830,Z2830⟩⟩,⟨⟨(R Z639 u5 5),Z3817,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1392 91),Z5275,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2275 108),Z6108,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2941 121),Z7271,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z787,Z4216,Z787,Z787⟩,⟨(R u91 Z1585 91),Z5448,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u46 Z2451 46),Z6319,(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨(R (R Z3208 u94 94) u110 110),Z7431,(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3382,Z7746,(R u1 Z45 1)⟩,⟨(R u21 Z1044 21),Z4544,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1882 37),Z5616,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u52 Z2672 52),Z7037,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z484,Z3637,Z484,Z484⟩,⟨Z1232,Z5040,Z1232,Z1232⟩,⟨(R u121 Z2106 121),Z5772,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2861,Z7171,Z2861,Z2861⟩⟩,⟨⟨(R u46 Z675 46),Z3861,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u91 Z1425 91),Z5325,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 Z2335 46),Z6157,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R u121 Z2974 121),Z7308,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z819,Z4284,Z819,Z819⟩,⟨Z1642,Z5504,Z1642,Z1642⟩,⟨(R u121 Z2516 121),Z6368,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3257,Z7466,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3434,Z7809,(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨Z1108,Z4608,Z1108,Z1108⟩,⟨(R u101 Z1934 101),Z5655,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2764,Z7060,Z2764,Z2764⟩⟩,⟨⟨(R u27 Z518 27),Z3692,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5146,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2193 u44 44),Z5799,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u52 Z2877 52),Z7199,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z729,Z4056,Z729,Z729⟩,⟨(R u30 Z1502 30),Z5377,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2392,Z6201,Z2392,Z2392⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7354,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z894,Z4356,Z894,Z894⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5535,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2558,Z6474,Z2558,Z2558⟩,⟨Z3274,Z7523,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3495,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 Z1164 21),Z4668,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1985 101),Z5702,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2800,Z7086,Z2800,Z2800⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3749,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1365 27),Z5223,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2259 108),Z5850,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R Z2910 u116 116),Z7236,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z764,Z4139,Z764,Z764⟩,⟨(R u30 Z1521 30),Z5410,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2427,Z6258,Z2427,Z2427⟩,⟨(R u121 Z3144 121),Z7391,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z922,Z4420,Z922,Z922⟩,⟨Z1770,Z5572,Z1770,Z1770⟩,⟨(R u52 Z2595 52),Z6560,(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3294,Z7560,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3314,Z7680,(R u1 Z16 1)⟩,⟨Z985,Z4496,Z985,Z985⟩,⟨(R u108 Z1846 108),Z5598,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u52 Z2657 52),Z6626,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z429,Z3602,Z429,Z429⟩,⟨Z1210,Z4915,Z1210,Z1210⟩,⟨Z2058,Z5743,Z2058,Z2058⟩,⟨Z2839,Z7140,Z2839,Z2839⟩⟩,⟨⟨Z645,Z3823,Z645,Z645⟩,⟨(R u27 Z1397 27),Z5294,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6116,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u121 Z2945 121),Z7290,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4236,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1592 91),Z5460,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2467 108),Z6339,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3219,Z7445,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3390,Z7762,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4560,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1889 101),Z5629,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7043,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z491,Z3645,Z491,Z491⟩,⟨Z1240,Z5052,Z1240,Z1240⟩,⟨(R u46 Z2124 46),Z5776,(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨(R u52 Z2865 52),Z7176,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R u30 Z683 30),Z3866,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1429 91),Z5335,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 Z2345 46),Z6161,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u121 Z2978 121),Z7315,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z826,Z4300,Z826,Z826⟩,⟨Z1652,Z5510,Z1652,Z1652⟩,⟨(R u121 Z2529 121),Z6384,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3262,Z7482,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3441,Z7816,(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1134,Z4624,Z1134,Z1134⟩,⟨(R u101 (R u70 Z1941 70) 101),Z5662,(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨(R Z2774 u38 38),Z7067,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u91 Z544 91),Z3708,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1307,Z5176,Z1307,Z1307⟩,⟨(R u108 Z2203 108),Z5819,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2888,Z7205,Z2888,Z2888⟩⟩,⟨⟨Z739,Z4080,Z739,Z739⟩,⟨(R u30 Z1506 30),Z5381,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2404,Z6222,Z2404,Z2404⟩,⟨(R u108 Z3094 108),Z7361,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z904,Z4376,Z904,Z904⟩,⟨Z1726,Z5539,Z1726,Z1726⟩,⟨Z2577,Z6485,Z2577,Z2577⟩,⟨Z3278,Z7530,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3521,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1183,Z4680,Z1183,Z1183⟩,⟨(R u101 Z1995 101),Z5712,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2804,Z7093,Z2804,Z2804⟩⟩,⟨⟨(R u68 Z596 68),Z3757,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1379 91),Z5234,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2263 108),Z5854,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2929 57),Z7252,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z770,Z4160,Z770,Z770⟩,⟨Z1553,Z5421,Z1553,Z1553⟩,⟨Z2432,Z6284,Z2432,Z2432⟩,⟨Z3158,Z7399,Z3158,Z3158⟩⟩,⟨⟨(R Z932 u66 66),Z4436,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1788,Z5577,Z1788,Z1788⟩,⟨Z2632,Z6566,Z2632,Z2632⟩,⟨Z3298,Z7643,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,Z7687,(R u65 Z26 65)⟩,⟨Z1016,Z4512,Z1016,Z1016⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5603,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u52 Z2661 52),Z6682,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3614,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u8 Z1217 8),Z4979,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2062 u72 72),Z5748,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨Z2853,Z7147,Z2853,Z2853⟩⟩,⟨⟨(R Z665 u69 69),Z3835,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1401 27),Z5300,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2316 101),Z6124,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2949 57),Z7295,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z804,Z4252,Z804,Z804⟩,⟨Z1606,Z5468,Z1606,Z1606⟩,⟨Z2471,Z6344,Z2471,Z2471⟩,⟨Z3236,Z7452,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3412,Z7773,(R u65 Z125 65)⟩,⟨Z1095,Z4576,Z1095,Z1095⟩,⟨(R u101 Z1894 101),Z5635,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2732 101),Z7050,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z501,Z3663,Z501,Z501⟩,⟨(R Z1250 u72 72),Z5085,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2141 u44 44),Z5780,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2869,Z7185,Z2869,Z2869⟩⟩,⟨⟨Z698,Z3881,Z698,Z698⟩,⟨(R u30 (R u21 Z1449 21) 30),Z5360,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨(R u46 Z2352 46),Z6174,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u121 Z2982 121),Z7333,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z830,Z4316,Z830,Z830⟩,⟨(R Z1656 u94 94),Z5517,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u52 Z2544 52),Z6394,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3266,Z7502,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72),Z3447,Z7848,(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72)⟩,⟨Z1148,Z4640,Z1148,Z1148⟩,⟨(R u37 Z1961 37),Z5685,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2779 u38 38),Z7073,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u91 Z555 91),Z3719,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u30 Z1326 30),Z5187,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u108 Z2251 108),Z5838,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z2895,Z7212,Z2895,Z2895⟩⟩,⟨⟨Z754,Z4096,Z754,Z754⟩,⟨(R u30 Z1511 30),Z5395,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2412,Z6234,Z2412,Z2412⟩,⟨(R u57 Z3106 57),Z7368,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z908,Z4392,Z908,Z908⟩,⟨Z1736,Z5547,Z1736,Z1736⟩,⟨Z2587,Z6492,Z2587,Z2587⟩,⟨Z3282,Z7537,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3545,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R Z1195 u85 85),Z4692,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1999 101),Z5728,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2808,Z7110,Z2808,Z2808⟩⟩,⟨⟨(R u108 Z604 108),Z3765,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1383 91),Z5252,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2267 108),Z5865,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2933 121),Z7257,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z774,Z4180,Z774,Z774⟩,⟨(R u27 Z1560 27),Z5428,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u46 Z2437 46),Z6302,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨(R u46 (R u30 Z3174 30) 46),Z7406,(R u46 (R u30 Z3174 30) 46),(R u46 (R u30 Z3174 30) 46)⟩⟩,⟨⟨(R u27 Z941 27),Z4452,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1812,Z5582,Z1812,Z1812⟩,⟨(R Z2644 u116 116),Z6572,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3302,Z7650,Z3302,Z3302⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3307,Z7658,(R u1 Z5 1)⟩,⟨(R u91 Z970 91),Z4468,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1818,Z5590,Z1818,Z1818⟩,⟨(R u52 Z2650 52),Z6610,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u8 (R (R Z376 u4 4) u6 6) 8),Z3570,(R u8 (R (R Z376 u4 4) u6 6) 8),(R u8 (R (R Z376 u4 4) u6 6) 8)⟩,⟨(R Z1200 u85 85),Z4712,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u8 Z2021 8),Z5736,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2824,Z7128,Z2824,Z2824⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z3813,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨(R u91 Z1389 91),Z5264,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2272 108),Z6102,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2938 121),Z7267,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z784,Z4204,Z784,Z784⟩,⟨(R u27 Z1572 27),Z5439,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2445,Z6316,Z2445,Z2445⟩,⟨(R Z3205 u110 110),Z7425,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3337,Z7740,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u68 Z1029 68),Z4532,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1878 37),Z5612,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u52 Z2666 52),Z6705,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z480,Z3632,Z480,Z480⟩,⟨Z1228,Z5010,Z1228,Z1228⟩,⟨Z2086,Z5755,Z2086,Z2086⟩,⟨Z2858,Z7165,Z2858,Z2858⟩⟩,⟨⟨Z671,Z3858,Z671,Z671⟩,⟨(R u91 Z1422 91),Z5306,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2330 46),Z6138,(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨(R u57 Z2955 57),Z7304,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z813,Z4272,Z813,Z813⟩,⟨Z1631,Z5494,Z1631,Z1631⟩,⟨(R Z2485 u110 110),Z6362,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3246,Z7460,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3420,Z7794,(R u68 Z176 68)⟩,⟨(R u21 Z1102 21),Z4596,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1901 101),Z5645,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2753,Z7056,Z2753,Z2753⟩⟩,⟨⟨(R Z510 u66 66),Z3689,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5111,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2168 u110 110),Z5786,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨Z2874,Z7193,Z2874,Z2874⟩⟩,⟨⟨Z724,Z3887,Z724,Z724⟩,⟨(R Z1496 u94 94),Z5370,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2383,Z6194,Z2383,Z2383⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7341,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4344,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5526,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2555 52),Z6460,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3271,Z7510,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3489,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u21 Z1161 21),Z4659,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1972 37),Z5695,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2792,Z7081,Z2792,Z2792⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3745,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R Z1356 u94 94),Z5205,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2256 108),Z5847,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R Z2906 u116 116),Z7230,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z760,Z4116,Z760,Z760⟩,⟨(R u30 Z1516 30),Z5405,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2424,Z6248,Z2424,Z2424⟩,⟨(R u121 Z3138 121),Z7376,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z914,Z4412,Z914,Z914⟩,⟨(R Z1762 u66 66),Z5567,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2592,Z6550,Z2592,Z2592⟩,⟨Z3291,Z7545,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3311,Z7665,(R u1 Z10 1)⟩,⟨(R u91 Z979 91),Z4484,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u52 Z1830 52),Z5595,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2654 52),Z6621,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R u1 Z408 1),Z3578,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u8 Z1207 8),Z4724,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2032 u38 38),Z5740,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2831,Z7135,Z2831,Z2831⟩⟩,⟨⟨(R Z640 u5 5),Z3818,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1393 91),Z5276,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2276,Z6110,Z2276,Z2276⟩,⟨(R u121 Z2942 121),Z7284,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4220,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u91 Z1586 91),Z5450,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2455,Z6320,Z2455,Z2455⟩,⟨(R (R Z3209 u94 94) u110 110),Z7432,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨Z88,Z3384,Z7747,Z88⟩,⟨(R u21 Z1046 21),Z4548,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1883 37),Z5619,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2700,Z7038,Z2700,Z2700⟩⟩,⟨⟨Z485,Z3639,Z485,Z485⟩,⟨Z1234,Z5042,Z1234,Z1234⟩,⟨(R u121 Z2109 121),Z5773,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2862,Z7172,Z2862,Z2862⟩⟩,⟨⟨(R u30 Z677 30),Z3862,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1426 91),Z5327,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u46 Z2336 46),Z6158,(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨(R u121 Z2975 121),Z7310,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z822,Z4288,Z822,Z822⟩,⟨Z1649,Z5506,Z1649,Z1649⟩,⟨(R u121 Z2519 121),Z6370,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3258,Z7467,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3436,Z7810,(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u30 Z1110 30),Z4612,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u101 (R u70 Z1935 70) 101),Z5656,(R u101 (R u70 Z1935 70) 101),(R u101 (R u70 Z1935 70) 101)⟩,⟨Z2766,Z7063,Z2766,Z2766⟩⟩,⟨⟨(R u27 Z522 27),Z3694,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5156,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2194 u44 44),Z5800,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u52 Z2878 52),Z7200,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z732,Z4068,Z732,Z732⟩,⟨(R u30 Z1503 30),Z5378,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2398,Z6202,Z2398,Z2398⟩,⟨Z3052,Z7357,Z3052,Z3052⟩⟩,⟨⟨Z896,Z4360,Z896,Z896⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5536,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2560,Z6476,Z2560,Z2560⟩,⟨Z3275,Z7526,Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z343,Z3496,Z343,Z343⟩,⟨Z1180,Z4672,Z1180,Z1180⟩,⟨(R u101 Z1986 101),Z5703,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2801,Z7087,Z2801,Z2801⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3750,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1372 27),Z5228,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2260 108),Z5851,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R Z2911 u116 116),Z7237,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z765,Z4148,Z765,Z765⟩,⟨(R u30 Z1524 30),Z5412,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2429,Z6262,Z2429,Z2429⟩,⟨(R u121 Z3149 121),Z7395,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z924,Z4424,Z924,Z924⟩,⟨Z1773,Z5573,Z1773,Z1773⟩,⟨(R u52 Z2597 52),Z6561,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3295,Z7564,Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3315,Z7681,(R u1 Z17 1)⟩,⟨Z989,Z4500,Z989,Z989⟩,⟨(R u68 Z1848 68),Z5599,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u52 Z2658 52),Z6628,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3603,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u8 Z1211 8),Z4930,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z2059 u72 72),Z5744,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2841,Z7142,Z2841,Z2841⟩⟩,⟨⟨Z647,Z3824,Z647,Z647⟩,⟨(R u27 Z1398 27),Z5295,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6121,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨Z2946,Z7291,Z2946,Z2946⟩⟩,⟨⟨Z796,Z4240,Z796,Z796⟩,⟨(R u91 Z1596 91),Z5461,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2468 108),Z6340,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3232,Z7448,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3394,Z7766,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4564,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1890 101),Z5630,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7044,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z492,Z3649,Z492,Z492⟩,⟨Z1242,Z5067,Z1242,Z1242⟩,⟨(R u46 Z2134 46),Z5777,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u52 Z2866 52),Z7178,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R u46 Z684 46),Z3868,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u91 Z1430 91),Z5338,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u46 Z2348 46),Z6162,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R u121 Z2979 121),Z7317,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4304,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1653 u94 94),Z5514,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2532 121),Z6390,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3263,Z7486,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3443,Z7817,(R u70 Z293 70)⟩,⟨(R u70 Z1137 70),Z4628,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1958,Z5670,Z1958,Z1958⟩,⟨(R Z2776 u38 38),Z7068,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u91 Z548 91),Z3713,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u30 Z1319 30),Z5179,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u108 Z2205 108),Z5820,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z2889,Z7206,Z2889,Z2889⟩⟩,⟨⟨Z751,Z4084,Z751,Z751⟩,⟨(R u30 Z1507 30),Z5383,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2406,Z6224,Z2406,Z2406⟩,⟨(R u108 Z3097 108),Z7362,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z905,Z4380,Z905,Z905⟩,⟨(R Z1733 u38 38),Z5540,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2584,Z6486,Z2584,Z2584⟩,⟨Z3279,Z7531,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3522,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1184,Z4684,Z1184,Z1184⟩,⟨(R u101 Z1996 101),Z5713,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2805,Z7094,Z2805,Z2805⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3762,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u91 Z1380 91),Z5236,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2264 108),Z5857,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2930 121),Z7254,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z771,Z4163,Z771,Z771⟩,⟨(R u27 Z1554 27),Z5424,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2433,Z6285,Z2433,Z2433⟩,⟨(R u46 (R u30 Z3168 30) 46),Z7401,(R u46 (R u30 Z3168 30) 46),(R u46 (R u30 Z3168 30) 46)⟩⟩,⟨⟨(R Z933 u66 66),Z4440,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1789,Z5578,Z1789,Z1789⟩,⟨Z2639,Z6568,Z2639,Z2639⟩,⟨Z3299,Z7644,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3323,Z7733,(R u65 Z27 65)⟩,⟨(R u68 Z1018 68),Z4516,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u108 Z1855 108),Z5604,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u52 Z2662 52),Z6688,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z455,Z3616,Z455,Z455⟩,⟨(R u8 Z1218 8),Z4988,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2063 u72 72),Z5749,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨Z2854,Z7149,Z2854,Z2854⟩⟩,⟨⟨(R Z666 u69 69),Z3839,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1402 27),Z5301,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2317 101),Z6130,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2950 57),Z7297,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z806,Z4256,Z806,Z806⟩,⟨(R u30 Z1620 30),Z5472,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u108 Z2478 108),Z6346,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3239,Z7453,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3413,Z7774,(R u65 Z126 65)⟩,⟨(R u21 Z1096 21),Z4580,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1895 101),Z5636,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2734 101),Z7051,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z504,Z3665,Z504,Z504⟩,⟨(R Z1251 u72 72),Z5086,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2145 108),Z5781,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u52 Z2870 52),Z7186,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u70 Z699 70),Z3882,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u30 (R u21 Z1455 21) 30),Z5361,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6178,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7334,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4320,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1657,Z5518,Z1657,Z1657⟩,⟨(R u52 Z2545 52),Z6396,(R u52 Z2545 52),(R u52 Z2545 52)⟩,⟨Z3267,Z7503,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u72 72),Z3449,Z7852,(R (R u70 (R Z297 u69 69) 70) u72 72)⟩,⟨(R u21 Z1151 21),Z4644,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1962 37),Z5689,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2783,Z7074,Z2783,Z2783⟩⟩,⟨⟨(R u91 Z557 91),Z3722,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1331,Z5188,Z1331,Z1331⟩,⟨(R u108 Z2252 108),Z5839,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2899,Z7213,Z2899,Z2899⟩⟩,⟨⟨Z755,Z4100,Z755,Z755⟩,⟨(R u30 Z1512 30),Z5399,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2414,Z6236,Z2414,Z2414⟩,⟨(R u57 Z3118 57),Z7369,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z909,Z4396,Z909,Z909⟩,⟨(R Z1737 u38 38),Z5548,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2588 u116 116),Z6534,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3283,Z7538,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3546,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R Z1196 u85 85),Z4696,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2000 101),Z5730,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2810,Z7113,Z2810,Z2810⟩⟩,⟨⟨(R u68 Z605 68),Z3793,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1384 91),Z5255,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2268 108),Z5869,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2934 121),Z7260,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z775,Z4183,Z775,Z775⟩,⟨(R u27 Z1564 27),Z5430,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u46 Z2438 46),Z6304,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨(R u46 (R u30 Z3177 30) 46),Z7408,(R u46 (R u30 Z3177 30) 46),(R u46 (R u30 Z3177 30) 46)⟩⟩,⟨⟨(R u27 Z945 27),Z4456,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1813,Z5583,Z1813,Z1813⟩,⟨(R Z2645 u116 116),Z6590,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3303,Z7651,Z3303,Z3303⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3308,Z7659,(R u1 Z6 1)⟩,⟨(R u91 Z971 91),Z4472,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1819,Z5591,Z1819,Z1819⟩,⟨(R u52 Z2651 52),Z6612,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u8 (R Z377 u6 6) 8),Z3572,(R u8 (R Z377 u6 6) 8),(R u8 (R Z377 u6 6) 8)⟩,⟨Z1201,Z4715,Z1201,Z1201⟩,⟨(R u8 Z2029 8),Z5737,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2827,Z7129,Z2827,Z2827⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3814,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u91 Z1390 91),Z5265,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2273 108),Z6104,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2939 121),Z7269,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4208,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1580 91),Z5441,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u46 Z2449 46),Z6317,(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨(R Z3206 u94 94),Z7426,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3339,Z7743,(R u1 Z43 1)⟩,⟨(R u68 Z1032 68),Z4536,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1879 37),Z5613,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u52 Z2667 52),Z6706,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z481,Z3633,Z481,Z481⟩,⟨Z1229,Z5019,Z1229,Z1229⟩,⟨(R u121 Z2093 121),Z5760,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2859,Z7166,Z2859,Z2859⟩⟩,⟨⟨Z672,Z3859,Z672,Z672⟩,⟨(R u91 Z1423 91),Z5308,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 Z2332 46),Z6140,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R u57 Z2956 57),Z7305,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z815,Z4276,Z815,Z815⟩,⟨Z1640,Z5495,Z1640,Z1640⟩,⟨(R u57 Z2490 57),Z6364,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3247,Z7463,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3432,Z7795,(R u68 Z177 68)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z4600,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5647,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2760,Z7058,Z2760,Z2760⟩⟩,⟨⟨(R Z511 u66 66),Z3690,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5113,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2170,Z5788,Z2170,Z2170⟩,⟨Z2875,Z7194,Z2875,Z2875⟩⟩,⟨⟨Z726,Z3890,Z726,Z726⟩,⟨(R (R Z1498 u85 85) u94 94),Z5371,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2388,Z6196,Z2388,Z2388⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7342,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4348,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5527,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2556 52),Z6462,(R u52 Z2556 52),(R u52 Z2556 52)⟩,⟨Z3272,Z7511,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3491,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u21 Z1162 21),Z4660,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1973 37),Z5696,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2794,Z7083,Z2794,Z2794⟩⟩,⟨⟨(R Z588 u44 44),Z3746,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1357,Z5207,Z1357,Z1357⟩,⟨(R u108 Z2257 108),Z5848,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R Z2907 u116 116),Z7233,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z761,Z4120,Z761,Z761⟩,⟨(R u30 Z1518 30),Z5408,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2425,Z6254,Z2425,Z2425⟩,⟨(R u121 Z3142 121),Z7389,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z916,Z4415,Z916,Z916⟩,⟨(R Z1763 u66 66),Z5568,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2593 u116 116),Z6552,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3292,Z7558,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3312,Z7666,(R u1 Z11 1)⟩,⟨(R u91 Z980 91),Z4488,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1840 u4 4) u44 44),Z5596,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u52 Z2655 52),Z6622,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3598,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1208,Z4728,Z1208,Z1208⟩,⟨Z2045,Z5741,Z2045,Z2045⟩,⟨Z2836,Z7136,Z2836,Z2836⟩⟩,⟨⟨(R Z642 u5 5),Z3820,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1395 27),Z5292,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6112,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u121 Z2943 121),Z7285,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4228,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1590 91),Z5452,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2460 u44 44),Z6337,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨(R (R Z3210 u94 94) u110 110),Z7433,(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3386,Z7760,(R u1 Z101 1)⟩,⟨(R u21 Z1057 21),Z4552,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1885 37),Z5623,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2703 37),Z7039,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z486,Z3642,Z486,Z486⟩,⟨Z1236,Z5043,Z1236,Z1236⟩,⟨Z2117,Z5774,Z2117,Z2117⟩,⟨Z2863,Z7173,Z2863,Z2863⟩⟩,⟨⟨(R u46 Z678 46),Z3863,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u91 Z1427 91),Z5328,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u46 Z2341 46),Z6159,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u121 Z2976 121),Z7311,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4292,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1650,Z5507,Z1650,Z1650⟩,⟨(R u121 Z2523 121),Z6372,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3259,Z7480,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3437,Z7811,(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u30 Z1113 30),Z4616,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u101 Z1937 101),Z5658,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2768,Z7065,Z2768,Z2768⟩⟩,⟨⟨(R u27 Z528 27),Z3696,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5159,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2195 u44 44),Z5805,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2879,Z7201,Z2879,Z2879⟩⟩,⟨⟨Z733,Z4072,Z733,Z733⟩,⟨(R u30 Z1504 30),Z5379,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2401,Z6204,Z2401,Z2401⟩,⟨(R Z3075 u44 44),Z7359,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z898,Z4364,Z898,Z898⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5537,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2573,Z6482,Z2573,Z2573⟩,⟨Z3276,Z7528,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z346,Z3517,Z346,Z346⟩,⟨Z1181,Z4676,Z1181,Z1181⟩,⟨(R u101 Z1987 101),Z5706,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2802,Z7090,Z2802,Z2802⟩⟩,⟨⟨(R u68 Z593 68),Z3752,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u27 Z1377 27),Z5230,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2261 108),Z5852,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2917 57),Z7248,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z766,Z4152,Z766,Z766⟩,⟨(R u30 Z1525 30),Z5413,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2430,Z6264,Z2430,Z2430⟩,⟨(R u121 Z3150 121),Z7396,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z927,Z4428,Z927,Z927⟩,⟨Z1786,Z5574,Z1786,Z1786⟩,⟨(R u52 Z2600 52),Z6562,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3296,Z7565,Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3316,Z7685,(R (R u1 Z18 1) u5 5)⟩,⟨(R u52 Z1002 52),Z4504,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u108 Z1849 108),Z5601,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u52 Z2659 52),Z6678,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3604,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1212,Z4935,Z1212,Z1212⟩,⟨(R Z2060 u72 72),Z5745,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨Z2845,Z7143,Z2845,Z2845⟩⟩,⟨⟨Z648,Z3825,Z648,Z648⟩,⟨(R u27 Z1399 27),Z5296,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2291 37),Z6122,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2947 57),Z7292,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u8 Z797 8),Z4244,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1597 91),Z5462,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2469,Z6341,Z2469,Z2469⟩,⟨Z3233,Z7450,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3395,Z7767,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4568,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1891 101),Z5632,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7045,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z497,Z3656,Z497,Z497⟩,⟨Z1245,Z5082,Z1245,Z1245⟩,⟨(R u46 Z2135 46),Z5778,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨Z2867,Z7179,Z2867,Z2867⟩⟩,⟨⟨(R u46 (R u30 Z687 30) 46),Z3875,(R u46 (R u30 Z687 30) 46),(R u46 (R u30 Z687 30) 46)⟩,⟨Z1446,Z5339,Z1446,Z1446⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6166,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R u121 Z2980 121),Z7318,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4308,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1654 u94 94),Z5515,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2537,Z6392,Z2537,Z2537⟩,⟨Z3264,Z7487,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72),Z3445,Z7846,(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z1140 70),Z4632,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u37 Z1959 37),Z5671,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2777 u38 38),Z7070,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u91 Z550 91),Z3716,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u30 Z1324 30),Z5180,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2222,Z5833,Z2222,Z2222⟩,⟨Z2893,Z7207,Z2893,Z2893⟩⟩,⟨⟨Z752,Z4088,Z752,Z752⟩,⟨(R u30 Z1509 30),Z5384,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2407,Z6225,Z2407,Z2407⟩,⟨(R Z3100 u116 116),Z7365,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z906,Z4384,Z906,Z906⟩,⟨(R Z1734 u38 38),Z5545,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2585,Z6488,Z2585,Z2585⟩,⟨Z3280,Z7534,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3524,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1193,Z4687,Z1193,Z1193⟩,⟨(R u101 Z1997 101),Z5715,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2806,Z7108,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z602 68),Z3763,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1381 91),Z5241,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2265 108),Z5858,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2931 121),Z7255,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z772,Z4168,Z772,Z772⟩,⟨(R u27 Z1558 27),Z5426,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2434,Z6294,Z2434,Z2434⟩,⟨(R u46 Z3172 46),Z7402,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R Z934 u66 66),Z4444,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1791,Z5579,Z1791,Z1791⟩,⟨(R Z2641 u116 116),Z6570,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3300,Z7647,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3326,Z7736,(R u65 Z31 65)⟩,⟨(R u68 Z1021 68),Z4520,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u68 Z1857 68),Z5606,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u52 Z2663 52),Z6701,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z459,Z3617,Z459,Z459⟩,⟨(R u8 Z1220 8),Z4989,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2064,Z5750,Z2064,Z2064⟩,⟨Z2855,Z7150,Z2855,Z2855⟩⟩,⟨⟨(R Z668 u69 69),Z3840,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1403 27),Z5302,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2320 101),Z6132,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2951 57),Z7298,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z807,Z4260,Z807,Z807⟩,⟨(R u30 Z1621 30),Z5490,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R u108 Z2479 108),Z6348,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3240,Z7456,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3415,Z7775,(R u65 Z127 65)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z4584,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u101 Z1896 101),Z5639,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2738 101),Z7052,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z506 u66 66),Z3666,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R Z1252 u72 72),Z5100,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2147 108),Z5783,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u52 Z2871 52),Z7188,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u70 Z702 70),Z3883,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u30 (R u21 Z1456 21) 30),Z5367,(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6180,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7335,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4328,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1658 u94 94),Z5519,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2547,Z6454,Z2547,Z2547⟩,⟨Z3268,Z7504,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z3470,(R u70 (R (R Z298 u66 66) u69 69) 70),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨(R u21 Z1152 21),Z4648,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1969 37),Z5690,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2786,Z7077,Z2786,Z2786⟩⟩,⟨⟨(R u91 Z558 91),Z3724,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1347,Z5201,Z1347,Z1347⟩,⟨(R u108 Z2253 108),Z5841,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2900,Z7214,Z2900,Z2900⟩⟩,⟨⟨Z757,Z4104,Z757,Z757⟩,⟨(R u30 Z1513 30),Z5402,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2416,Z6238,Z2416,Z2416⟩,⟨(R u121 Z3132 121),Z7372,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z910,Z4400,Z910,Z910⟩,⟨Z1759,Z5549,Z1759,Z1759⟩,⟨(R Z2589 u116 116),Z6536,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3284,Z7541,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3564,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1197 u85 85),Z4700,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2009,Z5732,Z2009,Z2009⟩,⟨Z2811,Z7115,Z2811,Z2811⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3799,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u91 Z1385 91),Z5256,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2269 108),Z5870,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2935 121),Z7262,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z776,Z4184,Z776,Z776⟩,⟨(R u27 Z1566 27),Z5431,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u46 Z2439 46),Z6310,(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨(R u46 (R u30 Z3178 30) 46),Z7409,(R u46 (R u30 Z3178 30) 46),(R u46 (R u30 Z3178 30) 46)⟩⟩,⟨⟨(R u27 Z954 27),Z4460,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1814,Z5587,Z1814,Z1814⟩,⟨Z2646,Z6592,Z2646,Z2646⟩,⟨Z3304,Z7652,Z3304,Z3304⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3309,Z7662,(R u1 Z7 1)⟩,⟨(R u91 Z973 91),Z4476,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u52 Z1821 52),Z5593,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2652 52),Z6618,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R u8 (R (R Z379 u4 4) u6 6) 8),Z3574,(R u8 (R (R Z379 u4 4) u6 6) 8),(R u8 (R (R Z379 u4 4) u6 6) 8)⟩,⟨(R u8 Z1204 8),Z4716,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2030 8),Z5738,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2829,Z7132,Z2829,Z2829⟩⟩,⟨⟨Z618,Z3816,Z618,Z618⟩,⟨(R u91 Z1391 91),Z5266,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2274 108),Z6106,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2940 121),Z7270,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4212,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u91 Z1584 91),Z5443,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u46 Z2450 46),Z6318,(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨(R (R Z3207 u94 94) u110 110),Z7429,(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3341,Z7745,(R u1 Z44 1)⟩,⟨(R Z1037 u116 116),Z4540,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1880 37),Z5614,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u52 Z2670 52),Z6708,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z482,Z3635,Z482,Z482⟩,⟨Z1231,Z5020,Z1231,Z1231⟩,⟨(R u121 Z2100 121),Z5767,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u52 Z2860 52),Z7170,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u30 Z674 30),Z3860,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1424 91),Z5313,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 Z2333 46),Z6150,(R u46 Z2333 46),(R u46 Z2333 46)⟩,⟨(R u121 Z2973 121),Z7306,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z816,Z4280,Z816,Z816⟩,⟨Z1641,Z5499,Z1641,Z1641⟩,⟨Z2511,Z6366,Z2511,Z2511⟩,⟨Z3251,Z7465,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3433,Z7796,(R u68 Z187 68)⟩,⟨(R u30 Z1106 30),Z4604,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u101 Z1932 101),Z5648,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2762,Z7059,Z2762,Z2762⟩⟩,⟨⟨Z512,Z3691,Z512,Z512⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5142,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2181,Z5796,Z2181,Z2181⟩,⟨(R u52 Z2876 52),Z7197,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z728,Z4052,Z728,Z728⟩,⟨(R u30 Z1501 30),Z5376,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2389,Z6198,Z2389,Z2389⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7353,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z883,Z4352,Z883,Z883⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5529,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2557 52),Z6464,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3273,Z7522,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3493,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u21 Z1163 21),Z4664,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1974 37),Z5700,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2797,Z7085,Z2797,Z2797⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3747,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R Z1358 u94 94),Z5208,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2258 108),Z5849,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R Z2908 u116 116),Z7235,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z763,Z4132,Z763,Z763⟩,⟨(R u30 Z1519 30),Z5409,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2426,Z6256,Z2426,Z2426⟩,⟨(R u121 Z3143 121),Z7390,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z920,Z4416,Z920,Z920⟩,⟨Z1765,Z5570,Z1765,Z1765⟩,⟨Z2594,Z6558,Z2594,Z2594⟩,⟨Z3293,Z7559,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3313,Z7679,(R u1 Z15 1)⟩,⟨(R u91 Z982 91),Z4492,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1845,Z5597,Z1845,Z1845⟩,⟨(R u52 Z2656 52),Z6624,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u1 Z415 1),Z3601,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u8 Z1209 8),Z4732,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2054,Z5742,Z2054,Z2054⟩,⟨Z2837,Z7137,Z2837,Z2837⟩⟩,⟨⟨(R Z643 u5 5),Z3821,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1396 27),Z5293,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6114,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R u121 Z2944 121),Z7286,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4232,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1591 91),Z5458,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2466 108),Z6338,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3211,Z7444,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3388,Z7761,(R u1 Z103 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4556,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5626,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7041,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z488,Z3644,Z488,Z488⟩,⟨Z1238,Z5047,Z1238,Z1238⟩,⟨(R u46 Z2122 46),Z5775,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u52 Z2864 52),Z7174,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R u46 (R u30 Z681 30) 46),Z3864,(R u46 (R u30 Z681 30) 46),(R u46 (R u30 Z681 30) 46)⟩,⟨(R u91 Z1428 91),Z5334,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u46 Z2342 46),Z6160,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R u121 Z2977 121),Z7312,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4296,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1651,Z5508,Z1651,Z1651⟩,⟨(R u121 Z2525 121),Z6382,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3260,Z7481,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3439,Z7815,(R u68 (R Z191 u66 66) 68)⟩,⟨(R u70 Z1133 70),Z4620,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u101 (R u70 Z1938 70) 101),Z5661,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,⟨Z2771,Z7066,Z2771,Z2771⟩⟩,⟨⟨(R u27 Z531 27),Z3706,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5172,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2201 108),Z5812,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2887,Z7203,Z2887,Z2887⟩⟩,⟨⟨Z735,Z4076,Z735,Z735⟩,⟨(R u30 Z1505 30),Z5380,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2403,Z6214,Z2403,Z2403⟩,⟨(R u108 Z3090 108),Z7360,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z901,Z4372,Z901,Z901⟩,⟨Z1712,Z5538,Z1712,Z1712⟩,⟨Z2574,Z6484,Z2574,Z2574⟩,⟨Z3277,Z7529,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3519,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1182,Z4679,Z1182,Z1182⟩,⟨(R u101 Z1988 101),Z5711,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2803,Z7092,Z2803,Z2803⟩⟩,⟨⟨(R u108 Z595 108),Z3756,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1378 91),Z5231,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2262 108),Z5853,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2918 57),Z7249,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z768,Z4156,Z768,Z768⟩,⟨(R u30 Z1526 30),Z5420,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2431,Z6282,Z2431,Z2431⟩,⟨Z3155,Z7397,Z3155,Z3155⟩⟩,⟨⟨(R Z930 u66 66),Z4432,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1787,Z5575,Z1787,Z1787⟩,⟨(R u52 Z2604 52),Z6564,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3297,Z7566,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,Z7686,(R u65 Z25 65)⟩,⟨(R u52 Z1004 52),Z4508,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u68 Z1851 68),Z5602,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u52 Z2660 52),Z6680,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3613,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u8 Z1215 8),Z4972,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2061 u72 72),Z5747,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨Z2850,Z7144,Z2850,Z2850⟩⟩,⟨⟨Z656,Z3830,Z656,Z656⟩,⟨(R u27 Z1400 27),Z5297,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2313 101),Z6123,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2948 57),Z7293,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z800,Z4248,Z800,Z800⟩,⟨(R u91 Z1598 91),Z5463,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2470,Z6342,Z2470,Z2470⟩,⟨Z3234,Z7451,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3403,Z7771,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4572,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1892 101),Z5634,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2729 101),Z7048,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z498,Z3661,Z498,Z498⟩,⟨(R Z1248 u72 72),Z5084,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u46 Z2136 46),Z5779,(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨Z2868,Z7180,Z2868,Z2868⟩⟩,⟨⟨(R u46 (R u30 Z690 30) 46),Z3880,(R u46 (R u30 Z690 30) 46),(R u46 (R u30 Z690 30) 46)⟩,⟨Z1447,Z5340,Z1447,Z1447⟩,⟨(R u46 (R Z2351 u38 38) 46),Z6170,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨(R u121 Z2981 121),Z7319,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4312,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1655 u94 94),Z5516,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2541,Z6393,Z2541,Z2541⟩,⟨Z3265,Z7488,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72),Z3446,Z7847,(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72)⟩,⟨(R (R Z1143 u85 85) u94 94),Z4636,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u37 Z1960 37),Z5684,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2778 u38 38),Z7072,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z554 91),Z3718,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u30 Z1325 30),Z5181,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u108 Z2250 108),Z5837,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2894,Z7210,Z2894,Z2894⟩⟩,⟨⟨Z753,Z4092,Z753,Z753⟩,⟨(R u30 Z1510 30),Z5390,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2411,Z6226,Z2411,Z2411⟩,⟨Z3105,Z7367,Z3105,Z3105⟩⟩,⟨⟨Z907,Z4388,Z907,Z907⟩,⟨(R Z1735 u38 38),Z5546,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2586,Z6490,Z2586,Z2586⟩,⟨Z3281,Z7536,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3525,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1194,Z4688,Z1194,Z1194⟩,⟨(R u101 Z1998 101),Z5716,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2807,Z7109,Z2807,Z2807⟩⟩,⟨⟨Z603,Z3764,Z603,Z603⟩,⟨(R u91 Z1382 91),Z5244,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2266 108),Z5863,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2932 121),Z7256,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z773,Z4176,Z773,Z773⟩,⟨(R u27 Z1559 27),Z5427,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2435,Z6296,Z2435,Z2435⟩,⟨(R u30 Z3173 30),Z7403,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R Z935 u66 66),Z4448,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1797,Z5580,Z1797,Z1797⟩,⟨(R Z2642 u116 116),Z6571,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3301,Z7649,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3327,Z7738,(R u65 Z32 65)⟩,⟨Z1026,Z4524,Z1026,Z1026⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5610,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R u52 Z2664 52),Z6702,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z472,Z3619,Z472,Z472⟩,⟨(R u8 Z1221 8),Z5000,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u57 Z2067 57),Z5751,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2856,Z7151,Z2856,Z2856⟩⟩,⟨⟨(R Z669 u69 69),Z3841,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1404 27),Z5303,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2322 101),Z6134,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2952 57),Z7299,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z809,Z4264,Z809,Z809⟩,⟨(R u30 Z1622 30),Z5492,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u108 Z2480 108),Z6354,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3241,Z7458,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3417,Z7788,(R u65 Z130 65)⟩,⟨(R u21 Z1099 21),Z4588,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1898 101),Z5641,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2740 101),Z7053,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z507 u66 66),Z3668,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R Z1253 u72 72),Z5104,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2157 108),Z5784,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u52 Z2872 52),Z7190,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u70 Z708 70),Z3885,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5368,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6186,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7338,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4332,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1659,Z5521,Z1659,Z1659⟩,⟨(R u52 Z2553 52),Z6456,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3269,Z7507,Z3269,Z3269⟩⟩⟩,⟨⟨⟨Z300,Z3472,Z300,Z300⟩,⟨Z1158,Z4652,Z1158,Z1158⟩,⟨(R u37 Z1970 37),Z5691,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2788,Z7079,Z2788,Z2788⟩⟩,⟨⟨Z560,Z3742,Z560,Z560⟩,⟨(R Z1354 u94 94),Z5202,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2254 108),Z5842,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2901,Z7228,Z2901,Z2901⟩⟩,⟨⟨Z758,Z4108,Z758,Z758⟩,⟨(R u30 Z1514 30),Z5403,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2418,Z6240,Z2418,Z2418⟩,⟨(R u121 Z3136 121),Z7374,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z911,Z4404,Z911,Z911⟩,⟨(R Z1760 u66 66),Z5550,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R Z2590 u116 116),Z6538,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3288,Z7543,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u8 Z373 8),Z3566,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R Z1198 u85 85),Z4704,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2011,Z5734,Z2011,Z2011⟩,⟨Z2813,Z7116,Z2813,Z2813⟩⟩,⟨⟨(R u108 Z607 108),Z3810,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1387 91),Z5262,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2270 108),Z5871,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2936 121),Z7263,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z777,Z4192,Z777,Z777⟩,⟨(R u27 Z1570 27),Z5432,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2443,Z6312,Z2443,Z2443⟩,⟨Z3186,Z7410,Z3186,Z3186⟩⟩,⟨⟨(R u91 Z964 91),Z4463,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1815,Z5588,Z1815,Z1815⟩,⟨(R u52 Z2648 52),Z6594,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3305,Z7655,Z3305,Z3305⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41359 ok41359)
