import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s42232 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3244315) (lf 990882084149346340) (lf 286739)) (node (lf 11879702697) (lf 1035935127954047016) (lf 11879702697) (lf 11879702697)) (node (lf 1925339) (lf 7896107269240841109532) (lf 1925339) (lf 1925339)) (node (lf 1925227) (lf 1112496872717058108) (lf 1925227) (lf 1925227))) (node (node (lf 2080579607) (lf 3195211) (lf 1062970470150537308) (lf 2080579607)) (node (lf 3825541145) (lf 954870335466537012) (lf 3825541145) (lf 3825541145)) (node (lf 14967038103) (lf 9297933724652820332584) (lf 14967038103) (lf 14967038103)) (node (lf 1153052362329948336) (lf 14764703786) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1288063580369010710) (lf 3441021) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 139101174472861) (lf 1117002671837872200) (lf 139101174472861) (lf 139101174472861)) (node (lf 9298167940976408625308) (lf 9298167914032467279916) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16712114409) (lf 7305604288900155785236) (lf 16712114409) (lf 16712114409))) (node (node (lf 15503532199) (lf 963856091493089308) (lf 15503532199) (lf 15503532199)) (node (lf 1614019) (lf 7084252369413516525592) (lf 1614019) (lf 1614019)) (node (lf 107598678058756990325784612) (lf 9298276023513268551766) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 140204578824415) (lf 1071953478673088538) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1335443) (lf 3457321) (lf 8191237164420267802660) (lf 1335443)) (node (lf 33538661720085) (lf 900827139401121836) (lf 33538661720085) (lf 33538661720085)) (node (lf 1062970472298815684) (lf 9371909845535072895004) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 13429788191944845590604) (lf 11812372500) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 101715631349909) (lf 3539287) (lf 8707908141265799938108) (lf 101715631349909)) (node (lf 67623924883483) (lf 878307492936286266) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711852233) (lf 9298059825442386935848) (lf 16711852233) (lf 16711852233)) (node (lf 2007219) (lf 107764756545596) (lf 2007219) (lf 2007219))) (node (node (lf 106113677910169) (lf 756688309610414104) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341807) (lf 1135023663659057236) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918370892693662) (lf 9150611976940543574062) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 17114816699) (lf 7231862348601457147924) (lf 17114816699) (lf 17114816699))) (node (node (lf 128105521160357) (lf 774706006654812190) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630279) (lf 9371657643955939688476) (lf 1630279) (lf 1630279)) (node (lf 8707908163813707907236) (lf 1704115) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 70926889394241) (lf 990882088713158692) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1188989886728962054) (lf 3359031) (lf 1044938474622779434) (lf 1188989886728962054)) (node (lf 9002857884217955877012) (lf 1144021519279570988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 6346436652957855711262) (lf 5839167571) (lf 5839167571)) (node (lf 13503584176538450182222) (lf 122056126218266) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 8043618172539944263818) (lf 3539301) (lf 1062963874557165638) (lf 8043618172539944263818)) (node (lf 33539064504365) (lf 1144016569262653498) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376087579) (lf 7084360466799689891884) (lf 6376087579) (lf 6376087579)) (node (lf 8389566549) (lf 13960265798) (lf 8389566549) (lf 8389566549))) (node (node (lf 15235063971) (lf 963853892469833752) (lf 15235063971) (lf 15235063971)) (node (lf 1581121) (lf 1026943869671735392) (lf 1581121) (lf 1581121)) (node (lf 141302345490593) (lf 8486529196882861523002) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224768237) (lf 7305793440084505690132) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 59927477723179) (lf 1008893187278503966) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729259987013) (lf 7379472334386467536924) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394278) (lf 1112496870032703508) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 17249018081) (lf 108863463620678) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10182981046451145187346) (lf 3440961) (lf 1153049056546455594) (lf 10182981046451145187346)) (node (lf 1466519) (lf 1026927929101942830) (lf 1466519) (lf 1466519)) (node (lf 16443482325) (lf 9150539910550412492830) (lf 16443482325) (lf 16443482325)) (node (lf 16040927409) (lf 17181180032) (lf 16040927409) (lf 16040927409))) (node (node (lf 103914654638235) (lf 3359091) (lf 103914654638235) (lf 103914654638235)) (node (lf 95507501207548606221221916) (lf 1116999922857476160) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 68725987057693) (lf 9298059827641410191404) (lf 68725987057693) (lf 68725987057693)) (node (lf 991351) (lf 140752253354076) (lf 991351) (lf 991351))) (node (node (lf 99517413499013) (lf 756690508633669660) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197728417) (lf 1135032459752079460) (lf 141300197728417) (lf 141300197728417)) (node (lf 15772475619) (lf 8486529204579442917448) (lf 15772475619) (lf 15772475619)) (node (lf 9445872513900345131228) (lf 87971265331226) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 61026049810471) (lf 878300894658461736) (lf 61026049810471) (lf 61026049810471)) (node (lf 876623) (lf 9297942725255005323292) (lf 876623) (lf 876623)) (node (lf 13282128667113555558440) (lf 129754385875052) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178761) (lf 999906880153960516) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 882802294994272292) (lf 1106053)) (node (lf 12953460909) (lf 1135014319756378152) (lf 12953460909) (lf 12953460909)) (node (lf 6241755205) (lf 9150485866255372320796) (lf 6241755205) (lf 6241755205)) (node (lf 16040960235) (lf 1112511166905303108) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671562903) (lf 3342667) (lf 1071978768916922462) (lf 10671562903)) (node (lf 12416622761) (lf 1008913530995081268) (lf 12416622761) (lf 12416622761)) (node (lf 14430150857) (lf 9150368779262130241576) (lf 14430150857) (lf 14430150857)) (node (lf 958563) (lf 15972810794) (lf 958563) (lf 958563))) (node (node (lf 122606352326811) (lf 3383707) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100905906333) (lf 1144024264971190339) (lf 139100905906333) (lf 139100905906333)) (node (lf 69825498701855) (lf 9298185928430976794668) (lf 69825498701855) (lf 69825498701855)) (node (lf 16712016057) (lf 8707556838504631844884) (lf 16712016057) (lf 16712016057))) (node (node (lf 15503515783) (lf 1026906486276390940) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 9371846792941266337816) (lf 1613893) (lf 1613893)) (node (lf 130307497681061) (lf 9150621013826612281444) (lf 130307497681061) (lf 130307497681061)) (node (lf 9445881521099733975230) (lf 8560136011600552755226) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074183301) (lf 3309867) (lf 1044949473765949476) (lf 11074183301)) (node (lf 93091568007182266614972436) (lf 963877534184423468) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 7449862223) (lf 9298167905236374257692) (lf 7449862223) (lf 7449862223)) (node (lf 110016824868412175078228012) (lf 13959856148) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 828750302635278484) (lf 3342685) (lf 8707755023276515573828) (lf 828750302635278484)) (node (lf 105016045559963) (lf 954870335869190202) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101141145) (lf 9298113868637915480104) (lf 15101141145) (lf 15101141145)) (node (lf 2056419) (lf 127555966140476) (lf 2056419) (lf 2056419))) (node (node (lf 123705863938201) (lf 783709907374686232) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341871) (lf 1008923973604081750) (lf 8523341871) (lf 8523341871)) (node (lf 193520556818524) (lf 8265042167208377647162) (lf 193520556818524) (lf 193520556818524)) (node (lf 70926889607261) (lf 846758097832984596) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 1044931881915957412) (lf 810734803673841694) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 98531217785703672605851654) (lf 7379454319987958022172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 15570722920) (lf 1892455) (lf 1892455)) (node (lf 17249067261) (lf 11812470826) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1204243) (lf 3506487) (lf 999906875724562474) (lf 1204243)) (node (lf 516135) (lf 878304193596047406) (lf 516135) (lf 516135)) (node (lf 12544308438262509879364) (lf 7822194193255813709854) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114718443) (lf 11007164452) (lf 17114718443) (lf 17114718443))) (node (node (lf 1946378261) (lf 3457383) (lf 1153042464845594716) (lf 1946378261)) (node (lf 68723570860077) (lf 954868683447631936) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853147) (lf 8264979109117012951084) (lf 14832853147) (lf 14832853147)) (node (lf 7852433461) (lf 129755660517446) (lf 7852433461) (lf 7852433461))) (node (node (lf 29140078370853) (lf 1026904287253135384) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441222253865320508) (lf 1117015862219309152) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 141302345474257) (lf 9298276008120105762874) (lf 141302345474257) (lf 141302345474257)) (node (lf 139105067180221) (lf 936857584076898324) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7315365933) (lf 1035914785042776094) (lf 7315365933) (lf 7315365933)) (node (lf 114912455614661) (lf 8412490002516081475612) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 98417029365786) (lf 1908841) (lf 1908841)) (node (lf 9482770506747171569856) (lf 129754184548460) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 99516339658901) (lf 3178821) (lf 114362364067908) (lf 99516339658901)) (node (lf 1368215) (lf 1116999921649516590) (lf 1368215) (lf 1368215)) (node (lf 16443416725) (lf 9298185920734395400222) (lf 16443416725) (lf 16443416725)) (node (lf 17248919785) (lf 108862657576996) (lf 17248919785) (lf 17248919785))) (node (node (lf 121508719730843) (lf 3375481) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472891) (lf 1144021520621748288) (lf 139101174472891) (lf 139101174472891)) (node (lf 105180088500219139439820828) (lf 8412670155297269645356) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2040055) (lf 140752387571806) (lf 2040055) (lf 2040055))) (node (node (lf 8412526040113757855906) (lf 783712106397941788) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197630113) (lf 1117019160754192486) (lf 141300197630113) (lf 141300197630113)) (node (lf 1876069) (lf 9371981927318366765128) (lf 1876069) (lf 1876069)) (node (lf 9335178535360133824700) (lf 891800697484918810) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1360147564766552102) (lf 878307491728326696) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 12175328519692063703106) (lf 7084387479601361141788) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 128108608659625) (lf 1112496871106445348) (lf 128108608659625) (lf 128108608659625)) (node (lf 3244301) (lf 990900780410830918) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 7231970443788607258660) (lf 1597573)) (node (lf 434227) (lf 878297596391964716) (lf 434227) (lf 434227)) (node (lf 761933) (lf 8412670146501176623132) (lf 761933) (lf 761933)) (node (lf 16846282987) (lf 127557308932200) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429708439) (lf 3473749) (lf 7305793462074738245692) (lf 14429708439)) (node (lf 12953526425) (lf 1035935128759353396) (lf 12953526425) (lf 12953526425)) (node (lf 16711950551) (lf 8412553059507934543912) (lf 16711950551) (lf 16711950551)) (node (lf 1007667) (lf 13288996934) (lf 1007667) (lf 1007667))) (node (node (lf 999887088878043286) (lf 3506559) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 9298023808194401632412) (lf 1008922874092453972) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140202833862871) (lf 9298276000423524368428) (lf 140202833862871) (lf 140202833862871)) (node (lf 8389615723) (lf 846764700808478740) (lf 8389615723) (lf 8389615723))) (node (node (lf 7046766631) (lf 1116978478823964700) (lf 7046766631) (lf 7046766631)) (node (lf 11953940565911115702338) (lf 6862900449926877265948) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 134705812644037) (lf 9372063007504822370404) (lf 134705812644037) (lf 134705812644037)) (node (lf 70927023841401) (lf 8191246166121964421146) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 581639) (lf 3440943) (lf 103365904662570) (lf 581639)) (node (lf 103915996881045) (lf 1026927928967725100) (lf 103915996881045) (lf 103915996881045)) (node (lf 14966972615) (lf 9298185919634883772444) (lf 14966972615) (lf 14966972615)) (node (lf 16980484325) (lf 129752305074196) (lf 16980484325) (lf 16980484325))) (node (node (lf 50031738740763) (lf 3375457) (lf 1071971073677705284) (lf 50031738740763)) (node (lf 9224227824150620029082) (lf 1026922978950807610) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008923978503880856) (lf 9150611973642008690728) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1859763) (lf 108864805060676) (lf 1859763) (lf 1859763))) (node (node (lf 1008894837821505688) (lf 837753102903230488) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953575583) (lf 1035945571368353878) (lf 12953575583) (lf 12953575583)) (node (lf 15101321437) (lf 8265096210403906191418) (lf 15101321437) (lf 15101321437)) (node (lf 70926889492541) (lf 882802293920530452) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 32438747504683) (lf 864777999202385950) (lf 32438747504683) (lf 32438747504683)) (node (lf 127007083520135) (lf 8486258964412544385052) (lf 127007083520135) (lf 127007083520135)) (node (lf 108203214782563847118798886) (lf 15973376110) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969537) (lf 120957017227306) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 10403111059) (lf 3440955) (lf 114362497417258) (lf 10403111059)) (node (lf 93696104730989123072213014) (lf 900827139535339566) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12544308438262509764628) (lf 9150359766565317345310) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17114718415) (lf 13154648132) (lf 17114718415) (lf 17114718415))) (node (node (lf 6241361947) (lf 3244397) (lf 9445732885811436437596) (lf 6241361947)) (node (lf 68723839311925) (lf 1008911878976176192) (lf 68723839311925) (lf 68723839311925)) (node (lf 14698569883) (lf 9298023798844391161900) (lf 14698569883) (lf 14698569883)) (node (lf 16712114357) (lf 15570960488) (lf 16712114357) (lf 16712114357))) (node (node (lf 10773348923201055662114) (lf 1116976279800709144) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 106115691421857) (lf 1135030264486920288) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101206689) (lf 9298113886230101524552) (lf 15101206689) (lf 15101206689)) (node (lf 141304224719037) (lf 990906277163663380) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 130304812916909) (lf 1135014319085289502) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638012103) (lf 6862972507520915324956) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755017) (lf 1112511164086730778) (lf 66527500755017) (lf 66527500755017)) (node (lf 3318163) (lf 990895282852692028) (lf 3318163) (lf 3318163)))) (node (node (node (lf 117110136348821) (lf 3293509) (lf 1071964475265761348) (lf 117110136348821)) (node (lf 1515577) (lf 1144021519413788718) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 6862963506918730334248) (lf 1761367) (lf 1761367)) (node (lf 17248919729) (lf 127554355527716) (lf 17248919729) (lf 17248919729))) (node (node (lf 121508719730837) (lf 3473785) (lf 121508719730837) (lf 121508719730837)) (node (lf 103916399599773) (lf 963880284506996808) (lf 103916399599773) (lf 103916399599773)) (node (lf 123709890928797) (lf 9371900847131911159852) (lf 123709890928797) (lf 123709890928797)) (node (lf 2039929) (lf 130857722298476) (lf 2039929) (lf 2039929))) (node (node (lf 8412526040113757855876) (lf 837755301926486044) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9445602264933595480224) (lf 1144040758518464614) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 59930162520101) (lf 8412724220483030745172) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023726655) (lf 1044923084815794202) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 1071961176731410598) (lf 954870334661230632) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1925325) (lf 8412553052910864777244) (lf 1925325) (lf 1925325)) (node (lf 16712016101) (lf 129754385449002) (lf 16712016101) (lf 16712016101)) (node (lf 3227925) (lf 1044956070567280732) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597575) (lf 3326245) (lf 8707709969688055742500) (lf 1597575)) (node (lf 1466531) (lf 878304193461829676) (lf 1466531) (lf 1466531)) (node (lf 15906513101) (lf 9371900838335818137628) (lf 15906513101) (lf 15906513101)) (node (lf 59930565189677) (lf 84672327663636) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1261038683667218452) (lf 3408215) (lf 8781532987974186729532) (lf 1261038683667218452)) (node (lf 16711622809) (lf 1135014320561684532) (lf 16711622809) (lf 16711622809)) (node (lf 16711868569) (lf 8265042157312772997160) (lf 16711868569) (lf 16711868569)) (node (lf 2023669) (lf 15570698344) (lf 2023669) (lf 2023669))) (node (node (lf 999903581552459926) (lf 702645114081869848) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592315) (lf 1035944471856726100) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194702) (lf 9297996778346138517550) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16980599019) (lf 1044923084413141012) (lf 16980599019) (lf 16980599019))) (node (node (lf 128104447402149) (lf 1144000076588236828) (lf 128104447402149) (lf 128104447402149)) (node (lf 7822338331541218279556) (lf 8264852999531353325596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307497435301) (lf 2023600) (lf 130307497435301) (lf 130307497435301)) (node (lf 70927023808577) (lf 90170691239972) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 335897) (lf 3424565) (lf 127555160834090) (lf 335897)) (node (lf 6936804533563976614036) (lf 1116999921515298860) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206735) (lf 9371981903129110954012) (lf 15101206735) (lf 15101206735)) (node (lf 139104127590573) (lf 11812421658) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10404369013426366930962) (lf 3514795) (lf 8560289157077627813956) (lf 10404369013426366930962)) (node (lf 35738222026805) (lf 1116994971498381370) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117015867118911640) (lf 9298194933431208296488) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8121131109) (lf 127556503011396) (lf 8121131109) (lf 8121131109))) (node (node (lf 1008911880453062808) (lf 900803497686532120) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17114325179) (lf 1135024763170685014) (lf 17114325179) (lf 17114325179)) (node (lf 15101321425) (lf 9298113878533520130106) (lf 15101321425) (lf 15101321425)) (node (lf 114852675792889672658419804) (lf 7231970434992514236436) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33538124898341) (lf 954849991749959710) (lf 33538124898341) (lf 33538124898341)) (node (lf 8486430125394151096454) (lf 6420241642551826022428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608413863) (lf 98416223141908) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304224751809) (lf 130852622024746) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 29139004497941) (lf 3309885) (lf 1044957166320730154) (lf 29139004497941)) (node (lf 1515671) (lf 963877534318641198) (lf 1515671) (lf 1515671)) (node (lf 121510330785989) (lf 7822257243650597011486) (lf 121510330785989) (lf 121510330785989)) (node (lf 17248936173) (lf 14899478622) (lf 17248936173) (lf 17248936173))) (node (node (lf 51131384569877) (lf 3162479) (lf 9445804944504986124382) (lf 51131384569877)) (node (lf 33538661785629) (lf 1026927930309902400) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725987057755) (lf 8265042159511796252716) (lf 68725987057755) (lf 68725987057755)) (node (lf 16443547861) (lf 122060555403356) (lf 16443547861) (lf 16443547861))) (node (node (lf 99517413531813) (lf 1143997877564981272) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197744801) (lf 1035953267949748324) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913040483) (lf 8412724213885960978504) (lf 6913040483) (lf 6913040483)) (node (lf 139104664527069) (lf 8560289130689348747284) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 129754989985965) (lf 878296496611885096) (lf 129754989985965) (lf 129754989985965)) (node (lf 15638077641) (lf 8264925057125391384604) (lf 15638077641) (lf 15638077641)) (node (lf 66527500738601) (lf 135802303807548) (lf 66527500738601) (lf 66527500738601)) (node (lf 3482023) (lf 1071960076145508412) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7822230218758660702340) (lf 3227975) (lf 127557308907624) (lf 7822230218758660702340)) (node (lf 8120639541) (lf 878307492533633076) (lf 8120639541) (lf 8120639541)) (node (lf 12618104419007622332438) (lf 8264916056523206393896) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 15638077617) (lf 1441834) (lf 15638077617) (lf 15638077617))) (node (node (lf 990895282651873428) (lf 3219847) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115557138589) (lf 1026930679290298440) (lf 106115557138589) (lf 106115557138589)) (node (lf 8265136760400524181660) (lf 9371909854331165917228) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 13872528070710259515448) (lf 6051225691885624573972) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6912598055) (lf 900805696709787676) (lf 6912598055) (lf 6912598055)) (node (lf 565315) (lf 1144050654123114616) (lf 565315) (lf 565315)) (node (lf 57731139018789) (lf 9372081013107238862932) (lf 57731139018789) (lf 57731139018789)) (node (lf 115457138711701987074490430) (lf 96767358353434) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 130854635823270) (lf 1008913530189774888) (lf 130854635823270) (lf 130854635823270)) (node (lf 1925327) (lf 9371783744745506291740) (lf 1925327) (lf 1925327)) (node (lf 16712016073) (lf 135805256728680) (lf 16712016073) (lf 16712016073)) (node (lf 3424537) (lf 1153051257717391468) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 548883) (lf 3277083) (lf 1044925280483098660) (lf 548883)) (node (lf 12953460911) (lf 1116985075893731368) (lf 12953460911) (lf 12953460911)) (node (lf 1794187) (lf 8265042150715703230492) (lf 1794187) (lf 1794187)) (node (lf 7449976939) (lf 1112511166368432188) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838675991) (lf 3244363) (lf 1071977669405294684) (lf 5838675991)) (node (lf 8120639529) (lf 963869285632622644) (lf 8120639529) (lf 8120639529)) (node (lf 14430036119) (lf 9371720700947792756776) (lf 14430036119) (lf 14430036119)) (node (lf 1153052362061512880) (lf 14898937898) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 10551960982613777399830) (lf 3506557) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 103915996946589) (lf 1135017066589290568) (lf 103915996946589) (lf 103915996946589)) (node (lf 1826911) (lf 9371954890327439704108) (lf 1826911) (lf 1826911)) (node (lf 16712114361) (lf 936833394820726804) (lf 16712114361) (lf 16712114361))) (node (node (lf 15503515811) (lf 963877533110681628) (lf 15503515811) (lf 15503515811)) (node (lf 1630403) (lf 9371648634557661675544) (lf 1630403) (lf 1630403)) (node (lf 107598678076771388835266596) (lf 9372081014206750490710) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 140203773386943) (lf 7231970438291049119770) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597587) (lf 3522857) (lf 8560172045895129923620) (lf 1597587)) (node (lf 93089501971846011145191444) (lf 954857688331354156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1695823) (lf 8412724189696705167388) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845590572) (lf 103364025614356) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10805780629) (lf 3178845) (lf 936857587298123844) (lf 10805780629)) (node (lf 94902964506261946789871642) (lf 900822189384204346) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14295834777) (lf 9371846801737359360040) (lf 14295834777) (lf 14295834777)) (node (lf 2056439) (lf 13960183868) (lf 2056439) (lf 2056439))) (node (node (lf 123705863954585) (lf 878294296514854936) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228341791) (lf 1135023667417153620) (lf 4228341791) (lf 4228341791)) (node (lf 9371950412022486253726) (lf 7084387492795500675124) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9372081034554964132026) (lf 8117306064141126238228) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 128105521225897) (lf 878296495940796446) (lf 128105521225897) (lf 128105521225897)) (node (lf 56630151028807) (lf 6346436651858344083484) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003056068993060733092) (lf 1704055) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 70926620958785) (lf 999889287967916068) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1269899) (lf 3408183) (lf 1062952873400696874) (lf 1269899)) (node (lf 516153) (lf 810743599766863918) (lf 516153) (lf 516153)) (node (lf 8043744303020015894674) (lf 7822176178857304195102) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13503516619794991923246) (lf 127553684439066) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 8043618171440365453450) (lf 3359079) (lf 1153035867104739398) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 1144021520219095098) (lf 33539064504349) (lf 33539064504349)) (node (lf 14967087323) (lf 7084387488397454164012) (lf 14967087323) (lf 14967087323)) (node (lf 8389566517) (lf 120959567364166) (lf 8389566517) (lf 8389566517))) (node (node (lf 1017911383462019235) (lf 963877532842246168) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1441187619047702584) (lf 1026943873429831776) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305041) (lf 9150611983537613340730) (lf 15101305041) (lf 15101305041)) (node (lf 141304224768221) (lf 8117450179329202356244) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 7315234859) (lf 1008913529518686238) (lf 7315234859) (lf 7315234859)) (node (lf 4899528773) (lf 7822194192156302082076) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 1112511163684077588) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 17249018049) (lf 13960085664) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10182981059645553156114) (lf 3506497) (lf 882808892869345340) (lf 10182981059645553156114)) (node (lf 1564839) (lf 1035923581135798318) (lf 1564839) (lf 1564839)) (node (lf 14832803989) (lf 9298113863140357341214) (lf 14832803989) (lf 14832803989)) (node (lf 17248936145) (lf 11006197796) (lf 17248936145) (lf 17248936145))) (node (node (lf 121506840682651) (lf 3391859) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115557187765) (lf 1135012668542779456) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725718556749) (lf 9371846803936382615596) (lf 68725718556749) (lf 68725718556749)) (node (lf 1040503) (lf 127558247841886) (lf 1040503) (lf 1040503))) (node (node (lf 125906229502117) (lf 878294296783290396) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115288670369) (lf 1135032463510175844) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 9150611991234194735176) (lf 15504007331) (lf 15504007331)) (node (lf 9445872513900345131196) (lf 96767761924122) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 61027123585067) (lf 837761898996252712) (lf 61027123585067) (lf 61027123585067)) (node (lf 745539) (lf 9371729701549977747484) (lf 745539) (lf 745539)) (node (lf 13282196222757367775272) (lf 135805525033068) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3326217) (lf 1044942876427747396) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 990888686051360804) (lf 1138821)) (node (lf 12953460905) (lf 1144006673658003496) (lf 12953460905) (lf 12953460905)) (node (lf 7315497029) (lf 9298059818845317169180) (lf 7315497029) (lf 7315497029)) (node (lf 15906726115) (lf 1112516664463523908) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429659287) (lf 3375445) (lf 1062977067220303976) (lf 14429659287)) (node (lf 12416622745) (lf 1026919680415924276) (lf 12416622745) (lf 12416622745)) (node (lf 16711868629) (lf 7084360464600666636328) (lf 16711868629) (lf 16711868629)) (node (lf 958547) (lf 17180917802) (lf 958547) (lf 958547))) (node (node (lf 122606352326807) (lf 3408255) (lf 122606352326807) (lf 122606352326807)) (node (lf 7084401006900703232156) (lf 1144024269602144328) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 69825364418591) (lf 9371972904725949218860) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445854497302812360888) (lf 738678309751390228) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8486285992611741450374) (lf 1026927927893983260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042054213) (lf 6198817663272125448220) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 9298194966416557129828) (lf 125909316706469) (lf 125909316706469)) (node (lf 9445881518900173848766) (lf 8117450182627737239578) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13221666949) (lf 3440941) (lf 1062963872275464228) (lf 13221666949)) (node (lf 103916265447589) (lf 1008900883859898412) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027448519) (lf 9371954881531346681884) (lf 14027448519) (lf 14027448519)) (node (lf 13429788191944442740780) (lf 120956211920916) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1269787) (lf 3162463) (lf 990906280384888900) (lf 1269787)) (node (lf 138001394393243) (lf 963872584167505978) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711950489) (lf 8412724196293774934056) (lf 16711950489) (lf 16711950489)) (node (lf 2056403) (lf 129754989428796) (lf 2056403) (lf 2056403))) (node (node (lf 123708011454621) (lf 878297595049787416) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523341855) (lf 1008923977362178134) (lf 8523341855) (lf 8523341855)) (node (lf 1585337444088922204) (lf 9150485882748046737466) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 68727732019293) (lf 882786895388819476) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1044936279962468516) (lf 878300893987373086) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 113812943986823) (lf 7822176177757792567324) (lf 113812943986823) (lf 113812943986823)) (node (lf 57731273482311) (lf 16577790056) (lf 57731273482311) (lf 57731273482311)) (node (lf 141304359002337) (lf 103364830920746) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1812111379) (lf 3522871) (lf 1044942872669356074) (lf 1812111379)) (node (lf 516119) (lf 864786795295408174) (lf 516119) (lf 516119)) (node (lf 12544200348022960848916) (lf 7895981169550786134046) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17114718439) (lf 1310762) (lf 17114718439) (lf 17114718439))) (node (node (lf 33537051025429) (lf 3539303) (lf 1062977069367787624) (lf 33537051025429)) (node (lf 68723570860061) (lf 954870336271843392) (lf 68723570860061) (lf 68723570860061)) (node (lf 14967070931) (lf 8412553061706957799468) (lf 14967070931) (lf 14967070931)) (node (lf 16980582645) (lf 140750776959046) (lf 16980582645) (lf 16980582645))) (node (node (lf 55528357437477) (lf 1026927927625547800) (lf 55528357437477) (lf 55528357437477)) (node (lf 1441222253865320504) (lf 1117015865977405536) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 123709890896033) (lf 9372080998813587701818) (lf 123709890896033) (lf 123709890896033)) (node (lf 139105067049149) (lf 8117459186528457113620) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 11068532865973856059428) (lf 1116979578335592478) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13490512069) (lf 8486276978811053899804) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755045) (lf 135801498451994) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162371) (lf 130853696176238) (lf 3162371) (lf 3162371)))) (node (node (node (lf 117108525703317) (lf 3195205) (lf 990899681972944964) (lf 117108525703317)) (node (lf 2023591) (lf 1135002772938129454) (lf 2023591) (lf 2023591)) (node (lf 134705007206597) (lf 9298194927933650157598) (lf 134705007206597) (lf 134705007206597)) (node (lf 15906709713) (lf 13959987236) (lf 15906709713) (lf 15906709713))) (node (node (lf 103914654638229) (lf 3408249) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399665325) (lf 954873081494143048) (lf 103916399665325) (lf 103916399665325)) (node (lf 105181121531399715726917660) (lf 8486457131592242069548) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2089207) (lf 129757942218856) (lf 2089207) (lf 2089207))) (node (node (lf 8412490009117514285188) (lf 878297595318222876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7121298999747529801888) (lf 1117019164512288870) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 57731139264581) (lf 9298276015816687157320) (lf 57731139264581) (lf 57731139264581)) (node (lf 9445872510601273245884) (lf 114359947968538) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11142328850567594852390) (lf 900812293779554344) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1695949) (lf 7379535384781250838556) (lf 1695949) (lf 1695949)) (node (lf 16712016103) (lf 1062947929356861476) (lf 16712016103) (lf 16712016103)) (node (lf 3260685) (lf 1044943975939375174) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 8117414159328276348964) (lf 1138823)) (node (lf 483379) (lf 810742500255236140) (lf 483379) (lf 483379)) (node (lf 893005) (lf 8486457122796149047324) (lf 893005) (lf 893005)) (node (lf 1126030764565946594) (lf 1112516666208354398) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 7895918115861830975622) (lf 3490133) (lf 8117450201319434911804) (lf 7895918115861830975622)) (node (lf 16711688377) (lf 1116991672963498036) (lf 16711688377) (lf 16711688377)) (node (lf 15101255833) (lf 9150422822457658785832) (lf 15101255833) (lf 15101255833)) (node (lf 811091) (lf 1704112) (lf 811091) (lf 811091))) (node (node (lf 8191210140627843104918) (lf 3539327) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298010295745849426076) (lf 1008922877850550356) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 123710025162911) (lf 9372062976718496792620) (lf 123710025162911) (lf 123710025162911)) (node (lf 8389615675) (lf 882793497827508244) (lf 8389615675) (lf 8389615675))) (node (node (lf 7046766629) (lf 1116999920441557020) (lf 7046766629) (lf 7046766629)) (node (lf 125907840344261) (lf 7379409283991684235292) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705812644005) (lf 9372081021903331885156) (lf 134705812644005) (lf 134705812644005)) (node (lf 70927023841377) (lf 8191345245313766752282) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13355901063) (lf 3457327) (lf 107763951239210) (lf 13355901063)) (node (lf 134702859460773) (lf 1035922481624170540) (lf 134702859460773) (lf 134702859460773)) (node (lf 16040714439) (lf 9371972895929856196636) (lf 16040714439) (lf 16040714439)) (node (lf 15906676941) (lf 130851816718356) (lf 15906676941) (lf 15906676941))) (node (node (lf 10404224882845128286226) (lf 3408225) (lf 8560280149878373056580) (lf 10404224882845128286226)) (node (lf 1126003273486450842) (lf 1026927929907249210) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1117015867253227672) (lf 9298185926231953539112) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9224480056518695862450) (lf 13960249412) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8265006124671624773784) (lf 878304192119652376) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114341567) (lf 1035945575126450262) (lf 17114341567) (lf 17114341567)) (node (lf 123710025212113) (lf 8412670162993851039802) (lf 123710025212113) (lf 123710025212113)) (node (lf 70926889361469) (lf 990888684977618964) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10994736874783114616866) (lf 878307491057238046) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 127008023044231) (lf 9150341751067296202780) (lf 127008023044231) (lf 127008023044231)) (node (lf 108203214755541699262988326) (lf 135800424661012) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 17249067201) (lf 122056528871466) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 14161240211) (lf 3473723) (lf 1044943972181000234) (lf 14161240211)) (node (lf 1515699) (lf 954858787842981934) (lf 1515699) (lf 1515699)) (node (lf 14832804051) (lf 9297933719155262193694) (lf 14832804051) (lf 14832804051)) (node (lf 17114718383) (lf 13288865862) (lf 17114718383) (lf 17114718383))) (node (node (lf 51131384569883) (lf 3260781) (lf 8781695136252470034526) (lf 51131384569883)) (node (lf 35738221912093) (lf 1008911876090257472) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846119067) (lf 9371810775139363586092) (lf 16846119067) (lf 16846119067)) (node (lf 16980549861) (lf 15839395948) (lf 16980549861) (lf 16980549861))) (node (node (lf 10773348927599370633253) (lf 1116999920173121560) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 141300197744829) (lf 1144037459983581280) (lf 141300197744829) (lf 141300197744829)) (node (lf 17248821409) (lf 9371900862525073948744) (lf 17248821409) (lf 17248821409)) (node (lf 141304224653533) (lf 8191345242015231868948) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 130304812884133) (lf 1144001176099864606) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399365) (lf 7379481341585722294300) (lf 14027399365) (lf 14027399365)) (node (lf 66527500754985) (lf 12013797418) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326211) (lf 999902482107449404) (lf 3326211) (lf 3326211)))) (node (node (node (lf 6641530511650192507012) (lf 3342661) (lf 1153029268558577732) (lf 6641530511650192507012)) (node (lf 4362543157) (lf 837768496066019380) (lf 4362543157) (lf 4362543157)) (node (lf 52232641470535) (lf 7379472340983537303592) (lf 52232641470535) (lf 52232641470535)) (node (lf 15906513073) (lf 129753378816036) (lf 15906513073) (lf 15906513073))) (node (node (lf 846764701413228692) (lf 3506553) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 139100906021037) (lf 1008916277022687304) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103322218653) (lf 8265105209906579554348) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926621024313) (lf 140753327095916) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1368103) (lf 878304192388087836) (lf 1368103) (lf 1368103)) (node (lf 9445602264933327044768) (lf 1144040762276560998) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 55531981545509) (lf 9298167936022699835476) (lf 55531981545509) (lf 55531981545509)) (node (lf 115457138711704186634747998) (lf 1062937483325308954) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 130853696299174) (lf 963862688562855976) (lf 130853696299174) (lf 130853696299174)) (node (lf 1679499) (lf 8486340029205837201436) (lf 1679499) (lf 1679499)) (node (lf 15638241481) (lf 13960110256) (lf 15638241481) (lf 15638241481)) (node (lf 3277077) (lf 1071977668331552860) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204363) (lf 3375401) (lf 7305793448880598712356) (lf 1204363)) (node (lf 1466515) (lf 864785695783780396) (lf 1466515) (lf 1466515)) (node (lf 14832738501) (lf 8265105201110486532124) (lf 14832738501) (lf 14832738501)) (node (lf 68726792478765) (lf 10738630676) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 88520954929301) (lf 3424599) (lf 9445615774628938547260) (lf 88520954929301)) (node (lf 1531963) (lf 1144013270727770164) (lf 1531963) (lf 1531963)) (node (lf 15101239497) (lf 8412616109902717845544) (lf 15101239497) (lf 15101239497)) (node (lf 2056437) (lf 15839133804) (lf 2056437) (lf 2056437))) (node (node (lf 88521357631641) (lf 878287699444989976) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592303) (lf 1035944475614822484) (lf 4362592303) (lf 4362592303)) (node (lf 8265145767599913156766) (lf 9150485876150976970798) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16980599003) (lf 1062937482922655764) (lf 16980599003) (lf 16980599003))) (node (node (lf 128104984289447) (lf 1144021518205829148) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412634141899923931268) (lf 8412426952121298173980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705543946405) (lf 13154803780) (lf 134705543946405) (lf 134705543946405)) (node (lf 70927023611969) (lf 96768030408740) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 598041) (lf 3473717) (lf 129754184122410) (lf 598041)) (node (lf 9002857885867424759972) (lf 1135001673426501676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432137) (lf 9298275991627431346204) (lf 14027432137) (lf 14027432137)) (node (lf 9298226494919463764140) (lf 107762474844186) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 102815008792731) (lf 3391845) (lf 9445732872617296904260) (lf 102815008792731)) (node (lf 35738222026797) (lf 1116999922454822970) (lf 35738222026797) (lf 35738222026797)) (node (lf 1794139) (lf 9371981909726180720680) (lf 1794139) (lf 1794139)) (node (lf 8121131093) (lf 129755526299716) (lf 8121131093) (lf 8121131093))) (node (node (lf 1335331) (lf 900827138058944536) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 1135024766928781398) (lf 12819226783) (lf 12819226783)) (node (lf 17248821471) (lf 9371900854828492554298) (lf 17248821471) (lf 17248821471)) (node (lf 114852675792889672658419772) (lf 8117414150532183326740) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3020251173) (lf 954870333990141982) (lf 3020251173) (lf 3020251173)) (node (lf 8486466154191170060422) (lf 6641602571436743295004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143526599) (lf 135801498402836) (lf 131407143526599) (lf 131407143526599)) (node (lf 17249050849) (lf 140748226822186) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 46731190542357) (lf 3350935) (lf 1062971565098647594) (lf 46731190542357)) (node (lf 2023609) (lf 1008901983371526190) (lf 2023609) (lf 2023609)) (node (lf 121510330785941) (lf 9297996769550045495326) (lf 121510330785941) (lf 121510330785941)) (node (lf 16040960209) (lf 15570567272) (lf 16040960209) (lf 16040960209))) (node (node (lf 6241624093) (lf 3285391) (lf 9445795942803289505896) (lf 6241624093)) (node (lf 68723570810925) (lf 1035933476740448320) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555816989) (lf 8412616112101741101100) (lf 53332555816989) (lf 53332555816989)) (node (lf 16443547829) (lf 127558113624156) (lf 16443547829) (lf 16443547829))) (node (node (lf 125905692598437) (lf 1144021517937393688) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557171361) (lf 1035953271707844708) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181475939) (lf 9150593976835685220424) (lf 7181475939) (lf 7181475939)) (node (lf 139104664527037) (lf 9445732846229017837588) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 129754989961380) (lf 783718703467708456) (lf 129754989961380) (lf 129754989961380)) (node (lf 1044949476249747652) (lf 8412499009715336232988) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 57731139051561) (lf 135804451291228) (lf 57731139051561) (lf 57731139051561)) (node (lf 3514795) (lf 1153024869438324796) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7822230220957683957892) (lf 3293511) (lf 129756332163180) (lf 7822230220957683957892)) (node (lf 4362543145) (lf 900818890849321012) (lf 4362543145) (lf 4362543145)) (node (lf 12618104422856248573974) (lf 8412490009113151242280) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17248690353) (lf 12616957994) (lf 17248690353) (lf 17248690353))) (node (node (lf 990895282853224596) (lf 3375485) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 139101174472885) (lf 1035937874786959432) (lf 139101174472885) (lf 139101174472885)) (node (lf 9298167940976811344028) (lf 8412724198492798189612) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 13872496543863466164280) (lf 792718206744870932) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11342766243) (lf 900827138327379996) (lf 11342766243) (lf 11342766243)) (node (lf 581699) (lf 1144050657881211000) (lf 581699) (lf 581699)) (node (lf 59930162274341) (lf 9298167937122211463254) (lf 59930162274341) (lf 59930162274341)) (node (lf 115457101795695841518534718) (lf 846761396367867930) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 106114751783085) (lf 1026913083346157608) (lf 106114751783085) (lf 106114751783085)) (node (lf 1695883) (lf 7822284264148849655836) (lf 1695883) (lf 1695883)) (node (lf 16712016041) (lf 135805659381870) (lf 16712016041) (lf 16712016041)) (node (lf 3490073) (lf 96768029442084) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 548899) (lf 3293467) (lf 1062939679261016100) (lf 548899)) (node (lf 106114751766697) (lf 1116999921246863400) (lf 106114751766697) (lf 106114751766697)) (node (lf 1925259) (lf 8412616103305648078876) (lf 1925259) (lf 1925259)) (node (lf 7315742763) (lf 1112497972765573188) (lf 7315742763) (lf 7315742763))) (node (node (lf 5838725143) (lf 3260747) (lf 1153042462698111068) (lf 5838725143)) (node (lf 8120639513) (lf 963877534721294388) (lf 8120639513) (lf 8120639513)) (node (lf 9076798001593970114710) (lf 7379481348182792060968) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153051262549885104) (lf 15570108458) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 1288081174635470870) (lf 3539325) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 139100905971885) (lf 1135017070347386952) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825498701911) (lf 8486529189186280128556) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249018089) (lf 8117261028144852451348) (lf 17249018089) (lf 17249018089))) (node (node (lf 11745419399) (lf 1008892087766876188) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 7084360455804573614104) (lf 1728707) (lf 1728707)) (node (lf 128108474425541) (lf 9298185957018279116896) (lf 128108474425541) (lf 128108474425541)) (node (lf 9445881521099734106334) (lf 8117414153830718210074) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597603) (lf 3162411) (lf 8707745998485074772004) (lf 1597603)) (node (lf 93091568025198314593337380) (lf 954870334929666092) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6375989319) (lf 8486511165991677591580) (lf 6375989319) (lf 6375989319)) (node (lf 13429720636300764741676) (lf 107762072190996) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12416393365) (lf 3277149) (lf 8117459212916736180292) (lf 12416393365)) (node (lf 94905178124558541550665770) (lf 900827140340645946) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711852185) (lf 8265096200508301541416) (lf 16711852185) (lf 16711852185)) (node (lf 2023651) (lf 120958896275516) (lf 2023651) (lf 2023651))) (node (node (lf 123708011454623) (lf 774702708119928856) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341883) (lf 1144030862913814612) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 7822284277342989189172) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 8560027921910960783380) (lf 2072701) (lf 2072701))) (node (node (lf 828759099802173604) (lf 783713205909569566) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 56630687899719) (lf 6420223628153316507676) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074083391570215076) (lf 2023632) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 14167680482238421467232) (lf 1044925284241702948) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 368669) (lf 3424567) (lf 891820483057057834) (lf 368669)) (node (lf 466967) (lf 878300895061114926) (lf 466967) (lf 466967)) (node (lf 1744981) (lf 9297915704756752678942) (lf 1744981) (lf 1744981)) (node (lf 13503584176538449985582) (lf 129752707727386) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 8043618172539877081226) (lf 3408231) (lf 9445777909713082318918) (lf 8043618172539877081226)) (node (lf 68723570860085) (lf 900825487919087680) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853203) (lf 7379535393577343860780) (lf 14832853203) (lf 14832853203)) (node (lf 7852564565) (lf 122059079008326) (lf 7852564565) (lf 7852564565))) (node (node (lf 1351717) (lf 1008889888743620632) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705601592) (lf 1035951068926492768) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 17248821469) (lf 9298185936127558189114) (lf 17248821469) (lf 17248821469)) (node (lf 141304224768189) (lf 8560172037099036901396) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 4094009381) (lf 1026907585788018718) (lf 4094009381) (lf 4094009381)) (node (lf 7047028807) (lf 7895981168451274506268) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266164902) (lf 1062947928283119636) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141303956119745) (lf 120958091526236) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 10182981059645553180693) (lf 3522881) (lf 1062952877964492860) (lf 10182981059645553180693)) (node (lf 1564823) (lf 1035935128356700206) (lf 1564823) (lf 1564823)) (node (lf 16443416773) (lf 9298122870339612098590) (lf 16443416773) (lf 16443416773)) (node (lf 17248936113) (lf 11812503588) (lf 17248936113) (lf 17248936113))) (node (node (lf 103914386186389) (lf 3539315) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557187757) (lf 1135014321366990912) (lf 106115557187757) (lf 106115557187757)) (node (lf 68725718556701) (lf 7896161321232462676012) (lf 68725718556701) (lf 68725718556701)) (node (lf 974951) (lf 129757271130206) (lf 974951) (lf 974951))) (node (node (lf 125906229436549) (lf 774704907143184412) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197695665) (lf 1144039659006836836) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772442787) (lf 9371972920119112007752) (lf 15772442787) (lf 15772442787)) (node (lf 9445872513900345000124) (lf 846764701211131930) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1360121175480811558) (lf 878304193193394216) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 876611) (lf 6862999529118679597084) (lf 876611) (lf 876611)) (node (lf 15638257893) (lf 98417296883748) (lf 15638257893) (lf 15638257893)) (node (lf 3178765) (lf 1062957274937262148) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 1044931881579905060) (lf 1204357)) (node (lf 864788446912544936) (lf 1144021519011135528) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 630853) (lf 9371846795140289593372) (lf 630853) (lf 630853)) (node (lf 16846266603) (lf 1112519962998456388) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546515) (lf 3391829) (lf 1071984266475061352) (lf 10671546515)) (node (lf 16711622837) (lf 1026927929504596020) (lf 16711622837) (lf 16711622837)) (node (lf 14430150809) (lf 7822257249148155150376) (lf 14430150809) (lf 14430150809)) (node (lf 958515) (lf 12617908284) (lf 958515) (lf 958515))) (node (node (lf 122608365609119) (lf 3441023) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401697964) (lf 963886877818667092) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 105785658228184424664186958) (lf 9150620983040286703660) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2056315) (lf 87970862678036) (lf 2056315) (lf 2056315))) (node (node (lf 1384489) (lf 1035913685531148316) (lf 1384489) (lf 1384489)) (node (lf 11953868503918762827842) (lf 6346391615862070296604) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 130307766132933) (lf 9371981942711529554020) (lf 130307766132933) (lf 130307766132933)) (node (lf 9408965512754617893054) (lf 8191237158922709663770) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 8560280132286187012132) (lf 13221798021)) (node (lf 103916265447573) (lf 1008913530458210348) (lf 103916265447573) (lf 103916265447573)) (node (lf 14966989007) (lf 8486529180390187106332) (lf 14966989007) (lf 14966989007)) (node (lf 15906726117) (lf 122055723565076) (lf 15906726117) (lf 15906726117))) (node (node (lf 32437673631771) (lf 3211615) (lf 1044949475913433156) (lf 32437673631771)) (node (lf 855787295844221082) (lf 1008908580441292858) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711753881) (lf 9298167911833444024360) (lf 16711753881) (lf 16711753881)) (node (lf 2056371) (lf 130854501072956) (lf 2056371) (lf 2056371))) (node (node (lf 123708011454617) (lf 810731505138958360) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575611) (lf 1026938372113596502) (lf 12953575611) (lf 12953575611)) (node (lf 193522637217886) (lf 9298059835337991585850) (lf 193522637217886) (lf 193522637217886)) (node (lf 70926889558125) (lf 990873288056324116) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1044936280432255142) (lf 837756401438113822) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 127008023060679) (lf 8264898035527627112476) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273482279) (lf 15839158380) (lf 57731273482279) (lf 57731273482279)) (node (lf 141304359002305) (lf 108862389141546) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 10403094675) (lf 3359035) (lf 1062957271447273514) (lf 10403094675)) (node (lf 319511) (lf 878307492130979886) (lf 319511) (lf 319511)) (node (lf 12544308438262509879316) (lf 8264916051025648255006) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16040911055) (lf 1441952) (lf 16040911055) (lf 16040911055))) (node (node (lf 51129237069845) (lf 3309929) (lf 1153051260938616940) (lf 51129237069845)) (node (lf 35738221977645) (lf 963875882702389312) (lf 35738221977645) (lf 35738221977645)) (node (lf 16846151899) (lf 9150422824656682041388) (lf 16846151899) (lf 16846151899)) (node (lf 16712114405) (lf 14765654108) (lf 16712114405) (lf 16712114405))) (node (node (lf 55528894308389) (lf 1035911486507892760) (lf 55528894308389) (lf 55528894308389)) (node (lf 1441222253865304120) (lf 1135030260728823904) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 141302345474209) (lf 9371846814931498893376) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224719085) (lf 8560181044298291658772) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103915728511141) (lf 1116999920575774750) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595147973) (lf 9150359765465805717532) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731273498697) (lf 882803943590625306) (lf 57731273498697) (lf 57731273498697)) (node (lf 3227907) (lf 882808891795603516) (lf 3227907) (lf 3227907)))) (node (node (node (lf 99516071190661) (lf 3227973) (lf 1044942877501489220) (lf 99516071190661)) (node (lf 2023575) (lf 1135014320159031342) (lf 2023575) (lf 2023575)) (node (lf 121510330671253) (lf 9298275992726942973982) (lf 121510330671253) (lf 121510330671253)) (node (lf 15906709681) (lf 120957285662756) (lf 15906709681) (lf 15906709681))) (node (node (lf 121506840682645) (lf 3424633) (lf 121506840682645) (lf 121506840682645)) (node (lf 103916399665309) (lf 954873085252239432) (lf 103916399665309) (lf 103916399665309)) (node (lf 105181121517887267174711324) (lf 9150539918246993887276) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2023655) (lf 130857453863016) (lf 2023655) (lf 2023655))) (node (node (lf 8412526037914533249156) (lf 810733704162213916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9445602264933595545776) (lf 1135033559263707238) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731139264549) (lf 9372062992111659581512) (lf 57731139264549) (lf 57731139264549)) (node (lf 2089087) (lf 990879889287249946) (lf 2089087) (lf 2089087))) (node (node (lf 131403519221927) (lf 900827139132686376) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679555) (lf 7822257242551085383708) (lf 1679555) (lf 1679555)) (node (lf 15638257865) (lf 103366105989162) (lf 15638257865) (lf 15638257865)) (node (lf 3293453) (lf 1153030366996463686) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 8191201135623248773156) (lf 1204359)) (node (lf 1482931) (lf 878300894926897196) (lf 1482931) (lf 1482931)) (node (lf 14027432133) (lf 9150539909450900865052) (lf 14027432133) (lf 14027432133)) (node (lf 1941613) (lf 1112519964743286878) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 3539285) (lf 8560172059089269456956) (lf 1253401)) (node (lf 12416524441) (lf 1116999922052169780) (lf 12416524441) (lf 12416524441)) (node (lf 16711868617) (lf 9297996775047603634216) (lf 16711868617) (lf 16711868617)) (node (lf 811059) (lf 14765391964) (lf 811059) (lf 811059))) (node (node (lf 999903581619609754) (lf 3309953) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 9298023808193998979228) (lf 1026937272601968724) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202833862815) (lf 9372080991117006307372) (lf 140202833862815) (lf 140202833862815)) (node (lf 8523833403) (lf 114359947919380) (lf 8523833403) (lf 8523833403))) (node (node (lf 10920940896786378440740) (lf 1134992877333479452) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 125908377215173) (lf 7822131141761518780444) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474179749) (lf 1310771) (lf 128108474179749) (lf 128108474179749)) (node (lf 70927023841345) (lf 8560280126788628873242) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13356032135) (lf 3375413) (lf 120958090969130) (lf 13356032135)) (node (lf 134702859460757) (lf 1035935128222482476) (lf 134702859460757) (lf 134702859460757)) (node (lf 16040845519) (lf 9150620974244193681436) (lf 16040845519) (lf 16040845519)) (node (lf 15906676909) (lf 140747421515796) (lf 15906676909) (lf 15906676909))) (node (node (lf 10404368998033204142098) (lf 3440993) (lf 8707854102468317904964) (lf 10404368998033204142098)) (node (lf 1126004372998078618) (lf 1035930178205564986) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117010369560772760) (lf 9371972902526925963304) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2007157) (lf 120959433146436) (lf 2007157) (lf 2007157))) (node (node (lf 1008911880453079196) (lf 864774700667502616) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819325103) (lf 1117010364661170262) (lf 12819325103) (lf 12819325103)) (node (lf 141302345490653) (lf 8486457139288823463994) (lf 141302345490653) (lf 141302345490653)) (node (lf 68727329366109) (lf 1044931880506163220) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10994736881380184383522) (lf 900806796221415454) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8486466157489772093634) (lf 9297915703657241051164) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108203214782563847118569510) (lf 806234503185203220) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 141304358772929) (lf 127554087092266) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 7748434236364146507923) (lf 3506491) (lf 129756331606058) (lf 7748434236364146507923)) (node (lf 1564857) (lf 954870335063883822) (lf 1564857) (lf 1564857)) (node (lf 14295916741) (lf 9371720695450234617886) (lf 14295916741) (lf 14295916741)) (node (lf 9372022478413690945710) (lf 1704096) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 4093878293) (lf 3309933) (lf 9445777922907221852254) (lf 4093878293)) (node (lf 68723839311917) (lf 1008913531800387648) (lf 68723839311917) (lf 68723839311917)) (node (lf 9224371956933029675162) (lf 7822320301741961707564) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549845) (lf 15973613678) (lf 16980549845) (lf 16980549845))) (node (node (lf 99517413499043) (lf 1134990678310223896) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115691323553) (lf 1144037459110920259) (lf 106115691323553) (lf 106115691323553)) (node (lf 9445746397716005126304) (lf 9298122893429356281928) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304224653501) (lf 8560280123490093989908) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103365905588388) (lf 1144021518340046878) (lf 103365905588388) (lf 103365905588388)) (node (lf 128107132035269) (lf 7822203199355556839452) (lf 128107132035269) (lf 128107132035269)) (node (lf 57731273269289) (lf 11812470835) (lf 57731273269289) (lf 57731273269289)) (node (lf 3416479) (lf 1044938478381236284) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7822122132367603810436) (lf 3162439) (lf 990900781484572742) (lf 7822122132367603810436)) (node (lf 3825639465) (lf 878304193998700596) (lf 3825639465) (lf 3825639465)) (node (lf 12618104422856248672326) (lf 7822194198753371848744) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248886993) (lf 130852890460196) (lf 17248886993) (lf 17248886993))) (node (node (lf 990879889489084564) (lf 3539321) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 139100906021021) (lf 1008916280780783688) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053717661) (lf 9150548925446248644652) (lf 139103053717661) (lf 139103053717661)) (node (lf 13872528070710259515496) (lf 140753461313646) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3154452519) (lf 864776899690758172) (lf 3154452519) (lf 3154452519)) (node (lf 9445602263833815416992) (lf 1135043454868357240) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 59930430971973) (lf 9298185950421209350228) (lf 59930430971973) (lf 59930430971973)) (node (lf 115457138711704186634747966) (lf 6936714446720102334490) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 130854635831471) (lf 963877533915988008) (lf 130854635831471) (lf 130854635831471)) (node (lf 1695939) (lf 9150422815860589019164) (lf 1695939) (lf 1695939)) (node (lf 15638241449) (lf 135804451422300) (lf 15638241449) (lf 15638241449)) (node (lf 3375385) (lf 1044957170078908510) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335435) (lf 3408169) (lf 936856485638996004) (lf 1335435)) (node (lf 1482805) (lf 878307491996762156) (lf 1482805) (lf 1482805)) (node (lf 15906480325) (lf 9150548916650155622428) (lf 15906480325) (lf 15906480325)) (node (lf 68726792429645) (lf 90169885884436) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10268893333) (lf 3473751) (lf 8560280145480326545468) (lf 10268893333)) (node (lf 33539064422427) (lf 1144021519816441908) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711950549) (lf 8486403086197690269736) (lf 16711950549) (lf 16711950549)) (node (lf 2007267) (lf 15973351534) (lf 2007267) (lf 2007267))) (node (node (lf 106113677910173) (lf 711652313336627224) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592287) (lf 1117009265149542484) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161194654) (lf 9371846805035894243374) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980598971) (lf 792723704303091732) (lf 16980598971) (lf 16980598971))) (node (node (lf 101716705222821) (lf 756691608145297438) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670170696942895236) (lf 9150296715071022415900) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041039229124) (lf 13289021510) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70926889590881) (lf 846766900637040676) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 598057) (lf 3506485) (lf 130853695766570) (lf 598057)) (node (lf 9002857885867424759956) (lf 1135014320024813612) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206729) (lf 9372062967922403770396) (lf 15101206729) (lf 15101206729)) (node (lf 1957999) (lf 13959905306) (lf 1957999) (lf 1957999))) (node (node (lf 6862900449933387776138) (lf 3424613) (lf 8707908145663846449220) (lf 6862900449933387776138)) (node (lf 35738222026781) (lf 1135009370007896122) (lf 35738222026781) (lf 35738222026781)) (node (lf 6376104027) (lf 9150368781461153497132) (lf 6376104027) (lf 6376104027)) (node (lf 8121131061) (lf 130855037943876) (lf 8121131061) (lf 8121131061))) (node (node (lf 2885984291) (lf 954846693215076376) (lf 2885984291) (lf 2885984291)) (node (lf 17114325167) (lf 1144031962425442390) (lf 17114325167) (lf 17114325167)) (node (lf 15101321377) (lf 9298122885732774887482) (lf 15101321377) (lf 15101321377)) (node (lf 114852675792889672658288700) (lf 8560136008302017871892) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 59926403964965) (lf 963857191004717086) (lf 59926403964965) (lf 59926403964965)) (node (lf 8486466157489704943750) (lf 6862963500321660567580) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 846758101792555028) (lf 131407143297191) (lf 131407143297191)) (node (lf 17249050817) (lf 103365905481788) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 46732801155093) (lf 3375425) (lf 1153043558988234794) (lf 46732801155093)) (node (lf 1564851) (lf 1008913530592428078) (lf 1564851) (lf 1564851)) (node (lf 117112149942421) (lf 9298059819944828796958) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040960177) (lf 15839002732) (lf 16040960177) (lf 16040960177))) (node (node (lf 10478164998020038606868) (lf 3309935) (lf 9445804952201567518828) (lf 10478164998020038606868)) (node (lf 68723570810909) (lf 1035935129564659776) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057749) (lf 8486403088396713525292) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443416757) (lf 129757136912476) (lf 16443416757) (lf 16443416757))) (node (node (lf 99517145063557) (lf 711654512359882780) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115557105825) (lf 1117018061242564708) (lf 106115557105825) (lf 106115557105825)) (node (lf 6778806307) (lf 9298167929425630068808) (lf 6778806307) (lf 6778806307)) (node (lf 139104664395965) (lf 8707908119275567382548) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1062952877965025444) (lf 878297596123529256) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 876621) (lf 8486285986010308657180) (lf 876621) (lf 876621)) (node (lf 66527500509225) (lf 135804585508958) (lf 66527500509225) (lf 66527500509225)) (node (lf 3547567) (lf 891820489096872004) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7822230220957885309060) (lf 3342663) (lf 999920075367235676) (lf 7822230220957885309060)) (node (lf 4362543129) (lf 900827139937992756) (lf 4362543129) (lf 4362543129)) (node (lf 14967038163) (lf 8486276985408123666472) (lf 14967038163) (lf 14967038163)) (node (lf 1153052362330144976) (lf 13153894442) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1302559) (lf 3391869) (lf 1302559) (lf 1302559)) (node (lf 106115557073053) (lf 1035937878545055816) (lf 106115557073053) (lf 106115557073053)) (node (lf 9298167940976811278492) (lf 8486511174787770613804) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 13872528070710259417144) (lf 6936669407425293664276) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 11745435815) (lf 954848892238331932) (lf 11745435815) (lf 11745435815)) (node (lf 680003) (lf 1144052853146370172) (lf 680003) (lf 680003)) (node (lf 107598678076773038304280644) (lf 9298185951520720978006) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304358985951) (lf 846773497304154138) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 11879702701) (lf 1026927928699289640) (lf 11879702701) (lf 11879702701)) (node (lf 1794243) (lf 8412580074508629049372) (lf 1794243) (lf 1794243)) (node (lf 15638012073) (lf 882808885621522483) (lf 15638012073) (lf 15638012073)) (node (lf 3522841) (lf 846766893926006820) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 1161964990027153414) (lf 3326235) (lf 846773497975242788) (lf 1161964990027153414)) (node (lf 11879686313) (lf 1134999474403246120) (lf 11879686313) (lf 11879686313)) (node (lf 8634058124478226382986) (lf 8486403079600620503068) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 7449960491) (lf 114362364092484) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268893331) (lf 3293515) (lf 1062971569662165086) (lf 10268893331)) (node (lf 12953526453) (lf 1008905281906409524) (lf 12953526453) (lf 12953526453)) (node (lf 15101255893) (lf 8412499016312405999656) (lf 15101255893) (lf 15101255893)) (node (lf 1007733) (lf 15838576682) (lf 1007733) (lf 1007733))) (node (node (lf 105014166282395) (lf 3359103) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100905971869) (lf 1144024265844047944) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332690001951) (lf 9150611975841031946284) (lf 53332690001951) (lf 53332690001951)) (node (lf 17249018041) (lf 8559982885914686996500) (lf 17249018041) (lf 17249018041))) (node (node (lf 15503581351) (lf 1008913529384468508) (lf 15503581351) (lf 15503581351)) (node (lf 1859779) (lf 7822284261949826400280) (lf 1859779) (lf 1859779)) (node (lf 128108474425509) (lf 9298276029010826690656) (lf 128108474425509) (lf 128108474425509)) (node (lf 9445881521099734106302) (lf 8191201130125690634266) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 936857585150640164) (lf 7158066364012550996100)) (node (lf 93091568025198314593337364) (lf 963864887586111532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449731143) (lf 9150593952646429409308) (lf 7449731143) (lf 7449731143)) (node (lf 13429788191944845393964) (lf 108861583835156) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 12416458905) (lf 3293533) (lf 8560181070686570725444) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 954865384912748602) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711950537) (lf 9150539916047970631720) (lf 16711950537) (lf 16711950537)) (node (lf 2023603) (lf 122058407919676) (lf 2023603) (lf 2023603))) (node (node (lf 106113677893785) (lf 878296495538143256) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228243487) (lf 1144030866671910996) (lf 4228243487) (lf 4228243487)) (node (lf 70925010329693) (lf 9371846808334429126708) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889607277) (lf 8707601874500905631764) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 8560118009301034123428) (lf 878297595452440606) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 56629748359175) (lf 6862945485923151052828) (lf 56629748359175) (lf 56629748359175)) (node (lf 9003074085041038983332) (lf 16577708126) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304359002361) (lf 1062939682751217700) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 147339658756124) (lf 3473719) (lf 114362363183146) (lf 147339658756124)) (node (lf 417815) (lf 837765197531136046) (lf 417815) (lf 417815)) (node (lf 51132995510293) (lf 7379472335485979164702) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040943847) (lf 140747824168986) (lf 16040943847) (lf 16040943847))) (node (node (lf 1286173) (lf 3424615) (lf 1044956073788506204) (lf 1286173)) (node (lf 33539064438813) (lf 900827140743299136) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846135515) (lf 7822257251347178405932) (lf 16846135515) (lf 16846135515)) (node (lf 7852564533) (lf 127556637229126) (lf 7852564533) (lf 7852564533))) (node (node (lf 55528894275619) (lf 1008913529116033048) (lf 55528894275619) (lf 55528894275619)) (node (lf 11806492703664705601592) (lf 1035951072684589152) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101304993) (lf 9298194943326812946490) (lf 15101304993) (lf 15101304993)) (node (lf 139105067180253) (lf 8707745989688981749780) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7315234853) (lf 1026927928028200990) (lf 7315234853) (lf 7315234853)) (node (lf 7047028805) (lf 8264916049926136627228) (lf 7047028805) (lf 7047028805)) (node (lf 9076870067985174806694) (lf 1112518860265586708) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 17248821441) (lf 127555161292904) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 99516071190675) (lf 3547567) (lf 891820490170613828) (lf 99516071190675)) (node (lf 2023615) (lf 1116988374428614702) (lf 2023615) (lf 2023615)) (node (lf 14295802005) (lf 9298167906335885885470) (lf 14295802005) (lf 14295802005)) (node (lf 16040730801) (lf 107763145932836) (lf 16040730801) (lf 16040730801))) (node (node (lf 121506572230805) (lf 3252619) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557187741) (lf 1144019867797536832) (lf 106115557187741) (lf 106115557187741)) (node (lf 105181121531399715726983244) (lf 8265096202707324796972) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 974935) (lf 130856782774366) (lf 974935) (lf 974935))) (node (node (lf 6641602578041397330052) (lf 878296495806578716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197695649) (lf 1144039662764933220) (lf 141300197695649) (lf 141300197695649)) (node (lf 8634112179769926238370) (lf 9150620998433449492552) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445872513899808129212) (lf 882793498230161434) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11142328850567594852390) (lf 864783496760524840) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 876635) (lf 7084360458003596869660) (lf 876635) (lf 876635)) (node (lf 136904835916005) (lf 882803944261713956) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195149) (lf 1153029267484835908) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 1062946280089419812) (lf 1335429)) (node (lf 1466419) (lf 783720902490964012) (lf 1466419) (lf 1466419)) (node (lf 7315628109) (lf 8265096193911231774748) (lf 7315628109) (lf 7315628109)) (node (lf 16040943843) (lf 1112511167039520838) (lf 16040943843) (lf 16040943843))) (node (node (lf 10671546503) (lf 3424597) (lf 1153049059767877736) (lf 10671546503)) (node (lf 12953526441) (lf 1035926879670681652) (lf 12953526441) (lf 12953526441)) (node (lf 15101255881) (lf 8264979106917989695528) (lf 15101255881) (lf 15101255881)) (node (lf 1007699) (lf 13154779204) (lf 1007699) (lf 1007699))) (node (node (lf 855771900802187414) (lf 3473791) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9298023808194401697948) (lf 963886881576763476) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 105785658228184424664121374) (lf 9298194935630231552044) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8523849851) (lf 96767761874964) (lf 8523849851) (lf 8523849851))) (node (node (lf 57727112241189) (lf 1035935127148740636) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940561512800755778) (lf 6420178592157042720796) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 130307766132901) (lf 9298276031209849946212) (lf 130307766132901) (lf 130307766132901)) (node (lf 2105473) (lf 8560172040397571784730) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1105927) (lf 3408175) (lf 8707854084876131860516) (lf 1105927)) (node (lf 101716973625493) (lf 1026915282369413164) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040730831) (lf 9150611967044938924060) (lf 16040730831) (lf 16040730831)) (node (lf 16980484331) (lf 127553281785876) (lf 16980484331) (lf 16980484331))) (node (node (lf 32437673615379) (lf 3318163) (lf 1062963874422947908) (lf 32437673615379)) (node (lf 1126004373065261234) (lf 1008913531397734458) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1117015867253227720) (lf 8486529186987256873000) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1859795) (lf 140750105870396) (lf 1859795) (lf 1859795))) (node (node (lf 864779649745649816) (lf 878300893584719896) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575599) (lf 1026938375871692886) (lf 12953575599) (lf 12953575599)) (node (lf 193522637217884) (lf 9371846811632964010042) (lf 193522637217884) (lf 193522637217884)) (node (lf 70926889492573) (lf 846773496901500948) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1044936280432255140) (lf 878304192522305566) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 118210990497927) (lf 8412471988117571960860) (lf 118210990497927) (lf 118210990497927)) (node (lf 61029942616135) (lf 16577822828) (lf 61029942616135) (lf 61029942616135)) (node (lf 17249067257) (lf 13959954474) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 14161191059) (lf 3391803) (lf 1071964470836232234) (lf 14161191059)) (node (lf 974871) (lf 900815592314437678) (lf 974871) (lf 974871)) (node (lf 12544308434414017740820) (lf 8412490003615593103390) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16040911023) (lf 12617777212) (lf 16040911023) (lf 16040911023))) (node (node (lf 4093878299) (lf 3178861) (lf 1153052360450244718) (lf 4093878299)) (node (lf 35738221977629) (lf 963877535526600768) (lf 35738221977629) (lf 35738221977629)) (node (lf 14967070875) (lf 9150449846254446313516) (lf 14967070875) (lf 14967070875)) (node (lf 16712114389) (lf 14899871838) (lf 16712114389) (lf 16712114389))) (node (node (lf 55528894341157) (lf 1035935126880305176) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691421873) (lf 1135030259721961539) (lf 106115691421873) (lf 106115691421873)) (node (lf 17248821457) (lf 9150539933640156676168) (lf 17248821457) (lf 17248821457)) (node (lf 141304224719069) (lf 8781541973183208931348) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 130304007577765) (lf 1134993976845107230) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399367) (lf 9297933718055750565916) (lf 14027399367) (lf 14027399367)) (node (lf 57731273498665) (lf 1112496870435356698) (lf 57731273498665) (lf 57731273498665)) (node (lf 3293443) (lf 891816091050360892) (lf 3293443) (lf 3293443)))) (node (node (node (lf 117110136316053) (lf 3260741) (lf 1062957276011003972) (lf 117110136316053)) (node (lf 9076653869361316282518) (lf 1144009972192886830) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9003002017000365523092) (lf 9372080983420424912926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248919761) (lf 122056797306916) (lf 17248919761) (lf 17248919761))) (node (node (lf 121508719763613) (lf 3449251) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021045) (lf 963880280748900424) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103322218709) (lf 9298113870836938735660) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023639) (lf 140753058660456) (lf 2023639) (lf 2023639))) (node (node (lf 8412526040113556504708) (lf 878300893853155356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545760) (lf 1135033563021803622) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 59930162520133) (lf 9372081006510169096264) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023726687) (lf 999887088542007322) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 104465417232550) (lf 954855489308098600) (lf 104465417232550) (lf 104465417232550)) (node (lf 1794253) (lf 8264979100320919928860) (lf 1794253) (lf 1794253)) (node (lf 15638257833) (lf 135804584968234) (lf 15638257833) (lf 15638257833)) (node (lf 3326221) (lf 999920074293493852) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 8560136017098110894116) (lf 1335431)) (node (lf 1532083) (lf 837764098019508268) (lf 1532083) (lf 1532083)) (node (lf 14832771277) (lf 9298113862040845713436) (lf 14832771277) (lf 14832771277)) (node (lf 68726792478821) (lf 1062977067421630568) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1677910037) (lf 3359063) (lf 8707746011679214305340) (lf 1677910037)) (node (lf 16711622825) (lf 1135006071473012788) (lf 16711622825) (lf 16711622825)) (node (lf 14430052505) (lf 7822320299542938452008) (lf 14430052505) (lf 14430052505)) (node (lf 111830139851395718072385586) (lf 14899609694) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 999903581619609750) (lf 94567328669740) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1564735) (lf 1026937276360065108) (lf 1564735) (lf 1564735)) (node (lf 140202699579551) (lf 9150422825756193669166) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114833147) (lf 990879888884596756) (lf 17114833147) (lf 17114833147))) (node (node (lf 97318121824421) (lf 1135014318951071772) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172896167502018) (lf 7895918118056491204636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 134706081079461) (lf 1466544) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023808609) (lf 9445732849527552720922) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 108862792450183) (lf 3391797) (lf 122057602613290) (lf 108862792450183)) (node (lf 134702322458773) (lf 1116987274916986924) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978771065200838) (lf 9298194926834138529820) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 16980484269) (lf 10738679834) (lf 16980484269) (lf 16980484269))) (node (node (lf 10404369013426501156891) (lf 3490145) (lf 8781641078763290329156) (lf 10404369013426501156891)) (node (lf 1548349) (lf 1035935129162006586) (lf 1548349) (lf 1548349)) (node (lf 1117015867253129368) (lf 9150620980841263448104) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389599349) (lf 122058944790596) (lf 8389599349) (lf 8389599349))) (node (node (lf 1008911880453079192) (lf 878307490654584856) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325087) (lf 1117010368419266646) (lf 12819325087) (lf 12819325087)) (node (lf 123710025212065) (lf 9150539925943575281722) (lf 123710025212065) (lf 123710025212065)) (node (lf 68726792364093) (lf 1062946279015677972) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1417261) (lf 900827138461597726) (lf 1417261) (lf 1417261)) (node (lf 7896134315035445444742) (lf 9371702679952213475356) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777123) (lf 1112479277846396948) (lf 131407277777123) (lf 131407277777123)) (node (lf 17249050873) (lf 129753110380586) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1220629) (lf 3522875) (lf 1062970465587003434) (lf 1220629)) (node (lf 1515687) (lf 963865987097739310) (lf 1515687) (lf 1515687)) (node (lf 14295916693) (lf 9297942726354516951070) (lf 14295916693) (lf 14295916693)) (node (lf 16040960233) (lf 14765260892) (lf 16040960233) (lf 16040960233))) (node (node (lf 6241361941) (lf 3342701) (lf 9445795937305731367006) (lf 6241361941)) (node (lf 68723839311901) (lf 1026926277485690944) (lf 68723839311901) (lf 68723839311901)) (node (lf 1810525) (lf 7896107278036934131756) (lf 1810525) (lf 1810525)) (node (lf 16980549813) (lf 17181573248) (lf 16980549813) (lf 16980549813))) (node (node (lf 125906229436579) (lf 1135014318682636312) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197744817) (lf 1144037463741677664) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859683) (lf 9371909869724328706120) (lf 1859683) (lf 1859683)) (node (lf 141304224522429) (lf 8707854076080038838292) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 129754184655012) (lf 774711504212951080) (lf 129754184655012) (lf 129754184655012)) (node (lf 15638012101) (lf 7895990175650529263644) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738633) (lf 16577331360) (lf 66527500738633) (lf 66527500738633)) (node (lf 3449251) (lf 1062952876890751036) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7822230220957885309074) (lf 3211591) (lf 1044943977013116998) (lf 7822230220957885309074)) (node (lf 3825639449) (lf 864790093830291508) (lf 3825639449) (lf 3825639449)) (node (lf 12618104422856248672278) (lf 7895981175048344272936) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248886961) (lf 140748495257636) (lf 17248886961) (lf 17248886961))) (node (node (lf 990895282853224602) (lf 3187075) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 106115557138605) (lf 1026930675532202056) (lf 106115557138605) (lf 106115557138605)) (node (lf 9298167940976811344076) (lf 9298122878036193493036) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 113643749955258445950943288) (lf 720660612706942996) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6912548903) (lf 878307490923020316) (lf 6912548903) (lf 6912548903)) (node (lf 1597507) (lf 1135043458626453624) (lf 1597507) (lf 1597507)) (node (lf 59930430971941) (lf 9298276022413756923988) (lf 59930430971941) (lf 59930430971941)) (node (lf 115457138711704186634616894) (lf 7231862351899992031258) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1071961176731410598) (lf 1008898684836642856) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1794255) (lf 9297996768450533867548) (lf 1794255) (lf 1794255)) (node (lf 136904835899561) (lf 135804585640030) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408153) (lf 1153049058694135912) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597579) (lf 3424553) (lf 8117450188125295378468) (lf 1597579)) (node (lf 33538930286613) (lf 900814492802809900) (lf 33538930286613) (lf 33538930286613)) (node (lf 15906611405) (lf 9298122869240100470812) (lf 15906611405) (lf 15906611405)) (node (lf 68726792429613) (lf 9932455956) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10805780631) (lf 3490135) (lf 9445723861019995635772) (lf 10805780631)) (node (lf 34638576050203) (lf 864793392365174842) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101239449) (lf 9150485872852442087464) (lf 15101239449) (lf 15101239449)) (node (lf 2007251) (lf 17181311104) (lf 2007251) (lf 2007251))) (node (node (lf 123705863954589) (lf 878288798956634136) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523358271) (lf 1117009268907638868) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161129118) (lf 9298122879135705120814) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17114816747) (lf 6936714443421567451156) (lf 17114816747) (lf 17114816747))) (node (node (lf 128104984289445) (lf 878294296917508126) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412670172895966150788) (lf 9297870667660967264284) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041039229092) (lf 1703987) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926889590849) (lf 882795697656070180) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4899282969) (lf 3522869) (lf 882808885621522474) (lf 4899282969)) (node (lf 9002839869819446395028) (lf 1144008872681259052) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008921229322191048) (lf 9372080982320913285148) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 69826438291503) (lf 120956614574106) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8043492070650799079562) (lf 3457381) (lf 1044949476047650886) (lf 8043492070650799079562)) (node (lf 68723839311931) (lf 1135014320964337722) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241869851) (lf 6862999537914772619308) (lf 6241869851) (lf 6241869851)) (node (lf 8389566565) (lf 140750642741316) (lf 8389566565) (lf 8389566565))) (node (node (lf 11208532131) (lf 954870333587488792) (lf 11208532131) (lf 11208532131)) (node (lf 17114325151) (lf 1144031966183538774) (lf 17114325151) (lf 17114325151)) (node (lf 123710025113761) (lf 9298167921729048674362) (lf 123710025113761) (lf 123710025113761)) (node (lf 114852565098911132447113276) (lf 9445579723841686962196) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4094009387) (lf 963877533244899358) (lf 4094009387) (lf 4094009387)) (node (lf 1646665) (lf 7084324429206577840156) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 882803943187972116) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224555201) (lf 107763951992900) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 46732801187861) (lf 3408193) (lf 1062977062656868394) (lf 46732801187861)) (node (lf 1466535) (lf 1026916381881040942) (lf 1466535) (lf 1466535)) (node (lf 14832804037) (lf 9371846796239801221150) (lf 14832804037) (lf 14832804037)) (node (lf 16040927441) (lf 15973220462) (lf 16040927441) (lf 16040927441))) (node (node (lf 88521223397525) (lf 3482023) (lf 88521223397525) (lf 88521223397525)) (node (lf 68723570745373) (lf 1116998270033264704) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555767837) (lf 9150485875051465343020) (lf 53332555767837) (lf 53332555767837)) (node (lf 9298276040562678857908) (lf 130856648556636) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 125906229469349) (lf 878288799225069596) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197728433) (lf 1117018065000661092) (lf 141300197728433) (lf 141300197728433)) (node (lf 15504023779) (lf 9371954905720602493000) (lf 15504023779) (lf 15504023779)) (node (lf 139104127525053) (lf 8781695095570539806740) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1433647) (lf 810740301231980584) (lf 1433647) (lf 1433647)) (node (lf 745551) (lf 9150368772665060474908) (lf 745551) (lf 745551)) (node (lf 13282196222757368004680) (lf 135805256597608) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3383707) (lf 990899680899203140) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237015) (lf 3162443) (lf 1044956071641022556) (lf 1237015)) (node (lf 8120705081) (lf 954862086377865268) (lf 8120705081) (lf 8120705081)) (node (lf 14967038151) (lf 9150359772062875484200) (lf 14967038151) (lf 14967038151)) (node (lf 1153052362330144944) (lf 1703978) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 52228882915351) (lf 3416479) (lf 52228882915351) (lf 52228882915351)) (node (lf 139101174472877) (lf 1117002668079775816) (lf 139101174472877) (lf 139101174472877)) (node (lf 9298154428528259072156) (lf 9150593961442522431532) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17249018101) (lf 7231817312605183361044) (lf 17249018101) (lf 17249018101))) (node (node (lf 11342766215) (lf 954870333855924252) (lf 11342766215) (lf 11342766215)) (node (lf 811075) (lf 1144052856904466556) (lf 811075) (lf 811075)) (node (lf 107598678076773038304280612) (lf 9150621006130030886998) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358887647) (lf 990888685380272154) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 106114751783081) (lf 1035920282600914984) (lf 106114751783081) (lf 106114751783081)) (node (lf 1925315) (lf 7822320292945868685340) (lf 1925315) (lf 1925315)) (node (lf 9150634525732254580904) (lf 882808889044140092) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162395) (lf 882795691481841700) (lf 3162395) (lf 3162395)))))))
set_option maxRecDepth 524288 in
private def p42232 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x168c2ce863502cd440624a849122a611ec8b78aa323ba0174364827104ae1ba488086a90b82469432587a10f36477c38e8b7ca2df2a8c14c916ea20309541298043056a12448a9847b1546477402e86c904e2095c88091df155a169c0ba8a5b23c3193c0fc51df84221e6c560809905721fec11387db1079440612a86e92201477614c829304aa1ba449a894d128212448edc94522f21e6c4ac87172203192c3c34aa385320a4c12a8253008605dc88085a7154645ee12a825300862aac15a87210e3a2cf43ca8b38a2df25345988495007e2bea551c491154624c48bc871d05692a8e12a825300861254248803f15e62a8c3cd82b50e422c1a880c29905262b3449a8495140700fc56245a78d92084414c8703052609c41f9801f00160c6415c825110821f7c41a8227044a01740a28149029a25044928949092a12441cc91790c72169a23dd1530086280c374916f13ee44044f3917b0f361b2c505870b0e2e094c12a827105320a343c48787056a24844ef85030ca6192c4f1821113b627fc18c86e502f211ec4f9848b0a2e27bc4ce805d0102476604c91d784a243ec3fa447b8dca020c12888490fb6227c878847b13de0e9425089eaa20345bc4fb86e90086007400982930e161a6c35086b50d9a1b2c36786d113f6281c4f789df0f26084450583330f121e1c15a85030ca6192c4f189ff03161c4c372855904de01fc24089f30882440487851d5830e193c2e251d381320d0c8e8c7f911de21828e7c6cb0e15473619987172397021c3c4516f8956129c8b751c9807627aa8e3c4a922b5471601c8958a38700f458351c1808626644e98a6f147e46f456051bf860203da8dec0ad058e3dee0d88f7aa3771ab413751b9a1be1f7446551b78036004c240810b012546d601f8b02a36700f458151b196522d141d28af2810f100c1fd8043003e0074009800b0a36021c090810ea35f1b6c8bb51ad807246028d5c0430036002c17c807901e907b6375833d0f121e2c35681ed04dd46a64a8803f15fd469e4a291a5807e2bca8d1c0591e3d4686087851aa33f00e44aa519d807224d28cdc7170ec207443b25199812609ba8cbc18b04dd46560688f169e9f0e947a75171874a16d28a9d1710cf245c43309152a2ab1f6c3fd5153a2e245548a68aff0be6454a8c9cb7522822ae28a9ca0322a608248c69191807225428c7c5170231463624b84a92315454e5ae8a03003a002c0b59153146d462e5a4840307f62b7c48787a10dd62dd438b87850f0e0cfc28d5187842e1bac39086b2a2ab0fec1f9801f0026002c2f885eb0bf20e6c1dc915513fe27ec4f5916f093212944f9918713dd45be8b789eaa15f42bc0e19046a2ab45c42fc85eb003e101400e85f10ace1c043748403003600e48c08499094a12ac221803d15e6462c562820922a9462e3d0879b16062c1c38b8787231309743595187874a0e2c7585185a30a052c0a48a8aa30b28bc0a68a12a3072b5c0a58a1a83eb1b942ac81f4a30300f449c517f842a08ea8bbc215047d45c674983d922b60f641fd83f3087e12ac8b8917713d545c601e9170a2fb0074005830505f605ac8b18a1aa2f7281c4f387a113ed45e64a289550f4224d28bbc039127145d683791738e5e41aa8b8c4ab22df00ec4905163a2c640ee0dd81c7207545b681d916b839240c28b4c32122cf06c438982a584260a928b2cb5d14060074005816b146e052c8b1d00f03863fea8b0c01d001607640eb816d05ee0c1456f915f8f422dd28aec1d705ee05b28adca03007a2bfa8acc8c312121fd28abc413038618143135155803a002c2f885f915ee05ac4f58a1f22a7052c73551519212225a8a7c7170f0d453601e8a0283eb0e942d941f383e6098c0fa514b8a8e028c0768138a28b4514030514980ce01bc01383f3073d451e09f818aa28b21bc3f9c8db0fe5450e26480be8473085411c476b8ed61a6c3b35141842e1c741594c8b84fe09e4645513f8d52167a89ec217055944ee18d834b04a244e687d885c8b431bb40c185630b810dd62d0869d0b4d0dc61ba825506e144de12a8263035544d6076846d09f144ce36c859c8f6b1ed41998788a2630a540d6436586ca0d5c137512f884610a47608ecf070644b623f83b6919b21c42f087d18fa22332895d111222644a6468886d91ce21b2893c28f035a4496131836ca2471b9c23d512183d2447e1288831223b23bc42243b987060ee2487cb7916921e6c56f47798dc60ca43bc81e9121e20ce46f8832a23706042e241a98352095c0d740878112021c28d8403004d44662e885dd13fd445e4f585d315f5445651985d313ad209647b8824a2270de42058575071d444620585750c49443e143836ea21b13ac885c7eb2213236c452510786f2102c2bd838e90531f44414510590e2205e4578816a2070a441b951018d2e226487fc8ff11c521d647b8874a1fb094441a90fb92122102876c33f0e2e43b287cc8f70ffd43de46a88af0fd920564738814a1eb1374360873c916f22e445b50f38632084c0d882bb054943c62208476a1df137c29550ed8dd614543d58788a1d71bb40c0826ea1d30ce439082b0a1cf0c741a550e5830e171a871c1810b814386242808b0971068e1398211029e0b34112419b8346066c1374d7f8dca1b9c6bf4d1786320c6c68b50df8ab216c237ac6e10de9) (ReplayFast.packedGroup 6 0x5d419082511082210c3ef87d50fea213c796823d00ae0262816c4b706662d2420183fb07e6007c009864b0ca60ef4533902d05f60bdc17c82e316ea28dc4c884fd157206c4270903506ba3ec2816c2870dba08541b6823d0cce119c1ed4f2d86420adc17d82f716ea459c51b489d86660a1c23886dd042a0fec00f801300de128c043823d15fe0edc3c582f705c6192c3298a3715722da453381b1074a1754829472988e22d2436e821507f6007c0098adf121e462c3d0864b0ca62dd45b483bd14ce1ca401c895100de128c11e8aff060a0bbc1d285d5146e2ae40d890528e530a2c8c8424788f6454c3948afb048e128425291de848f454c57d8729048e11c4374847b08060fec0218f2d150e2274366870b04aa09641498a7723d21e6c54d86310e2e1d843b1878923da468244ecafb150e29fc238801f0036100c22186e9080a0074545902d095a24b4041889d0e16094c12a829314ee47a43cd8a9b0e2e1acc3c3864b0acd227637386e90d361b2c8f48a970f262a6c19987870f1218f43258503151e43c40bb85cf21be2274880c8df119140b657d8a8b003e0fcc005839f150e29fc3748403096229ec14c85db07161c2c3658a9709ee13748594f2d95f612ac25391de9e4f1ba436691ad04ae1c2a57dc6e90da20a343854729848e11c4374847b22a60fec1f9801f003a006c009800b043a3cb4385869d0d9a1b3c1cf816d0e5212ac2538079076e44048f3814d204624e402e8f251e42173c2ba8afb1e4e3c7432e85be8e53007410e800b22a61ba4796870b0d9a05b436786cb0d6a1a8434d847b04ea084412386e7008645e4394902d16422c543c9814d164a0ccc15a8787154e18f432582c5163208940bb85cf237220fa816d15308f6091c3748f2d0e161ad436686cb0d9e007410e800b02da1ca48bc83f3080613dc00f839f0d421a6c13a84710036004c8168b610f262d9419987870f12192c3298087031601e44a4826f234e46dc8c2820906e540b61f9840309ee11c4374814d204640b42568b030f262c1c19991caa05b053413a821d0036002c03c91a712aa478c26e83330f0e40b42e791eb8c9625328d3c2110dce020c02e82291e4620d429387df23dd1ca61f9840309ee007c005839f04ea087410886e700362c445a08b4d088205348118af3095a01e44a2805d04523c8c7928f21106a1ca42b588e0a2f3007c1f9800b073e09d410891a723d62c445a08b4d029a0b4411288370faa1fdc8118af3095a45e404191f580ba02628f5d1a7003e0fcc005839f04ea1e848f58b61029a47d48bc84ad1606408e2ed838b204547d6108808300ba08a48edd1dd0131469e1f9840309ee007c005839f043a006c5648ad115ae2b8c0a684dd203e0e2c56284ad00f245e402e8f229e5b11ec13a821d048e1b9c37491530036002c129825505261c0c14c91a7094e128403c91db15922b4449a86c900ba020c8fa8a9f23ee2b9c79687170f12140c87891f9912e1f7c3fa80989e5b2b243648ad108060fcc02184f715c613747aa8f051e5a0a7c12651f78dce11c420183fb0eda14141928519049a3d628fac043056a1c743908ae30f262b9a8edc47104b20954129803923b523863ef88e10d2d47be44b90f0a3db100c1f991eca3b7007c00d8403088610141fd83f3008600748bc894523b61e6c4ac87170d661e242b3851b0c62043c3b0876323db03bc27c51dd961a1fda8dac25704aa1e1c35485c0a35b157c2e145c58c96171289cc25122720d0a8d3c299235a11ea8bdc85f161b23fc41b4aa384b20954021810f0a7a04622d3c7210f11093613a82110326064487e822884971f7c4208250848f1ba423d9153236a1c2c14c824709222a8a123d1530dd246d438585a70496091c1468299052609c412684a1092a2c345418acd12821b2402e917b0572089c8b7c8370faa217c1a1424da2a61ba48da870b0b4e0a6423d916f0499280e430824f91de207a126c6e90e160a648d386e90e160a64258828d0526096412a804323da093453b892d0f36020454d918f13510936374870b05320a4c1268a0312690936374870b049e093412582550f3647bc3cd829904e2095412986e90086477449c89590baa1c5c15a87870f1224c431e847d0d660ae42ab83430b6221748f9c909118547be04091ef23e300fc58351ef8e2e1e2428b803f136947b60219179010247b457189cf0f36046428b8b7ca3db1e8450151eb96421e8456451e9952e1e8453b51b588f61b448da8a83092a12648efca7b007e24b28dac01d0da2002c366816d0d9e1b2c23d915308060fcc00d91df092a124424c84f700f2469c8da9101a20224f28dad1b5029a479e4a491e5807e2bda8dad1b51292255449c84dd0bb640b28dac05d1e4613748da51e392b21e4c4aa51e1803a004c3c387890ca6192c2409196a3bf0074368800b0d9a05b436786cb0d361ba423d915308060fcc5868b2d167205348ef8b2909ee1e843c984dd159a2cf481683330b9e1e1c3258b30a3bf12ac551c4a71545169e23d82990b4e12848b7c48b15472bbc01f89408b4f11ec55182990b4e24f45868495220300fc5754aa3851a0a644968a83092a00fc53d45a788f6169c372803923b9169e149825704aa11ec8a9916f15462b348bd85a702ea478452b4aa3a2a611ec55191dd052612548808a02a34b)) (q (ReplayFast.packedGroup 6 0x10c2a18531093e12a42498111163a2bfc59a89cb0dce1104042847908920f048144efd831e0bc417e8efc9ea7100c1f9801f0016117c27b84a907313bf6123829f16ea0bb4140847b22a60fcc00f800b15be0c343d08b490a86127c2548b1d15fe0e647a9863506ea0734342429f88f6091c1408a9305da063c13a821109ea2c74364829f056e0c0417a830915be2ae451b8319029237be8b78224853f091c176818f08f60a0454982230086450455c829f05720b0456f8a371b7b08241b8429f848e010c0c7847b05022a4c176822301e6015c27a8b1d0d92135c13a8211044e20f43ed8893089a11048b28b34844709d410880430a8e03bc5a491910236049c4e58adf0f420c745ba84f522822c7455c86c905720d0c42f87d5106e08940a28149029a28dc5ae863903b5063e176847b048e0a04549827522a6100c1f98991231e37bc2a384f909fa117c230919312a201640c7914d106e1f543fb8099010600fc8c68b34831f2a4c02c82750422010c8a08ab905863cf46de8f291dfa45e414f8aff09122cd404180990fea1fdc3ef87d5108220dc128818f0445464e17683f308060a048c78def0a8e13e412391a8a31f006c005846300f50456198810e8223044413281149bdf091c4c882ed05022a4c8a98def1c3545e62ea85db16d22d747b4c55f232537be1fd8043003e004c02f8059163a254422f848d09460edc57f80c91ee23d9c1e08f6885db091c02182ed1bde03d44c8915b9f463f4e06b91789f47010c8d04defa2b6091c23d918f15fe37bc23d824705020bb48ad918f15fe465c549915308060fec021801f0036004c005899100e6127c2468b49166a0edc8e591a51f4614645bc91410a0a2ae41618fd2a397123459a849f2316243c325871723962da27d1cb3516922a4c20183fb003a002c17f8a3702ce05248d2851916f214147d151a58dd647328cbc01b00162dd46f78073093e12340528b490f261e845bc8adf0dd60ccc1b7808706e61e241048721062537be0358deea31f456c23d8247094646428adc2ed08f6091c140915b152609d458e86c9231e015c10880430036002c03d80f7056e089c41a87df105a46945ba830115be0c2451b82f515720c6403c84970952462c31e890f23be2da40bb865314ce06c40f3518f808603d44c8805f232e463a8efc0430036002c03c807b0952125c07b83012316192c48751a595262c7436482110086006c00591a501ea03dc02b8079056e12a424b822716922cd441e84dd08821f6c449844ca2b7091c8ad51a5963a2a4c00d800b132201ec02f84e5231d464e00e800b23490bb6123919305da459624b915aa2c31b4c318859d20471aa43b04f53952600740058b5d02da053481142eda326091c8a9847b05020bb45a483fb07e6007c009800b166a3d4c56f890f23161e845ba864b0e2e2da41de91cb095e477c3b086d322c20e7c33383daa2c345848b251df87e6007c00586310cb60e7c1ed51cb89461b5457f8761074a175432e90769ea7028c5a48127024226447a984df163a46a6251915aa327091c8c8847aa31b122457f4dd1867e37428a6c2b704ea0844111822702921b0c51b8b7505fe04e2176ca9304ea08441768991238e254402c914d056e46343fb87d5106e088c11381450292053435a86c3146e2d745ba8639227e1d828c6c099007e020c57f848f166945364c88a930086453416e82c3232545364c88a930086006c005895100e6016444ecefd01a23cea140c24708f6010c8c6899123520a0407a80f9060e0be45ba8adf0f422d24176c12923210a068d48247231a26448a68aff0502085423d915308060fcc00e800b05da151c07784f70dae08f41208287121e1c5c44e876285db010c0799167056e0bb417c84a9091e2ae456f8951166a084c13d83190dce020c1a1885d0fbe210412881911cb53dbe7b7829d1f6546a623d8247231a46a44c851b98dae1d928d4c0692321469e3ee8864a31b091c8a68aff05022c7423d915308060fcc021801b0016031c8c68075014612a45a484f909be3db40678ff11fa2064c1188fa0a31b031c123914d15fe0a0458e840307e6463427c84ff0a8e12a44a8805b234e033c7868f11060a1d7c51b81c31e35469e0218ef6a31b091c8a68aff05022c74021918d2351463e021918ea32f010c8d3518d848e453457f8281163a11ec8c684df169212a48c8518d848e453457f821508f60074009803912a212a41458497013e3d4c090918d121e1bac19f864b0ca6465a7a9cb351692100c1fd80431396146c2838f5301923e4a8d4d179234f137c5a484a912a2016c8d0d1951ded463e8ca8f04a2f3010c78b80c91ed9459e20183f3008603d4079830709ed4536123914c9f2b010c7aa80c91f29414e2a184f6a05b157c2ce4f2d91de1fe2140c24708f60a0424f849b2351380e19682ac8503091c23d8281166a122424691a89bdf00fc4a84dd1808602448c74729850e1b7410a801d00163cb2140c2471692085420183fb008611c414082670d461bac15a851916f2243c55c87930a0a2dd46f78dd105f60a747014281848e2d2436e821508f6454c00e800b0e520a1c1408b790f262dd4796c2fb047608f4231876b113b18c431b816a85031b9c23886dd066622744a88083205a1e1c3908ab90502299c10181f28503084c1408287042a) (q (ReplayFast.packedGroup 6 0x245c120c2150481472e0219141036e007400591cd02ce480401c89e313be27bc160863100ba472c4fd5201924224b449882c11dfa18c42ec8948a36f010c8a087630dae1b4c8ff8921125a24c48db8948a3ff06dc00e800b02ce00e44f189df13de27ec160805d2397053c78f51b78bb23cbe1608efc922f06dc00e800b02ce2b244f38935153e29dc8c1805d05823c7a40fc18f08a6118c22f8461103e245c07790290e961d7c79781389efb1e5c3cc8ad09e5f0adc0c786e1003a002c17d82ff06ba0d440b3916312ca284c4928a2b00b2084413c86bd0f2e089c51f88370dd61f543c388eb0c96445437d4f298ca607ca6dcc01d002624844f189df14162584375878900b21e1c8db864b0ca6062c4ed826f036236e248bc01d0016245c0db8f2f239a059c7948e031efa1e743cb91cb140e277c50584f523fe1c5c4b0876323f618c40a789faa39706dc00e800b02ce48048e591ff200d48068fb8f689c07010c10b8e02a3ff010c27a9141238e47fc4b651f780862a5c5be82c1066644f455e4f29922e3cbc8e6804306aa44f47be879d0f2e3ca47d28a971ed20b0455e4f29836e007400591cd02ce13d48fb892112c2278c4ef82c700b247ec0dd8f28a3ef06dc00e800b239a059c8fb91cb23f60b648ffc2c714e5472e0db8149230a472c54d51fd8e2e1d8a8fdc0431e3e03247ba51f7807224627bec1b7003a002c0b389f7128a2ab4543814905823c7c7b4805909ea2612797c043053e13d48a081331efa2b44797879916a61bac38b833f0ec619743c34f7d808645040db801d00161e5c3d18ae713ce2a7c4ba86eb0e2e0cfc16387630f0e18c432b816b23062b5c2ec90169e5f010c5688985155a0aec79780c91ef9245e48b91ef928a00e44fb51e39042237c478491788060fcc3ce87970502473448b80c709fa478c10491e723d300e44eb51e38086450400e800b1e1a1c5c3b191df13ae249450b8a1302ce01641618631230a3c7a8efc01d0016075431c816c9e1b453451f4917922e3c328e6c215050e08f2140d1cd05013c3678684f512ca453631b81d89e1b00740058a3b03aa076431a816c922f47a427a82091475207e20183f30086207c07984fd122e45348ef91cd06e2478c8f38f0d23d308244b251e7841224928f1c2091425477e02180f3150e25147868984a29b010c8a080f3042a08f412a8259050e043c8e68985155a2b444e082bd229947363cb87a315ce286c8cbc7170c6e1d8a48bc04307e6100c07984fd2282007400581b7122e0854120823d02d6095412c8287021e465c3cb87a315ce472e38b91a38c621d8a8cbc043130a2ab456889c105a645360568f64922f06dc02183f3080603cc27e9141003a002c0b3891713ee2a1c4a289850292471c8d14917836e007400581670086450407987970f46245c8a6919714ee24d44ba8f0d80b23c328a6c7170e8e2a6c8e3914ca32f0dc43b19197029246a28e3c2d9058225c28d4cf9d037e3e628cbca9b0cba1bac19987869e1b010c77b80cf1e21245e02180f3124225844ef82d900b23c4240fc445003a002c81484f50e961d7c40f892113ee25843d189e705f60bfc4ef89d702ce016478581bb1e19207e15b86e10506207c8c88917150e25144c282110d7a016411388370faa3c347898f1b11d6181437d803f2255245e1418725003a002c3cb87a323260bfc4b28925122e284c0b380591e163c347898f1b029a1034302862722520e428c9c2b7008629dc50d8ae7126a25d410886bd05e6016454f82271dee20dc05687d513621fdc19f810f00fe02628c8c2fb060a454e50d87a31455207e14182b7080a007c00e81b722a6085417d82ef23222ab4568879906322d4c1a186eb10c21acc3eb881f232645dc8b182550f0e192c33083750acd464e141801d001605140b5855f168a174c0bb8194a32308540db8043003a002c3cb87a315ce2a7c4ba86eb0d6646448bb816b0b0e157c56d85d31e3203247b851918dd6010c12a82590f0e043c329918d9362292c8bcc0ad22cb06c47b05153836e0adc00e800b02ce45943d1914d14ee0ba48a95165950e3bf42e485d906ea2d028a9c797229a29cc54d86eb06661e1c3298a4303623e640e38fb6a29b052477e85c90bb20dd44c4894900b23c2a814c2b708060fcc27e829f05fa091c7d282f91ed13e964fb879d140d3da67a982231df93d4e543879d152d3bf614186e104221af40a4847b8df60894176cb0d11d50a7e1408b4d0f3e2b42140c79d0f462b8a123ca2b0f3a28ea111c5c90ba61764111879d16823da45a2422396c23da45b6418f80860074005915308f6091c1408a93042209d417684d7031e088c14f8efd16923d4c23184f508be03cc5ba82b70d861e8456f82fd05ce28dc0b38ab902921c4c11288390fae240439f86150c3e0dd45ae4f5392a22a4c20183f30086007400d800b163a01e427b805d01e60c2451b816702923c2a77ec95115260844021801b001614c427984f102222dd458e807913961b0c02e80f301020adc8ed8226853f11ec123828115260bb40c7822308060fcc021829f1dfa03cc23191c709ed3bf6176829f1ea6091c1408a9316ea1b0c23d818f044609d4108915308060fcc00e800b056e3bf451b81670292089441a883d0fbe1f6c44b8893205213dc23084a315fe45e47d2502989ae) (ReplayFast.packedGroup 6 0x24c2478487073201d42ce91cd23fd3c965518333049a063c4aa89251e4a04ac8c04f25924a3c94496828706de0be48c0c04512313c964908925003a002c10e814905b63bf40b385dd127210f47354aa3849a006c00581b71e4a0bdc17e807315462484496891923ce47147d1805f127a126c8c04aa39e4a09340c7800b00360bdc17e807305ca0adc1999197041247bc8e283731546485490cd15b12d9485614286e104221af490a896912e225740ba83210102094442087df106a23a411386fb00ba17744be849b12f1485602c8fa2a3df002c00d807313be258402c8fa3238b15447494f25866608245a6828706d92d4e041808113792d3610481d9003a002c104863502da0752126c24d23dd231e5a686b7053e1b8415b82f705fa0b947a98985155a084402c832121fa089a1cad1df16a648547be424d872a09340c7879d0f2e231c90b8f25141e471451f82ff1e19485e50389d7242b0bfc906c6370ed53c960c7879d1e4a467a905c21705ca0ab288ac08301022ce46e889ce9e4b231c19986eb0e2e1e1c1ca824d031e1bc400e801b0016192c90584b30daa1ca43b28761122e0bfc318865700e62594492911502ce284c8c280591e49482e46383330dd61c5c3c3864b072a09340c78dd1241a482c36a92138ec2484632e920f8cb63a4a906c3330dd6085414391e0a417010c00e801b001601e4905876b01f218dc31886571446259488a81671426461402f8f24a417010c48b82e905fe288c4b28a171342284c8c9c05f09be02b478248c7831e1e8c3cb8395049a1bc400d800b053e286c4f38ae70c6e0a0c38b87670ec20c248c886d500e612cc8c98dd102650e560c788c71efa0e54901cae70f462d4a1cac18f118e0a7c12686f10e2e36e44fb8ad1241617242ee85d924062bcc5a084b3072a4582905c2830dc2481454386d70eca1d8415b82ef0c622ab45a083190d720d0c37d920990c2481e47788eca40b0b3477e4db9831e0a7c38b81b700861e8c4f38db914ee46a477e82b70582450454f51a98dd617242e985d915b62b5c8c1c64b0abe170413187869b730a0c38b86eb0dc2100c1fd82150dae1d8430a863123062b5c2ec86b90df623ac3ea88bb0afe155c2ac86b315b6192c3c3878514670cfc23e851a918f09340c78a33118e477c902879d1b720be417191a9132936e68ef919714d60ccc3758fa5050628cc15b8f531b72084435e81491dfa265411285d305ce20d45b68abd0fbe192c0d88321109a1e1c38682a4a40b063c46391df1f4a093451982b70de248147a98efd0bba17649018af3168212cc36c83951ed148168ef82f905c646a44c252038dd617242ee85d30bb22bcc5a28b410c96157c1d685bea3d7020c0408b291ba227028efd1c516a61e445a651c58f3a1e5c5be51a9808647bc3ce8abd232e29ac0d88f7906ba3ec40688f60a32f080c7944f79808606c481a80d11ef13dd600e80130c96194c0c54db9818e3e9451982b7036e007400d800b02ce01cc7a98313232e3dd419686eb0e421e1a463c18f049a28cc15b81b7003a006c005830105f60ba40b380731b72465c37583330e2e231c3c389711eea29ca8cbc00b003601cc80691a90f2e25148cb8a86a353256454d919780b2052477c500d930a1e5c4cc48c78016006c03986eb06661c5c3c388c71dfa3dd42e9864b1319231e31e82830dc2192c3298a8f1486174c0bb81b10642079c41688310fbe1f5c47488c71ef71bec34485b09eeb052477e85d31df201648f54ef980863c8c0688ef89b73002c00d818f049a28cc18082fb00e60ba449089f712c2277c3cb805914163e8c199871706b636e2519c1b7008600740058e0323de1e743cb8f7b140e278c505876b0e2e28cc318876501f205ac4fd86d712c2277c163814f1ee93dee8f7879d0f2e380c7bd8abd15820ccc8064f7ba3de1e743cb8f7b22ce0ccc806919e9eeb010c7ba500d8dd606dc00e800b0ed61c5c31887650f0e05ac36b864b0cba195c8c2900d0ba617645ac5167836e010c00e800b13322df4163876b0c6205ac5b2814b1eeb404c0688f749ef7471402180f9233e28ce00d800b0e2e1d9436a86d700f1207e4e08a5b015a3dea126c18f08060fcc00d800b103e13e427b824d01e203b403c86d71466459c143836f066647bc3cb91b6a2cf06dc00e800b1efa459c3d189e715ce1c5c3b1863102d6460c8d451679efa06dc00e800b13ee2d4c38b87630c6205ac5a0814b235128ce1f9840309ee1b5c5198f7d1e1628ac8cb8b5294670dc4143836f066647bc507c797041228fa126c18f0de2207c25986ef07e6100c27b84f90dc2010c126891701e645048b3811d23de1e5c8ef89d7124a285c51f89a10506084c38b83330f0e0204191863d0c96194c5198a0f02ee44828efc20903b21d648e691dea2cf3df47858b5322a7374409b4f0b803a002c3d1828114361b5c369875902da076a48bc3010612454a126c18f103e0fcc20184f709f2010c00e800b036e245c0799167056e0c0417a81671efa09343d18a771592279c49a814900ba3c2a126c6f109661b844fb8b11128a2d4c5568a8715a21aec6e88efd00ba0c644e080810499245e48b879723dd245e1f9840309ee47b448b91eea397455447949178f46245c38b91b7a38a282a48bc043228206dc00e800b236e1d648e5863102d6)))) (q (q (ReplayFast.packedGroup 6 0x93602b8fd283d7063c12681eb0b5624744948921123a282c5be879f15ce0d8c592894100ba016c54d8939133125064a0812b1c3525065928b7d08060fcc27f899909ca38aa49cc04302560be40794929831e07ac2d5891d049a006c005892914162df43cf8ae712720d8c03a812b05f2380c1b88ac10412080c51f8a6f059206c47d549398086006c005807300f22a6c278812b093603dc58382b705fa1774496cefd147d24a60c781eb0b562474490c7910072281a48ec9550f2225622d5c24d031e006c00585ab0b622474490892900e524862d889190ece24b44a0892109de24f402f8e1a92431d9c4a0892d0b6224644908fa300be24f424d89390bba268415b82ff1dfa24924d0ce0306e21dac90091e69283151c8e2835d23ce380c900876a923b09342d585b10e4a24742a3803912c2011490b491d8b5624743b3824d0b6247fc4a080591c35250601c89de923b09342d585b10036002c48e80728b6313cc09585b0923b16ac126801b001624740958928923b16ac126801b00162474494c72900e9247627985b08ecf085417d82870dae08f22d8c043237d16ae8ce81eb031e1e648db4363893647c211fc0430036002c03a8079060e03da0f5c24d031e0d8c38b86eb003a006c00581eb0a8e14f42a887b50f121e1418b8339067e0cf431e864b0b561d9c11f85b10dae1b4c4ce89b1139226b44dc89a900f227140b685d305720174902814d13423c7c184812e8ecf1b844908935125224f44a6828302ea1aec2e986fb11d223b43ef87d71186218486f834312920adc34ac6310ed516c62a385510b5618f4370801b00160a14040823f0dae1b4c03c869513b627bc4ff89fb13be01740bc85590b9602648ac85b08d2b007436b800b0da605b435a828514861a543b3812f06120834749469584221b4c36b86b5008618dc3ad918501f21a5402c8ef88b571b5411fc761041f197474941eb8e2e07ac35a86b90d761af410787610c6227ec4a48b1509364792107d2150e2e1bac021801b001614c427984ef0f1201d458a89b912fa29fc12a825d06720cf411f8aa714a6058c0569165144507ae0f592150e2e1bac021801b0016083c29884f309de1e243c28075062e0ce419e864b0b56250448e89311232253405685d31ec619847b84941928227244dc895d0ba6016c78786611e3125060408e1b151e084c4a0869500b62b22547c97100b62a9a4a0c0810086084c34a82bd015a016c02c8f651ec2294c53f83050362288a34ac2830dc225a44c681750ba62db22d5c01b001601d4021892113c626744b089ef015a016c77b420f83d6485438b86eb0de21b841078317067a298c3c285030a72144434a8921133a0a145a989410fbe23a42d586fa9283202c08246958e2e1bac378820f14c61e142888539067a0c5c0f592150dc20a0c6ca86950df623a43ef884100722474494894102ea02141284a6384ca1c5c37583fb00261e0c3258555087a196c1dc87610d3e1b5424284b48d2b0cf42d5c5c90d0619f431b820c841f07ac90a87170dd61b848f787870f1218f432586530a0614442d5828516a6083c531821114861b5c3b0865d1ba9083e4f389e313b626744ff8213063205e412888450fae203c08241eba42a1c5c39286eb0dc20ccc3da919723de1e1c28185310a2218f432585ab050a2d4c34a820f242e278c4ed89ff0362084c190817904a221143eb883103d5083e37587b50a22465c19991ef0a061e1c32585ab16a60a1431e8a63041e08448cc82871485298e3708a8f14c62ad459881750642094442088490fbe1f6c474889f0df643c42ee8b190936445a547c6e10ba605dc37d88e90fbe210444b88c304a216c4349847715560c8c4de4a438dc2290c5478a7302ea0c842e9821316db094437d88411193242447446958d6a1ae435e87650ec20bec3188a8a8b571b84490891d125225344988941050605d419085d304260214128884110921f7c3ed88e9113e1bec345847686c71bac126818f0dc23c94199836323de135c2a38531242a1ed43c586ab0d5a1c3431e91970c963dd446486b70b56248448e8929129a24c414181750642174c10986fb11d21f7c42088c304a216d403f8085074212144a045ab8dc216ac4ce89a5139226b45b681750642174c10987df1ef6230c03f8b530b6a0e8424245ab8dc202042d589e3148e2ad45b68175064e174c3ef8f7b11861a542d845ab81020a14370821306463dec4ed89ff02f20944420884310921f7c3ea87db11d2238c44f86fb223227ac24d848f13de27cc22086970b5611e27bdc2850dc22db43ef884104a205dc0ba8a6296db0a14370801b0026222c47486fb0bba174c88b849b091e2c640498b3108821134137805d050e2a3a464c6e1140e255488a91c9157a273c5b6828304260c8c2e982511082211c3ef87d911d223247bd51d1a3a202628e4c17302ee05d45b68a6b2357192c19e81f89e4b063c792879f233b46744f3519f91be2082792d19f140d2a8e0fe8f2886c72a8c79291e91e4a09341b18043008a47fc07b804523fe46ac24d8039239148560218515022147fe01c8960a3331bac00d80130f0e1e248f08f750a2a46628f7c0432303085c39082b486c7004c00583330dd60fcc00f801b025614f42a881250f121e2c749869b0d521ab43908f750cc219741ae836304de) (q (ReplayFast.packedGroup 6 0x21c3c4878b0d5a3dd413749b987e6007c005848d092e0e624dac33323de465c375829107e6007c00e801300160dbc1b98209062608548ad806f013a45241cc826f0be60f2c0c58f750abe16fa4d4c9850f3a26524d0c363031e07b414f91df06661bac0f582911f4a0fcc021801f003a002c09380f701ea0dcc15b82f905fa01ac04e8f53048e059c0878efd0b9225047b4839f0732125c04387890f161aa432e859e92831bac20183fb0d361a843c491e10a350d8e0c781ed053e477c19981eb0522100c1f984fd09ee117c230812720520dba0f6c1eb031e010c0f6812906c603d449cc5431ca924a635b86bb1641210677e803d143d20fe19c91ee86c7010c09483630222124c254849f00ae01a441f86bb0d7a29fa41fc9390dc220fc4f789eb13e6277c4ce8441010a21043ea889911d611e41e286fa908308440218837111a089c22682b709ae03da41fc9390dc220fc4d48a7f14f62a0c04285dd08821bec47488eb0fbe1f5444b888d163120fe1fd8013003e0edc3708211125220fc15b8227106a20dc3ef87d5108223ac37d85c90bba176488b8aef136a2bdc37691ad010a47540b98251064e293a41fc2110dc2010c07b84d7107e08a441b883d0faa1f6c47588930df611342ee844115dd20fe3708145029205344a08441089a22343ea88eb0df6177450f883f15ed2506513883f165924a610886e115d6177437d88eb0faa20dc1138229056e05140a4814d14462c5441fc63503b50d8e09484930952127c37080430a6203dc07a82b700ae01a404e893906c627bc5758a7f0bba084435e86fb05da089a1b1c9390dc21aec41f89411252177437d88e90fbe225c1b185ab1505250641f86bb12721b8441a88370fbe1f5444b88eb06c61bec2ee8aee907f1aec49c89f313be0d8c10888a1044e1f763ee883e92730a0c13c89de925327ac53d82830b57084411343638882140c370804321e211d4122808506c626d428a810f160e0cc457143638d761b840218363021e0cc45be85dd0df623ac3ea888d14ad0d8e01e899c83db07ac24984a9093e063c37081ed12c225f44bc898105061aec2ee86fb11d21f7c44b83630a0614f48788941010a25721b1c9d706c607ac24f81ed12fa124c4c08441031e1aec4b082830dc212a44bc85dd0df623ac3ea888d089e23a43ef88971252028c4d08939132a16ac1d28791131a2664376864b06661e2a494c9b91251275e0c781ed12c20a0c0f5849f12fa1aec37084a912f2177437d88e90fbe225c2498981014e0a444d085aa9373027c70d4929895225e424983fb0026007c1db83c3015215447a441ed86c607ac24984a9031e24a42a3853d0aa204b4053809f014607b44dc879f123a279a4dcd1b3140d07b674981ed137200f458149b99672279a0f6c3fb0026007c1db8dd503da192c32e8661041a1dac0e68ef9137227ac4f989ff22320e947a649b9832638ba494c36303d6124c254849f031e006c005892913b6386c03d86d71372275c72a854316622ad26eac6eb0e2e1e12598c6d700160fcc00f839914862cc433c866b0cbe1dac3b081f304620bbc18286a90b4a45f43cc8a3f15823de45374b3196621e6428589e7158a17747fa4b31a386282a55acacd0f322cf4521c6eb0e2e1e1432d876093af03f436b83fb0806140c29885230e2e1d941828a43156a01144eb4ab5956a011450f4ab5956a01145114a43808a289a4dcc1eb031e127c254849313722df452185151b2a2cc4566879916793656592879915912df64ce89e70a2a2ce63cc8a0a9663140c5218515156a2c0e5838ae38f322b1255ac28308821aec37085dd0df623a447587df0faa225c4468aab88ea295e1e1844e948700f44da49b98dc2010c088899d137226d44de89b105061aec2ee87990df6274c47486eb0e2e1f7c3c4878511860cf431e864b134a27240ba917093b70d8c70d81eb052224a424f800b07e6007c254839909260fec00983b70806010c00d807b05f6380c1b783330662148c4ed89eb13e6278c505899d015a142c7c683c31f21276e00d800b03d6127c03d821505221b5c17d823b028a0dbc197833106660dc41b183f3003e12a41cc8493031e00744ed84d7041205ac31887630d5216742e48a43007a2baa521c2830dc21aec37d88eb11e21f543ec888d104211340ca844102ea295a4edc40307f6148c3b586730aa924a61b181eb093e063c20183f30036002c27f8fa3013a029403d821512522c843cf87911592276c5924929831e07ac24f89290506124c25486e10d76290c55a879f09ca2b145558acc956b1aec14186e116062ce457185dd08821e6437d8ab511d223ac90a87df0faa273c44b888d010a2c6622783c308f1290e0c781eb093e3e8c49484930952290c55a879123652ad635d82830dc22df45838b3d09ca2aae2ee84410df61134547c8eb14a723fc4464a4383d60274052821513b71bac199826f06e60ccc10186eb003a004c0c5864b0f1614e472a492993de281c2728e5686c70d8c494896086c707ac254892906c5268622086e112720e944c686ed1282257404290f10a06142c4cc87170c961e124a0c0430222022428a810f13320cc43cc89749273010c23c8475010a140c088895c9253248402180c91c6d24862a380d70192010c71f491d807a2b122d5c9950f3e25d21b1c03d12f1) (ReplayFast.packedGroup 6 0x207c5154729851e1e5c105836d03b20cc419791c08d131b540f680870ec61a240c7d00d031e088e54387971535063e0219141003a002c11187971582082c318863705863c340b7818f16c9088e0219141003a002c55682c304451a26043828f0dd60ccc3c3865d06d907b642087170eca463c0f68363950e1e8c53b41ed90821c5c3b180432282007400581ed155a261456882b9044718c431b816f1682063c51541ed8086450400e800b0f460a044ba81b7238e18c456b81eb82de063e0a791fa810f010c0c786e103d607b4043822104461e8c34483631082279c38b82830e52450454f891d14ee1af437d88eb0faa20dc4d08975125a0b0c36a8efd0501268635e87a30086450454f821313ce0a0c07980f700ae3c2c0a48228925b2b2453b840307e6006c005897509f201ec16184df00be3cea48ec40307e6085436b828b047a1d94034882180de13e2394c087031e07b41b188410e2e1bac11187a313ce1a2411081eb08060fec1f9801f003a004c005872914ee085436b828b060e46441828db909f2114c231848d09461acc8bb8acd076e2b140b585870abe2b6c1d28fea8e530adc14186e108060fcc35e8efd0df6245c47589750faa20dc2d5824d09f2128c48e43638d12063c11187970442021c39281ed03d6100c1f980431042282c1b187670e520bec034914106e213e45609167141d0d8e3cb8a0b06c62a6c15b82ff1259267637086bb21e21bec4a0c8c9112d1a260c782230f461e5c110808703da07ac20183fb00861a244108a0b0bba2c1c24b8519167a04444e985071cb12086148833310420c041b748218522100c1f986eb234a0ccc38b848d1ba21e1c1b9894109f21f6632e876086c7010c8a083628d1321044f3871723510d8e3cb801d00160a441b8836f06660cbc5058a9b1582283c5378b4d058205240d881671ff9088e04381ed031e007400589f704460d8c3ec85c90ba617645a28b410abe1b4c318859f02ce0bfc5a6436383da063c0f58087044227dc11186890522100c1f9801d0016085436b87670e520bec0348371047613e41b186958d2a05aa3ecc9f7150e1f647018b4d155a3cbc51547d9856e0bfc77e8a2a8d130a448d28333092e0dbc57982b705fe0bec2ee8a2b1dfa2a1a111c18f03da27dc141808703d61b844208ad10dd61c5c4ed89df04461bec47688f10fae1f644308821032a1a245439205029a28ac5a08aa30c6e1b4c52d8763056e206e18d83428d13051420183f3042a1b5c14589e3047601a4037919109f2052c3b086311681088e14186e10d121ad435c86bb0d7a2d045888a870c6212342518215051601bc4f18761028a114c0ca86b31036157c3ef8b452362230c2d94221810e07b40f5818f044621044d089f715a2267411049eb84a243ec40d42218e2e08844efc6eb0b92174c2ec8b4523062d02110c9db0506028c05386e10df623ac47688f1007a1f543eb87d915e6223443088210946125c0ca8b1116520514220822113c62a1c90289df145618dc0eb49e38dae45da4efd205029a28ac5a086d3233508860a28b110086135c8f6844d047245045438aad04420c641a1499d934207b40c789f703d61aec58884a31339276e0b9817702ea2d148d58a5a9343021c0c781ed044621040f587a313ce268424b891c93af040c128911d101d2686566871713ce46a414186eb013e029c4d08e9313ae0cfc3c38f750cc2384413749d7959a100c1fd89b10a36141c6ea86611dc5268605186e107f60fcc21f84a307b22b2435d86fb11d21f7c44b89a112ea046c4d88507010a43c24d0c40307e6031c26f84f91f2921067be9202844707ac051808703da063c20183fb07e600740058767024e048411182e905fe0d740b389a113ae4694749843f09460f641e984f9108245848c28ef913b61e5c543805f1621276e54d805f1649275e1fd83f3125126d621f8e929343021c0f681eb031e0fec1f9900d234a24a67498395892e10fa111c1eb0242049c053808703da063c20183f3044640348d283330e2e12344a084f90ec9088e0f58127010e028c3b381ed031e100c1f98395234a088c27c84a3125227dc3cb8a0a925324a44cec03d15e524a63cb91c284471dac4948223141524a63cb822313ed0e5670181eb0242049c04380a30ece07b420183f3091a13e41ca8841808627dc4f789df133a464c4f14395810e0fcc0f5812703da100c24684f90ed6028c3b3822286c706dc50783948447007400586310c6e05b48c291fb01aa3be2043c1ed03d6063c20183fb07e60a7c7d291df05221bac3b6833306c626844d48087136a275c0908941125209bc10a86ad1ea6088c3c4851b092e10fc4f58b4d048e210416f91f6925307b40c791df03d60a7c148833313ae04844a080a3232e1bac7d282830dc2100c1fd83f3003a004c0b9818b1eea1e2c3c3851b0d52123424b847f125210fc2df85c90bca1bec47887d91042276c4f58b4d230a06524f5c35d1d25276e00e800b239a45dc17b816a93af07ac1b1818f03da26844d489b5053e477c19991ef232e1bac7d2828305221b8420183fb00860074009836f06e6456c0878209048e0c4c10a806f04de24a40b9818b1eea1e2c3c3851b0d52125c23f85bf0b92179437d88f10fb220840ca814b007a2bda4dac09f013a456a043c3330dd60a444da809f1372))) (q (ReplayFast.packedGroup 6 0x1bac3c3864b0f120fec4f9851b08fa28cc52b863706121a144208489087d28ce38b86eb042a1b5c5198a7b8d6618c42b34a57810e07ac0f6864b0c7a20fc344821305021c5c4188729031e0adc1fd83f30616245c50386310d0a0e545074a4f810e07ac0f6864b0c7a20fc344821305021c5c4188729031e0adc202840307e6007c00e865d14660c2c5078917052a26e4503916101e202a2519c7170dd6085436b83070d661d842b384f908be057c1ba4a0f84260adc1858917140e1b4c3b084f501e2287c56d8a4b02f2283a50fc7a3150e2c444a2805d1c35283e10986e114ee292c49a89b104f20c840409120940f283c3d18ad714ee281c56d4a0f950e2d045a28a078d7a053c2e5836293e7021c0f581ed0e2e1bac3c3864b0e520fec021801f0026374408783bd04b209a404484b709661b544f9865d0cce1d8422f83da93e7021c39481ac921f26143d1897490631ca404381eb031e0adc021890f03da1c5c1408a6713e620fc3448a0713960cfc087825904d220c451b8a0b840e06b2503c08703d6243c4f981ed0502299c38b86eb0e52063c2028043003e00744fb8a370c6e0c14184820703ae19fc420899102b6192c36a80ad0ace1d846e489ff88a61aca4fbc1b11c9527ce04381eb121e07b41408a670e2e063c15b89f3060e0c141778a370d1204d4418c1b115be0c6c0f686eb1ba20cfc8c58b350f1218f432586e70a062da40bc81e7105a20bc41887df0faa1f5c42e884f11360d0c87982450d1e11da4f9c08703d6243c56f81ed0502299c18d818f056e2a4c108827313e604d419f91ef061618dc10381d7028a056c5ae86c71bdd27ce56f8273063607b438b82b701de0c2417a8a370d120d0c42e885f0fbe1f54426883721e61a1c0d18b5d13cf1b4c3188760921f021c0f5818f05fe0c044878a3693c706c47d949db82fa07ba487c04513211ca604381eb031e0fec00d8013001617bc2fe83b90e521a6434d869f0daa1d7436b84b9095e4384487830100f6276c20183fb0a3e279c090915a93b7082c19989db0f0d243e4ef80870bfa07ac39486d5095e07b434c869f00260fec2f783b921c212e414a86d7031e1d7435a869b0bea172415b801d00161e1c13183390d12084c4878841061205bc0d2867913c5243e0f683390d12084c2fe84af1ba212e42fa85c9056e243c103819f0cf204d44f1c9e313e6245c1b187a315ae053c53b49f3952628dc5ae814f1cd5243e05181ed06721a241098263052a010c0d2890f028a0d8c5498b49163a272c8c9899086c70d8c23dc6e104f211ea394c0870bfa07ac39486eb13e51ca604385fd03d61ca44f9c1ed04160fec1f989b493df028c039491d88060fcc48e49e7a01a2642394c01f080a007404385f50bde159c4ef87170f0e1ca48c449df8cc2276e32f8e92923b114c27c47298e2e100c1fd8dd514661e1a140c33d0ca6088e0be81f8831f021c0c78223047717ec57d4223810e063c10a82890dae08ec0af8159047a010c8a0840307e6007c00582230e2e207c48e87650ec6118c27c839f097212cc07686890e523ca414047298bfa19743398dd508fe0f6a344cab9153e1e8c55642818d120a0451b8adf05763ef2140c7a30502292c0d88fa88d132b445158a5b057606c48184223831e021c10a82890dae08ec0ac823d008645040f6820b06e20db40518331065e088c038868884470fec201851f008647043948223201a1e5c51589c1237a296a394cab90f2e2ab2111c043146e2d244e58991058e088a344c20b0d11063e043818f03d71ba414b86cb0e51063e0219141010e0074005818f0e2e207c0f58201040e24a40b789df13ce1e8c5568a87168228ac4ed8a5a93cf002c00e816f153e29dc5258ad7143606c40a782c11ff9278e005801d02de007c1f9839f150e2d045158b1115e60e2c0a78e6693bf002c00e816f15722a4c5338adf16ba28dc4edc1b10572053c7fe49298da6468a0f5c087003a002c0f58263229a09540d681a50bea05ba420c40307e6006c00584f900f624a20f5c087031e1c5c37581eb08060fcc00e800b0f0e210427c87650ed61b4c31b865702de06a2494d15b130a25d43d189909083063c38b86eb0f12021c40f81eb12522104487c40307f60fcc08d890e9253100c1fd83f30086006c00580f300f20274087890f9252146a420d1530965207e147833304160db20c7c1eb010e07b41058371031e049c344c4b90bfa449a0c7c1ed0086450420183f30036002c27c807b0d12063c3b541ed9082243a0f5c0870086007400586d503d613d43b2876b01ee1a8c38b881f03da210414786310c6e082c0b7892d86da098c0d2481f925a021a0f6c0432282100c1fd801d00162d2455c8a9316f2243c08e89cb0a3e18c431b850916ba28dc0b7814f058240520f5c6d500864504043801d001607b440f87170eca1d8c8c789db15722a4c4c882c30c6218dc5ae81eb146d276e375892c903f021c40f890f13431ba4496c2970e51207e043828f0d121ba4394c5fb0e151a26147840307f6010c5a48ab9152626445bc82c304160db419889cb0a3e088e28480ad1f0d07b636a80870036002c0f6822300e6028c105837084471b540f6808704461d943b58717031d088e04386d503da0a3c02191410d121c5c3a3900d04461ca455682c304160db40ec8331065e) (q (ReplayFast.packedGroup 6 0x17bc50f424d831e093424986ef06c6002c1f9801f077e0e6404381eb080a0fec009893d0d761f7c49a879912b21c5c28887891baa09943258a63077225344f98551090a293c34f88eb0ec2282c3ea8615129222ec1c585590af91f7e00d800b0b62082c03a8919238a456a3edc405003e007410a86d714f61d8232bc04305de4502126c3bf06c6021c0f584b5031e093409483bf07f6004c00f83b700160fcc1cc8e5108eb0f0c729424d810e0d8c0f583bf096a0a540c7840307f6006c005824d041604b41b9837106660cc4197832d05f60bfc291807b22b626044cc895d12d225c44b2850b13c509361df83fb0026007c1db8363010e07ac25a86e100160fcc1cc818f049a2b344ba8ac90d76195c4f98adb0df60e9447987db113e1104021896d08ea26c428181230221195e02186ed0bde06048d68a4315ad09361df83fb0026007c1db8363010e07ac25a86e1031e010c3cc8a4f11d223ac3ef87d5112e230c4468a330cae2c9459e899913a61aec2208123022209342818aaa8caf0efc1fd8013003e0edc00d840308861b8400583f307321c5c14090ed108226944ae89bd13e6195c4e48761074a05e436985b30ab22712519c897077e0fec009801f076e1b84519897d130226644b68841074a2632527c6e100160fcc00f83bf0732293c38b884113e61bec35a86b90d761d843188b1493e717248b089f2949f1b8400583f3003e0efc1cc8b250d761bec2e485d722c22d92519c6e100160fcc00f83bf0732010c44b8a33164a2cf44b683a516e217bc8b08b651487175c1c590b301a23e3a519c3bf07f6004c00f83b70036100c221800b0e2e20fc42086570ec21dac36b807b0616456c10391c48caf1c5c375800b003e101400e801b0c62159c4f986571baa453c29e825d22b61acc36b807a8caf197432d865720f1210637585ef0c96446a1b1c18f06c615444208e9293e717442eb8b589083063c24d80870daa13bc1b1853d093e07ac1058a570fb31c5c3ec8dd486c7063c24383fb0026007c24d83b709de127c36a808703d60d8c2aa8a431082082c10082070cf2199c33987610d461c7488d8a3313e62c1c51f8ac114de2dc40d885d11f69210600585551486010c08881eb003628cc539914101ee1dac1b88a830cd62ad4527915b108201cc0b98289035929ce2aa8a4314e616c452789f38f3227ca539c5551486002c021811100362a0c8ad807305120bec182823105de2ad40d281a902e619ac4209163147d21063cc893513622a7c285884086c7063c24383fb0026007c24d83b709de127c36a8087080a14e4505836314e61c5c3b28e930dd618dc005801d0cda19748a7913702de0c1c118915b1507246401d897894e7021c0c7849b0a72127c0f58e930416295e4f98a330f32293e4ac803b160d28ce4a8803b15fd27ce49a803b15890d8e1f9800b003e0fec2028013076e282c1cd81eb08061d8435186a90e2e148c51985ef06c61a0432a833b13b50d8e1058207033e27cc5258363158a1e6457f4a4b94361e6451b49f393e62c1a519c6850cfa080432a8a1f8302170a505c6310bea1d84342867d0d461c5c1008a0b0ca9283e00d800b014601d2394c32f0e51282e0c091ac940f148c2aa49f386c628fa4ebc36f04ca02a24c2d141158125b6042844108f1245e1c58f8e921f1ba414b91ce91671bac288878904ca1212113c273163a12d48b782730086068c1138a3700be2644094830901ed20de02c8831a3b616aa1b1d0af06c60f0c81381bd20a11ca60be81ff03dd171637485f70e150d8e82a81bb205506be37491ce831f063c043801d00161ca41b1828f04160bfc17d85c5035e19fa2e2c18f06c60bec17f808704160a3c394801d001617140d7c63102de06ba2e2c18f06c60bec18082ff05d2021c105828f10621ca415b840508060fec1f9801d00161a142e28351035206b40a2816f04d605f40c086d30caa1c5c3c487610a06135c27c890f094622cc4b88a73042220da459c213122e20dc0228a12906f09e435e8225106e1f543fb88b30a5225148f580590131245e4c2896d0a5209e435e8225161a22ca487c3fb07e610fa420c213064602b437082850102275a344c8ef101d1716043836304161ca4147837304c606b21b1c8310e52021c0f5818f03da0a0441f868910820954131833f121e0d8c505830a86c727cc31e8087031e20c439481eb03da0a0441f86891082098c19f890f0b8a099412a82b703d607b441f86890426245c50386d30e2e18c43b080f106120d8c14080a9141d27ce043818f10621ca40f581ed050220fc344884104c60cfc48785c506c6084c38b82b708060fec1f98dd50a3627cc1858917140e1b4c318867d0ec213d40788395143e27dc52549f38c6e081c33f45c58dd6100c1fd864b0b8a375448ec47f0a35243e1839191121e04d4021918d00861e8c4e0917914b5210604381eb03da1c5c37588310e52063c202840307e6007c00e87870c9621041b186d7060e28cc48e921286c707ac0f6883f0d12084c38b82b713e60c2c31b820703ae05140ad8a4f06c61ae435e8a8a949f293c3d18ad70b962b6a527cb410b962d124f9c2b701de245c4f38a069083021c0f581ed0dd61c5c3c4878708060fec4f9851b08fa12044208207149d210600e801f07e6100c2028087031e1ca40f581ed0e2e) (ReplayFast.packedGroup 6 0x118c27b42af842e0aba533c13502620a441b648e391c61a5a531c01702d5204645c881094b709941b54a57891214623f8c8e70fe1293e90388b48fff1ffc47b8868913723bc44d488989862222525c6110c1e1aca523c4170a9610fa521c023080d26662a089989467106c89a4a0b8e3a0aba4f9c3870d65278e29384ea93a708740a947ef90b61fba4e7c45f09f1272e23184f89393130c3bf85350a3d270636a8762937b010c026914293631bbc3758522935b1bbc37585189353097c35885c0919b15e40c988cd071d269607781389007236c40149998efe147a4cac7450ea21aca4c2c707096d2606051846700e925d61ac836704dd25c687b862691ab22bc46a862692bb00ac20d846d073125660bb90de92ab104c02390f70c49254645788d48a4300b41ce451d8a420fdc28e465187f2100428d46498ca2192420345a78dd60ce42d347898dd61e224a6c2f30e3a1d8a4a2c297035924c610a8069051608f2156c043042e0ab2435c0a302710a7e435829f22be2d22483c0d11f89231e12c82550231222629b84fc8ff722241f442ad866e0ab2110ce930ff63a7c72683f307f6241c4a6843f0442049c09084ad12a224c4021879d23be270441f8aad107302b471c422187e60fec4a6843f120e1fec74f8e4d003a002c11083d9051e06a40d6912704d605cc0be8839126212843858afb23da1b340b781d31d2a1cbc74d48398f3a477c4a28a5b107e47ac1428aad118e20e473c49318ff6393474f822107e60fec4a6843f07b20a3c0d6817d224e241c2018b4914ce1e4c5bc883f157224c427e895109c23a52498c2fd126228da4a8c9a9132125362a88e4c927b08c40d44907927a3934021800b0036241c095812d024a26544aa89cf008a28ec17282f7157a2a5c03980ad00b23bea483c93d120e39e44a682e705fa2af451d81c303623a6c535865b03e5253620183f3132a13f40688e94927b3a34701893c8ff739341b08e8d1c061fec49ecabd008639e414e8e38926306c473c47fb9c9a0d8470187fb023a24c40ec88ed8cde3a4a3fdce4d0ff60d847018907019e23b44b84931926225c4164896492630b2c16f8a16920f010c71c47fb86c2010c09581271c72380c73c829d0ff61f0c55c47fb9c06241c35b87fa920f26b4476c29d1cf11fee3708e030f1e010c73c829d155a24c404082850df223b447988ef117222d43fd809900ae03e426b852e919323244834935a2f616aa490c1491ff5246636789a0822b100c02183fb0a3e14642408114922f0ccc3d98372854f084c05682a69187084c153489790ba2236484890690d70a7c56f48658dd20a5c385484d84ca0dca41cca5b036228aa3fcc12b06e11f6e47c886a8fb302d43ebd0f90fc91f563f7885b10e50936041913a831f063c0438e9e831f0d043ea818f0fae0a7c74f418f8faa20fc37585fb052e2bec38586cf0fb61f641268273031d1f661f9840309ee2a5c54387d914fd1f6e1f9840309ee2af45538aad0fb313743d090848faf2dd45a487a11d3d063e10987d5107e0a040c786eb0bf60a5c57d870b0d6a1b3c36687d9152e1f5c1a147d9803e0fcc005839f042620fc0c787130686219443389050fb22c5458887a1211e41cc2ba873a8fb3219443389050fae2a1c3d090f48faf21844778839044a05140d447d5a38a3932379c8ef1071093615f824c8b6301742d5436392122132126c2b705720aec54b8a3b02b207520c7c3190636291a07ac087031e0d8c07a85b10de6154429e854703d60fcc00f801d001609341cc8aff1d262b143ef8799040e2c1c37587171baa1f643c486610dae245a126c087031e0d8c2d886f30aa214f42a381eb0806007c00d84a9091e17f422188970402081c3ed888d049a047c3ea804512e91f563ea827d0ff22c744c88b350fae299a3fcc27d1b2a1e644cc8a6f167a1f5e02d82d30636020c8e9424d825e09343ea8b530ff21e6446187d68ff3272c59a8b790a163b3a3ebc27d008636543cc891901321fe43eb886106860adc15d89849233010c02b805d01f20c1c54d424d95be24d44d88acd15922b9c3708b530656142c12647db840e007400586eb0e2e375432587d90f121f6c369891782de44da461c31d13a5225e0c791c50b6122365258a3e8fab25443cc89588de715441058e928b6303d41b1818f010e39542a18539087a1f5456285b104161bcc4bc47d583d62bfc3cc8b071baa1a263338e4c849b43c40828689113503d60c780f5047f151c49c4227840e075a07ac36300160fcc00f83bf0732021c0f5818f00861f7c1268b1d16ba0e2c3ea8adf111a03d44c88fdf01a23d9a07acb1d0d8a010c07b80f5056e0c1c17a823f15262ae424982110632089a446c00b07e6007c1df8399111a04a401d8950911b26445078921008621067a180d11dfd1f560f585b1041626448e286f38036002c1b8915b05f601ea126c08706c6002c1f9801f077e0e643ef818f0036093413882850de609fc13c87d5108216c4105837105f601ec90c484180160fcc00f83bf07320fec00989351592124c1db8acd15ae0e2c7f185ef15b60e947ee47df8bea45823eac00b07e6007c1df8399080a0fec02180130aa21f5449a8ac914ee124c09480a302461b5c32b9177076e25d44d88a0b153e3a4c56b80ad033e245a3eac12d0fbd093601d824c8afb))))) (q (q (q (ReplayFast.packedGroup 6 0x140425d8725108e233c31350f187f243a63288519067e1e1a40ed19f107515fe0ca881d0afd439619b88b8a1c7038c26484f8903b22ac40e50e1880213e286fd209068942f6053809f04dd42be1f4910909cd16de06f81090b6d426e0e39042a11f06ec09e80470f9a1fa240cc81911ad421648a860310f141e63a984f695cf16645734151827a0542839c4cf022d058e36d8162a0ab1c74537505188ce0f5c1cc502ba20a0542814c4cd080d409e2bd839091031814423487990f22202241c483076d058e0b1917e9f7b119c7de501584f21bda806c40b07193fae1c183d111c53f7639083390f0d3f4e22f8fbd87960e627d9c53109ed3eae3f780469f4b18148884fa38852211a7cac4430d653e4e145823c9f233be40234f8781ce01340614f7d898613da2c2c399073616142324f7b82ae009a7bcc54509ed134601683ef09a613442cd839e922b109c48a4891917e22427bac44108ee113452988989ed70ce439082ae9ed300ac7b2c41d08ce0e627b0c01702d90296052809d04dd23fe07388fe9ebb00d41374f5388fa110a7a4c6030c493cbe02480c49e4f05f40f84f258a4e139a1ddc5b90775242648480629e3f01cc36e80749e1f1c741584f0d88c601da785c54d09f93be63ea838e9def183430586b29c2301cc03a86dd22fd274e222838b13a601da6f7cac10d6618342034dd18bae2eca6e4c87f115936e61c0841d080d2b8e20e8ae29b2b00840b54ae38b322a5a03ecae3047901de03e800d00ed2a7e20f85970b1236523a3c7590e8e2b0454f86b29b2b2b0427e84f90e8e27fa30dc0c90c35260601589809aff1024223838c991700b42cc839e96fb0f5c1cd4b7986721c843c54b758abe17025b8c467073d2da633685a288cb115423286b296a721d44344ab58daa1d923f0c8750fc102d62a98ab4811f012c06680b4811b023404780268c37012c05a4619888e103c30d861909da22944e44b4d88fe0ed2003c0070ff52d261e1838c968b154c09a45678282159a59ec0df0b6d2ce63f28046966b04fc0134b31897e02da489c85712252ca606b804694e700ac1cf4a0b81be23fa2cdc58b0b361aca47cc4cf11f12726223839093331b342f3855f0b3d25b625f8959809602e248ac5af0751190e32188dd10f516de02680be8b0f106c015846d073d028604d80a104dd159e2c385b70acd24260a387ca91ff013403a48fd8d4629ca466c3c7119911ee35e847a91f310d44cc48f78dce25b2477c6e512b1239e064919491cb1bac8da48e3886244b246fd119222d236637290de8b671b942d945b58dca16d21c6c37907190e461bc8390871f0de41c742a384260a8a23bc6e708ed22f637390f08df31b8437c46fd8dc21bf237bc6e10ded1bee37086fa88f31b9c23c47778dc61dda3b9c6e30ee51dee371877a8eeb1b8c3ba43a986f60ea2112c211044908a610882289173085c5054867886a272242bc86710ad208e43388228ffb219c3fe484391de210a447c8ef1179216e477888e800f216c003481990b62062403c85b100d21fe47c887e902723e4409489f9172227a449c8b91125202645c8808917f237c45f48bb91fe238a457c8ff11f922ae47f88ba909f23fc427482d921220b2405c9091015221e457891490b322bc42c47cd91ce1f3243cc8e710f1211e47b88468f9723dc3e5488591ee2362441c8f711551a5e472869687d322141f4488191060fa243fc88107d1212644383e8908f21fc1f4425190920942422c84704a1210e42282508fa7210c12840078fa6001a3e7c7cf000d1f363e680068f971f2c0034adb86f20f1c2ba840b15b5287e3768a1e8afb1bb42be4b258dd6453a2e2c2970b8914861c0852096431bb48ea4b1d8bce3c9a58cc6ed2359207e3d9881e8f6b1bac3da4b118086450a583c2831915030602180c0817b010c05e40c38086030a062c04301891e361e39112877b0e0c1de43b587060ed23c2c6eb0f090ad610b82b48567085c159478b8dd61e323c3c6eb0f0d02fe02180be88870e14221470b8dd21c2a1ccc3810731086e375878a80ab086c02a423d842a08f22e1c6ed0b852c0e37690e48b8f1bb42e345bf8dda16fa0d1c6c703452bce37690e28b831bb42e043bb87060eea1dbc383076d159e1c38566872f0e041cb439f87020e7a1cec38107390e6e1c0839a828708640a144858dde12124d4c38115e51a9e35389a892bb0e044ae41eb8f6e07aa07ac78f01e9021e3c7808695ff1b846bf47d98192012c3ec804695e700b420d846b0b360e7a577c547139d2b062638ac0939f106c4e74aeb87d60fdc27c48dd915e23722c8c5850b221aca573c41b0702117c1cf46458ede1912571c02902d52b7e0e18e7a95b70e3c568d1290c491f8e42d87e2959b0e0420d845f005a0e62564c73709d50686128869721fe210a0b8c1a104dd05a60b8800f02d12b16143829100e52b0626286b2957b0a4414380789573033c7b5484b84a2219c4254ab58e0a12e2556c28f06d52aae1c0841507312a8e7e880d11ec91f9e47c87e6953f0e142034a9b888a12e254bc381005a0e6a549d0930e5e426a543c21721d1236e56a8ae90f2e2b82452c8a511b621ba541c4c309f129fe06780db1f2529ee7ae84472179296e52d80a88563085c19b82b094ef036c0678f6c94e71aa430885c30ca929be10b82b094d7) (q (ReplayFast.packedGroup 6 0x426c54582eb15620a7472342eb808648d2150d259041228ba0f4d259145e07a41048ad683d307a418c831f24c907a692c8a2f03d22a2c150898906063aba150d27103d22a2c7459259145e100c1f980c70692218442f8f2d115e0a8406880c91fb6427c79f854713950a8618282eb16c22ac41509135162a1b7486f8b5d051a1294245917712922cb402b827d24d949c60218e4683d3010c0f48e46a4df129403941e984e60d144308f2d0de607a406485ab0d7a1b245ae8b15094a122c4a48b2d24db020c04c41e9a4b228bc1038273068a21744169259145e07a40fe8a5e83d327ec0ba8e8b24b228bc75781e903a2181c4aa8ef2a4d700740058a8b02da426c1028ad6a4b33a2c92c81bb1ced49660db840507e6496431d801d001605bc0b58657156206c452f82011d3d49660e18ef2a1370ae492c4fb7945e3edc84d526982ea0652933c6c30b554996558883f16c9498e35e8224a4c30a1c92fc6d722fd49661688ab124962d8284dc01d001628bc0b792589ffb2a2c00e800b145e05bc0d882c121363ff292ec06901e5496e01c89489f6f071c0dd8fb6a4b33e9c0e18f98a48b03bc92251c98d7a472292bc897223548ae021922aa4ab1c4c4615253867a086a928c795249f1c3c3bb524d807227ea8bdc34322f60892925c04305e64502924c1191389491e45788ea931b174c4c650df8d6e437a922c75709f907e613481f8a4871c543bb468b8d1611da920c043060e13cc07b523f85121b6c0af9176a47b1c542848776a4770cc41b751d1a3a20d2a32cc65903e5280e13d8a03032948e6146823ca46f0a34368917e83ab056410381d4a46b44f415982550d3645fa919c6dd00e24732918c6a90b3948be1718e02a45b100c1f9854b09f148ae19a913ca44b010c0798129244a03e2914c1c3244f104c023522580d2100c1f9828b01de08f464f86dd09ed296e148812714b5488e17e8370a4431d74359521f898610b4299851ea43b0ffc32a521b8aa210fa90cc53f087d485e1458238969b10c45a652158be60dd2909c3ff004d480e0e28046a4031b444985097a09a06fc84b42d385a60d0a531c00914c5005e00b85a107710ea621383a88c87109c32183a8a3ff157c2df51db8856476a3f0c7e10081269604a8525026d0f961ae89a487c70f8c00183e523ee0a74402c80523f720a40da51f7853a034c05c51f5851208e28f8c23102cd471e30391c68bc7165c2c486b28bbf1bc457d85e30bbe06342b48168a3df0d841ae8682a3db09e41144a978e6e180c4b84a4384260c8c42545b382ee15642d948498086134c1558a429007105454b43e98c0a070414e83e91092200c41480b9000246128dec539237947ae206838ca3670f5c22f91b28c5f107c200862f09fd479e215854323b50ea601883a8a3cb14cc21f44e7871a229427351e1a1fa44628efc3ef087d476e1e7843ea0f30e0c1e588e288a3130c20f907888971144345844aa3ab09dc8fa51d3810a22f28e7c4dd0d8211428e4c2790df10eee01a83ba9ebb00cc7ae51c78ede19028e1c8f50df534960ca8bfba3c61bea5c3c5d70df52e16220844c97032fec5c0805b00b234925c0cb81170a017c5c341a18ab206828dfc29106dd290e52180c29ec300247b051bd885a10fa4ebc29113ad46de1768228873f106c1cf51b5805201e4010816c97f72e045f3805d17f51f2e01887caa367106c1cb51b18ebe1d742ce51ad8d761be28d5c4ef0daa1d82850c515067e086a82fd05f1cce39c42ba8e72a0bf417c2bc857b1dd5417e75d85771d71348e37082850102210a65fc59b177f00b41cf42d985a60b641638d22977732fc6608bbb05722efa660ccbf057a0b0c660500583924012661ccc320be07248204cc3838606fc85047d7809602e43eb8046997f2ef465f82cf198545b60df916ca353071c0e18ffca00b06fc0e29004a2d7070c8b551a38a0e3dd2890c089023118ae03791a28c4705e489043dd8c460f7431551a58dde1ba425948cd86f223328d1c6dd22ed401e0e481c7200d403e83281c5201d1a4644686e306524564348824aa33b1c3c88d873d115e242a8cdc461158146663ee8696a32f141445e5195911a22c28c9c3c7078a428a80ac6bd202946461b188faa31f1f6c6bf4501897e13aa27dc4fb07de1402872c0c321ca02fa8c6c76f0a1d25c62098971008d2c460718b10a317133c084851a92db25b403182c509d9023e25f808ea3130e3445284e8845b08b403951858c0a06d28c1c543087d45f60b3816b0be22bea8bcc6b90de945c632781870b81459e041827701321fd43fb9151161a11dc34585aaa2cb133c0604a0394060d2a38dc7190e36101a7b2c02b07963d928afc6330be6456e1c9859ca2b30ca43ba51538b9623628a7c3810836101a3d5c7170f561d828a4c6bd0df5450e38a88c294df0cb453751358d82139439e512d82560be41b7511d810a141c891511b8e1e1dd288cc6c104fa0b442d851178f520cf43298b24a22b1e54889c31f068d359e325821a9ac70c741a34d61860e24c264fc6d71261327604091f4856302ec1584c9b9ac2327c64e85cb193535866b185d90ba635826b1cd670b9e358a882c31d21bf1e7c13f90df0df143fe38b878893c712f44f14ae7805a2b9a842c37b210917862f087d110f543ee19f878aa0f3151483c50f389f2) (ReplayFast.packedGroup 6 0x1612517cdd5145d1d163648744998310a48e342d985b233023ebc0c90fad327613b8c9ca20b1adc882461987ce1862897c427225d0bb613c82ec83f31afc0fc51a9897e47da1f1c00507c52e1e35c8b86a2db0adc8b65197839246a2896c287225911ee108847a95470cc4551518d84f2498a8a4c325248516ce2e785b2a2871af48f6505180564142813c40b204d450613c9148a22b0c948a14f5389963d4a7dec02b1f792ca62088b2891f3042447c48ef8b9e23ba568c40b15a20e3a87ac2f92465439e17d92608c570a2c3154d618dae35822b3c60f0acd171636685c4a13f181c0da407d80fa05a284dc3c1122942163f6860723f540c626480e309f940ae19781f6a02b149c8c64ffd8db61672471c38311c52bce0838355026917a62af85e915e508b6050822c9fb7130c7e9c53709f13ede01491f0937b039c4de4fb389863eca7a7c109099e038405f4f3f882e479a701d20710a1327e03380269917238447d873c93e70e144f94b7187aa16544014b658a2a1e225b0c3c521092d762b4839696b300ac5b845b7899e16da5a2c4c901c62bba5a0c41d19152cd620d8fd2965b40ac1c74b1588fe12c2583c4bd1f452b5e1e28914956310b490c4aa3824246fa3bac3250e2a0a94489877485db498c17690149517013405e4a6b870600d459a4a5f8b4610742cf4a2f8436169c199831093f71c4c39e49c58d8e16aa0f4c6bf03d12626021894994ee2a8a44bc50723a51d1602f84df1709196636e806f1f25195e0349224822b100c1fd81150242147a1a2c6b90bb20a8614186f683f30b6c0a7822483d3187c38982c90e75063e02181e916c207e415b91411562063c51782bb112e2b5a0eac2852359063e0f48b61031e07543de8ad683ab07a45b081f9056e010c8a08ab105722a2c15e8989193e25240ea924c83f307a45b0818f13f6063c0f48b610cb21d543a28897008607e4558924b0cae0bd415a8337168a3eda0fcc89715ae0c7c0c781e916c219643aa878f00860a8438a885d06c622348a192430eea140c31e8a6b14be0d1458389c5067607e408c4b0783d22d840c78509015a2d044c4855324823eda1a2ca6b14be07f41a24a6b8e2a063c3c7889715ae0c7c32c82a110ba0d8c1528861240e0d140f48b61036228bc3db8207060a2d745458b070d7a1be21a2c1e916c2063c32c8757112e2b5c3c7834515620c64150885d06c622345358b650e2a450c15287750c7a07cc52f81b1145e3a5418480d1131119660f48b61162a4534517804322822ac40c79031038606c4832865914bd2c560c78af78cf63a8a535c1e916c21ea40c749fb8f522d924e5c4630479225e0c781e90f7a2d821a2c1e916c2063c021801d0016492c32b9141145e0ace0b7875522c50a860c7878f06320d22126c325247907a60c781e9049a1ecc56b424d83d2063c3d781e9107e2ac418c82bf21be2d72110d2070df107a60f48ad70442297c12682b7057e0a82126cb6503d2093456b422196ca07a456b8221056609361268345222a063c3c78861240e1f045ae86b70df10d1613f827d16ba12ac4a442b385aa0acc517424d831e07a439287c916822b5c5b2870f0f1e0934122827d1292129424c8b15165a43d48cb82eba2a223ea159c2b705a20754545424d831e07a439287c916822d9456b831f0e1e1e3c1268b1505d60d1487382b285d72d940f48ad7063e1c3c0c7878f10ba217c44688af24a243d428482b3856e0afc4e282ad156109365a08b6515ae0c7c0c7878f09162cb4282834b112e1dda110c1e915ae2d94371818f0f1e27ec0ba827b04421a3435b86c116ba2c5424584a5165a09344a4422183d22b5c4fd827b16ca0c7c0c7878f05d62624110855306962d0442e888d24a214244e2811b24b50886175898903d22b5c13d822116ba2d9418f8725031e1e3c02182b3056e0d1442e888d24a2140c3e08111168214244e242eb83d22b5c13d822116ba2d9418f870f031e1e3c16b834510be22bc39e84e10f822d02159c40307e6010c07b80f30a8a29aa110cb6503d22b5c18f8725031e1e3c02186f10df21f2447a85530a8a469c1a282b705ae03dc4c441e9844207a452f422196ca1c3c0c7878f00861ca419789fb0f86080c5ae81f303de1adc141863d04d21be4474888d0eea1dcc1958503249107a65b283290e1e1c940c7878f00861f1c3e18b4116ba1adc0f489fb05061be4474888d0eee140c2848505138a2cb41988091023107a61058220831f1014005801307f6006c0f4808701ea2d840c78b650f2a1e443c98ad716ba2d04394828f047617ec25584a7093a124452f8a8b0e16252457b8b1500f22cb41db869d00ba15f45ac86550c7e3d3a0c7c1e901ea063c11081e9010e082c0c7c83f056607a407a8b61010e2b5c3cf8b5d031e08ec103830c856707a407a8b61010e10141f982b315620bac5b289cb15ae1e7c5ae8281031e08ec52f82070c763ff24e5c2eb16ca07a440f808685d707a407a8b61010e1e543c88ad716ba17ec1059126856703d45b0883f1c062d943ca8ad6854348ac55841e99d3e496451781e9039a3abc92c8a2f03d20734021926b02b227ec1508ab1249648bc89e82b3055a2d8456b8255062e1a6c4e282d704f608f44c4805700d2252404091d085433a2c14e927083d33a2c92c8a2f008607a415b82a115ae))) (q (ReplayFast.packedGroup 6 0x18648888ed71d82274c751887325962a5c01492d093a7444476b8153033e180c30c813b077e10341bc835d039a471c0068a6302d238a48978feb1d9e08ac3b78b391d9a38f42a380ef0992030c51782ef1a06334c3d08d1490e7180c76b92d51c51054e30c81530275019643787f300c9209e93287ec82a71034735857b02a63d2476a41538af6103446888d7102a21b43f79027008e00f4063815300be38a405189d28c3304ec1e386188bcf028c076854708c64a8457584b9002a179c1dc461995a219e40e18e8484571cbc301840d06f2149c25e8b07215e233c1c592cc82774444206813b0c32209c1158575071e21c443989510fde011c2ba840d1fa238d406a8eae8457209c30c813b045644447778e2f1d523a1430292d4904f209c30c840d0aea0e3c438895125b1209e5fe81cd06ba186409d822b1c5e3a1492086051db603bc41386670a96105c9358eed026a1c944b890f3019210a472181091dc5209e1158ed08c3307240e18e7b03864444745840d104e15d41c7887112a2070c0db813b1c3e39fc30c8e8101de4a1230cc40d0e5e035c30c5285a4d61c9496692d2a4d70d742a58135082e0c4495d83370a96105c964813511120462413c1c304563a1209dd2d72222103409d88270aea0e3c43889511fa23a2c302912a9fa318941ee86050e6239ea435c55110d5209e1158bfd25ae4444777813b1d523a143028731005225c496580db1db64b3c721413ba5ae2ff4115840d06ba073407582311fa20c2c392829b02763a142ba926b071d04ee0148605251615a40b78021027601ec0da8445250a209a96bc1c903864b5c73d52db8a96105c27e52d7881a08ac5fe81c31d0a15d41c7887112a206dc07582311fa21c9496692d69d5b15ec2ba8e709cdb10f433e4bfd845618541c4840d20be0e3c438895117fa4b6270ece3d019238a25fecead25b60d742068615071208ac82f838f10e225441ba9111038e2ff473b8e1d018e03bc736872f0c3318643104ead881a18541c4822b20be0e3c43889512222465c31283dd0c063ab476b86671de93ab63988ea30cce3ab296dc40d0c2a0e24115905f071e21c44a8837522220d740758bfd25b31894301860525af39fc969c6671d112ff60e38e771cd601146028bfd087a199c6118e750f424b363018620801f0084007807aa513151c95450f3881a0de4301862712e22344063886d251243ca8dac60325a908ae33c822b259a08ac735857b24a2198476a422b84562b460e18e7e8457067c888840d236a19846d08da51dae4afc7148ed515a249042b48ecd0a8e4b54751835d039a08ac07783e5041a04d4964800d03be0cec137818725a64b5475189710c4e03244678e3d110a3d3c322c6451d9d4b5639880d512e14b4e39292a9094a128c2ff51b5833e028c95f91b4a5a338f476692cf809a4a82966c1c71cd54b0e06a8046a38f07348e351b5a2223b5c20691b510e2254431387250e624b0a8dac029201a46d4222823114163a8c71e92cb8e62033c4b852c9a59204e2963cf5d11c5444633b92c72222070c33d8e7ea593022409a52c78cf64b12888c40d258e15d41c7887112a2199488886030c0a3a22963c6770cf63b42962c3c71da14b0e7518ff3839a3fca54bc0db152d4b0623f84310a354afe3028e7e93ff11844ff52bd89ee13f422280c721094aee26480e909f93df620b85331ef946d6206838f23d615a48da4ef9808e15a477c4b3981924a9459c4fd7819e3f5a95cc6032221466e071919aa56f151c23184faa543028c23192a0a56b035c959c72f12e148d62129234a5630e1c0a08026a55f132406252ad8da61692955d1950a554aa607784faa54f0a1c13747098e1212da952c4292469025e04b884a914b35fc4529082a547128c09c5083897e111c06684e8a0eb41fc83a85af21054a860768074a53f028c94ec0eb046201da94dc73701a613aa94cc97502654a5e04188bca52b1eb459252938cb208f4948c6d709f54a3e0be81a6a51b0cbc1b6528b88160e3c8948628a513111480652878c062c1a942c86d20194a0e3018427108d4a063e38370a4ff0ccc10d445788ae013c7a9527d948622828dac445236949ee3018626a4f31e04391527782da008403d527580f600840b75273917623144775271860605b2935c87124cb25441ee526386620bf41b552618952128c27b423982b20a241818238a4b7085410c86a10d6216740b6525981ca030a928c60315a10fa625f80d307d1493628b87c882e306640b851a1909e1f4a8cdc4c9018142fe1e383c3217d1d767c384f90eba2b027c3c4fd233613ea7bdc4c91f0d239e47391a101ae3db26cac1651ef500360068d94a43303ec90c80f6a497103406892432493442c0235243897e03442754ff3846203ac7e8c35d062918be20f862f0c753c467e880db01ae3c427e8cfd101aa3c5a7eccfd901b63fca842c0470faa0e323ffc40d019e0a748428046811f35fc3ff808ea48335fc3ea8b28a47b15e409e8b2c9e333fc406b8f189bdf107c6f752358982211a7d1c4bd0c0e3e8a919c031213508ae0ce822aa45f0fbc915c4010c754896008802502cd08ae1158168a433013406251f787d60fe431d51f18db645fa8f6c6ef012209ba8f3c2872475474620f875f01de2222322c4290c89471e1188168952f072454b458587ae) (q (ReplayFast.packedGroup 6 0x146a919c37b250541968b59064a44316dc7c151a9805646a28cdc4152335486e3398040a3db121c1da51e58e5e492a886c0d7221a2ca2811d27102d5403e329833d0f0d401e36990230b490cee803900e83ef0cec0fb51c7867647b28e1c1ff051e4a326d7cdaf008d46ee100928ea3530f4c2338aaaa3370f4c90d5197806a1582841c4d321053c2e3a98f0aa30b1214259512fa29603b478690e7256d3f4e2368fd2a257002401a8b750735444621691e4966b41e40048b34a1e7028c58a50e98822490a862c1830ac6170a831c0811486470a5f4c7c30be21c2a114c27700ba08a25f3c6e50ab249ca5f2d063038a40225ddc0cf01aa386216ccbbb05b22fa45f282bb17cd2fa616682c117d1430e014823102dd430638a82a49e1b03b40518f0ca15f1d7c954509fa20220ea3ffc6390b49000620681bf008e1ffc3f2800121f246a2841c04d055649624e4c413039227222b0c5610b8141ce015846707ae0e7282fc71d0ec9415e01481cd033e08c482b46418c8221ea5acc599083a2d6282bc07b00423eda1c6c13f00f90196032838ca0870a2c949447d87f214c423e90e89b5f36bc3f4502f805a106c1cd4f5380a63d4a4d2c41f13492b5e0188ad68b1b10741eb858d072d409e46e8cc0a0330f0c2bc85af032617849195017809a49625b0c031084e2d827d5cfab11ad179e20785e696a71e345a99232922b1cbc96643a98b5e0f140c985770bc20ea23f0c3c50062064c3f08914a00b0a0c0ca50039dee3be27ebc1c703863ffa7b9ca15029a28c24aac57712a93aa609e909e9ce707240e39010900b1304065829d027a181c0dc880512b138c671881c5037e3ffa718d011037640fa70fc1c11c3d37ae86583c12181378635281429b5f21b41c84d059a0a31ec2e98d06978b03247c243df87be400c0df9016913b227406780db1e092e366f881bb1bd52cc66f08de304dd190646e864095e705342ec847a934b1d7c95d4955838e180c4aa48b98eae4aea42cc74b24411f8e17480c28d471a8c8dd43e583b608321f0d19707c10e3e5e38b8d0a0e2f12170c0c501f105060758231061502de1188029204d02ce05980b700020f9c0da40499fae3dca020cd251cba34940208eab071e3eb420680491c62490406a8edd008e1f9443a8ea90cce3cfc77892331d9102860ce800c8093269469280411d560e3c20680291d52028476e80db008e1fb43f287e910b243e4436838d088a15440518a0b1c8a3a1c8d4829d00922cc403c80fd043a04dc1a082e081433aa469280411d560e3c2068379082e199c7788e870c0e028472280cf008e1f943f492a510da3b941c684451fa50286076854b09923dec57988b925b501066928e5d1a4a0e3c76980411dba49044358e30808334947d6838f134a0734769835d1b5e36b42e4840d01de19ec20b854b0cce49ac77983e51de2028471880410192391481784c90fc62c9427c8ee50ede128c67140a181de0d740e6823102820c2c0cb80a0965b41cc0614b21860601e24d2c38f1f5a1724692840d071239cc82f8193165a04f474343e1a00a410c0dd9018871f34941f08d25071e397243ecbab1826174c60a47e3821214fc09a438f934a3494718835d008a06dc7d6840d06f23b4c0208edd1afe023c4348e4501c2154409a81091dca3a1c7d186671de101062a583e5014e152c1f280950cce3bc41ae80ef24d6172433d81af1e7e3b2401892330b5e21dc43e87db0fc60e3c020818d0bb208345908c34a083130c960419d833a065c137502f820e0aa48cd5027871e0e342b4844524e902861ae80eb0a9604d41f28337014126966928e5d1a4a3b4c43583e19d5606fc74343df83760714820408f9afe21bc88487f3088e023c025908301fa269403040b987be0f8405c800103693eb67d68673204e3b427e9c4c301da3f4a813c66d1f593f462068fbb81b649247d8c73313c52c5629e8b149f5b34947d68eea923b14e4215891c9f5b19e47544a838a662a0a435c0eb10d53e9682b81bb205d3be63af841f0c753aa66928ed29d0b1d7c3174141839a10341c48141238e031c77c4e81867e1462692cd251d021e3443889511d0a3e946928e811d523a1609d81c31d0a070c3c6886910ea21c44a885750276103496692331f5a19ec7dd872f1e7e3ec20a8c19302a13aa659c813b1d0b199c7dc4e818276396c33c8d249c8708549534141805208c48e38fb700420504899807a9c6b22343bb4e1f853a461400080b29a4b04ec72a4bfd8786430a439c3c710e52ce6301912a89ab13542034a03863e280a517c3cf0771274e756925093931cc493d488582ee18661418d2482a70114606413b82760f1c0a9861922223bba439c3c32189054e33c81528fab103459487d51391186609d83c70c31191608492c08c3319140a986790c3222143f6895110e5221620680471652031c06d8ea91c5e21ae1ae886a90e7191439781530cce19e430c840d24f63bb2322c8730276054c33c864490e704ec1e3813b02a63cfc33c83c31d8d19161e38eda845710a411545e78e5e49ea0efcafb02d9054e0a992c50275054e3308ed502760f1c7688a2f02760f0c30181530c320efc888840d1dae3b044e98625119e22140ef8ea310e62a5c01485e71d99077e0cf835d039a08342f281df169a1912517c56913a704ec1e1860302a6) (ReplayFast.packedGroup 6 0x176c2eb8c891926329c63f81b10716411a1c6c7790ad2172464d8cb10b4229dc32e86a283cf15a42b18ba10cb20a2c09683550242049c1b48c8507de0304104838d0a42080c051823d0ece410c34c869f0d361a743bc84af1c86326c65881e70ce61a8c648c0d511391a8e7558575212603447c1438d8ac60d542b4828b19221a6c1c686a29923125c642843b040604842b18ba1024e0fbc060836906aa15a45318127024204b45d0828b014608f43b390430d32390c09f914702d600b464c4c85824e158c1b4812106aa04b42b485c9174219641458bbf0412080c531800d017a3244051823d0ece410c34c869f0d361a7472191470ef2321424b8c99196b199c1e785be993317241ed85bd0f0e32642ec8ea3196732cc5d38bb505922e8a659c51d14fe312c16f82c71929326664c8d11187635241638ea299333264650c51d172e2f345fa82c91d4d326675182df25b1321621f81e7095d1de62ed85d7259d079e0b98cb103ce16f43c387790bb23264650879d09c243223bccd4f1ab635ac6b684df0f2643220f3c5c90b7e121431e864b0a061de46b58d1b1a5635b466f870f05be079a3bcc5d9193232846428ca30f3a1de2658cba90bb23022648c0a3192132be63d8c9a9923158c1048a6304060da41aa812d0b920a2c11e87670d321a748fb8e43228e193433e91db0b7d015611e869f00a9321e2b48563001600744c4c20902d521f62de83da8ac71964873856307e6485c034840309fe0a2c8f8818f246e082c034887d0146262243ec9910bb225822b1c28b22fe1a7434c921700d2439c91b91f10b922e8410a8de31c860d94199832f0ac621f464385c10cba0f82643ccaf190e35046168d891b16363416387911d5d321e65885d319222ebc6438cb3196a1c4c16381790c7e079a658cd431b2232c46178d211b1e1c4c163863f02ee079a657d0ef1d5e32bc2e785cb259532be96985d919721e4465d4c7b98f617342ed85d7196d31ee63d85d10baa32c263dccaf0bba362243ec28b0b9206aa2b1c28b0b9206ac90b806900ce0cc405e8355051645fc34e90e7246e47c42e4865910fa170c2e0838300da082432e8563105e0ec41ce8fa71a0e31ec2ee8cda90fb0d541048d0510fa49d47ce8eab0c5e252293acbcd0b962f2a6f1c28b22fe1a7490b806900ce01b4873923723e22e841318de302f6060c10492d707c23414104927510fb4b642e585d910f94b666888bcd0596333293ac0a30b9246fc33892751d554b5e0518671237d4b4661a85cf176546765f78bf50f2e2fe2877d0ef05920b7c5d385d917e943be87782c7176a176461d50ef9a8e173c64a4fd985be0b1c6a24b2d965a02f271aca77197b30c45f882c91791060e0c18cbc9bc7082c01280191bc6080c0c54de38706098c2e485bf0cca33f605191be99d713942708b12997b06244174ba1865a0a2c5d091bf06d619ec72a4c7d8e6e3a8a547d0050d6e378a43ecbb118fa0b7c65c485b997a343c42d887d186a30943608283239e2a3c37c485b85be33f467590ef239e216c45a4d0f9a1e011461b4cbd89f6174c65e8c3b008a344265eccbd182a30f46138bdf239e0ca471a888a997b0b7c6898cbd0c7e3f6264bcc9725a217542e98c091a3635b46a78d5b19be35ac27083290c7e1b048ce52d1a5a2177468692d3808a30d2968cc07008a337264bd2cf192e2ec40228c7c992f17446428c99175232846518c73192e0ca431f84df0d6e467616f919ca59f31fc965c04517654b2610486770cca47fc03e52c5a00a378e8f186f49bb7376c6f192bb83921cdc5e74c219bb6036c6ec4ba181464aea5cbcb971742306c2858c2a974314242838c20972f2e645cb850517414aee145832d047a1a6c15752b9978e2f3c26e8bc2a56f125c1dc8484a5530a2c0544c9f9b2a47c2417c06d193d05ee0bf817a83cf0c840d881e7054a213c41752a78ca607c24f1c72f13c5023e204808ea54b42f43845293852a17f410081ac82f705ec013528f81e23a126d7c57b1b5d3e8e1bc84091f45447e88f81e49f57104c7d592b8819b0f1c692408f819a023a870c3f121c14a2e27983010ed54a162bd857721654a0e2a791daa4eb3f547cec5771f3949c675d92710aee4254939d04b053a3e3a938d0111eee0a747ff526d9f4e3f8a89fc69b227d49ae142926c8acb1a6c35485a489ab00940a186af0d52159426a4fe5811214540894fa7a4d63e9c2bc8fe4a4d715d42bb8f9e8ac7060c2b18142a4cb176c92fc14d1ce1471e1318255034945b6198836c8c8b14f42678644a28b0f4c8de5029809603248a291ea9b5f071c6d74fb388c23eca2c2c3ef070240a42c24d03a322230a67cc28924bd272e0be91c6869b0a344e54349869a090c1a44c558f5e403a49ac273126a444a61ccbb70baa30e2625cc4b19e631342858d02989733e4625850518a933e6283850919f13f4e20d8fd2a0cb45b48324daf881a36ba785c41f1e15358e13e8d62922b103c48a523586f648d2452c4091149498e08e926297d30a4c5f442298d9208a2860c3252181444620b91108bbf17242ef48798c0e21e456b502795ae16bc813887aa4b30f4c56651ed8c961462519c3c10081282e21591ed087d117622e85908a47124c29149bd899200ac23689bd1466048c50552518056028c2338a0aa493141c753524387de)))) (q (q (ReplayFast.packedGroup 6 0x13ec49486a9098e457c27c464d95161dac3268eaf0146125c4a4851d172e434495d90d68c9b2a2c32686a59516028c24b89490a3a2e5c7b7919c8c9b028c24b89490ac714745cb8ea689a3098c67e44578ba62eb21abc6db051608f42e480a30abe46fc13185c10b8619741ab410f895e158c0f381570db6082c2e4828b0ce2043c2af92c906af0f2c2ce410f8ac6079c36d84af06ca1ef43d9867b0ce219941b483570f1e0a2c10482030756082c2e48ba1042a043c2ce83db0d4a3d748a38e42821f125c14586db047a24c432c84fb00ce0854751810f14ee308426880c2821f1b6c11e80570712043c27d82150c5a115c0618ddb09a1115e36d823d042a044c22b8ddb0b3518b627d8057151632cc5cb85d310b6343c3898bf2821f13ec3868b2d1292043c5cb885b196512be1b2856303ce1b6c498828b047a05945d0820304120eac1058659042a18b43b684af0c9a33f43c787bd192d193621c85c904ce0cc41aa8357151619344a484fb153e48c44944439887217442ee8bb08c9b2d045558c85073112be1b2828b03ce1b6c11e856302ca055c2e486590abe257425782630b82170c38c865d0c9a26e41db44af8ac619642e4836503ce1bb414586db047a019c0b28157041612ba316c3650ac6079c36d8931051608f4033816502ae2e8410182090756082c2e486590c5a1bb42af895d140e12be721855f014612bc8df92c90ce229ac4dcc9b90b39281e13183310666470438c495d8312170c1d984ae8c5b18b419987b319f910e65d485d3180d0d962b181e70db60a2c11e806702ca2e841d5820b0b92196410a812d0f8e46fc551826704c60ccc1b284a9087118b6316895d008a338a4aec5d10bba32ea316cc39181910e6249895d0c5a157c2c48c4f087219f421980368c5b18b42ce495d95560e644ae83eb07de281a316c62d0c6219742e08a7f07ee313e1da803694ff110c46fc7230d650d963e3812d237e0ccc131826705161b6c11e80670ac605942e48ba1042a12a42498365256236541fe83ff13e61c8c2d0c38107f718c42ce43658b920fec46f83b71631079e5d08563040608241d5820b03ce196410a8a6314fe01b4034816b027e329c65583650952172465790c50b4210cc24983b686cb082465a836517e2011466543658f2e172438a8365175e2f6c60882830ba61aec37c8c2d11d21684446863d22b10d96104836515463abc54582c7189e02b4723436586d20d943de84fb184132d667d8045184532ae68580451865329e37583331c8529fe1048563041600345d082030756079c145823d0ece1a6c64d8a7f195e02a40968355024e0da405e90431932329c65a8cab0c961e1a65acc911d5d32ae3cb879d1b25329e65585dd1ab1326e09092a894ff0a2c11e869d0d361a643b382090ac6082c0068a631742080c0f385c9042a02a42548355024e0da485e8497017a410c09f914702d600b464c8cb507b629fc2de878699332fc45e48bdb197a06c473d4a7f8a3a3a8c53f8fd91895321e09380a8977f1e74868471980ce4ac441783830b851a8e1d880368757080c1d54187865e1bb40c38e4287572e843bc8209075633340228bf487570a2c5d081e70ef2082435186db047a019c2e48659075628dc5e68ced14722efc254871919fe137c61a8c8702423226596810e990f2f345458c51015a38fa61ac33106aa2a2c4a44bbf94722f341058c7f146e0a2c36d823d0b922e8466f85d51a1a1bb42af818316ea390c32e833106aa1674545895d12910eae3bc83ab036201145ef4aeb98122ecc2ea8c3487571de410583ab008a30244c4c03d17650eae1458ba10ac6079c3bc82090d461b6c11e80670b92196402289931322327c1d584a90e3226245a08aeb1d460b2461d87bd0ed52bae33d876b18760b2473d498987b6028c24b86730cf646fc3b58aa3066618ce6508c3a872718cc1c9843b08411c6627d8aeb0f7a24a4318871b0d52456a1d5c991075639ec1648c3b0f7a24a4318876b0d52131c38c914f0b391a8e3518d068ef30a2c093806901511a8e0228c2e873f1a641c6c0a30479079e10585690ac617241c686a3005a0f2c0f390c51311079e0f386590ad2158c351802d073e2efc1048778977f01a407d477983ce19642b485630d4600b41cf8ba1177e0fbc00680c312920fac1f884151682172493a8779237e1ef48778ea28ef3080c19983570caa19f2351c20903ce158c351802925511a8e1c684a90ac615a40b5813f071a079c6438ba10d462a8c8df826706660cbc3bc806913ad321633e83eb07e21952079c0fb255e03ca3bcc56914c60034958816b077e196410a80bd0ef232149488c988ef30efc2e485a1092e197464480498a3a01040248fe1189607243bc4c898a3a2e5c7538041217641246448f8c993317246428aeb21c22b0427c841f0caa105c33e4c859292321493a4c89853a4672642cc8521de06fc3b586731f5d3216751867300823aac3bcc1c3207d1a8e1c683bf03ce2e8432c821506ca1bb434c89310ce21ef427d8c2124ea43bc7008d251d550e360f38c870ad2158c2e48ba10cb20a2c10a85210412298c00680a900da01a411b816b256204fc65786ed218a16843268e43076e124c1988569195e1bb410480bd071a2b041018209071a13e420b86a319621de42ec804518e51de60228cde8d47) (q (ReplayFast.packedGroup 6 0x146c0c2820b07e20124087865907a200dc13181890842195410487b321fe298c1c9c4fb0725108611b810f009230d457b84971742257402a8c0902aa0fbc1f5851b077e196421083d907a63b8c5cb927f06d23072210c3ef092e0fac28d84af07ae10843b3897d81463952210c4fb0cda1082257cee3172e49fc1b48e5487a30f4401a8ca7172e3b8a1d5c97d17990616145917f0d32061410483aa830b0cbc0c28e4287572e8461a8af70cb2439c145917f0d6a485c05191f1041608dc256895d0092043c5df867707550156145806700a9067634f823c82ab3244104828b02aa067432c91f114e630d44ae8049046e0efc0878ba11f5a12ba648c20b04060824145815522fe1ad4873923723e2067461a895d009208dc0878ba10cb219dc2548bbf89f62a8c24b80a3237e0ccc2b18e35175232cc6438bbf17de32261648bc6990f30ec5e78be1189f052c53b4bbf8a3a2e5c65084dd177d2e8e3cb8c3e92d31e44615490b92d605d44b1415582aa06740518ba100ce30d40f342eb8cee0f6a0aacba3033a028c11b849709520bac3788145186a2574024810f17421964627890b190e0f64751820312d220bc0aa813f12fa329c5cb851d037e0724336905a990f06740518c8703f630d44ae8049021e2e841d54c878cb2043c0248c35028a0bac5d0823712ba06740518ba3189e242c24b84a90de225a44178155027e25f46538563172e14740df9058989f08140cf83aa9747082c5d1820914c530767d68fe297470a2c0b1819d014608dc61a895d0092043c5d085f30755242e4b1897f12161aec0c3861902ee263a4becba3178629ac5dc490b92d6258c535897e85d7067461a895d009208dc5d086590952125c05184ad182a0bac653890b0d8230ec4be87bd237d25f66138c1d187a14144be8bf4921730d40248237095a12a46138497183a0bac6538c3d0a0a2e845fa80a312ba242c4bec3310ac614747b7490b80922e8461a8237095a2fd41758ca7187a12a46138497183a141432c8c150146015c8df878f2292242c5298b8509ba1ef461d42eb80922e8461a8237095a2fd432c8c15092e30742548c270146019c02b8263237e1e3c0f38b9d010a225c283889f1222452461e87ad18761b0426e8f74833b30d40248237021e2e8432c828b042a485c11e8767028a1a6435a86d10db612a4054835502420da424b90bd033a05cc104897d187230ec5ce8c1d179a30bc6138bf50c3e1c4c44b82c909ba0bac39f4c398c322e9c5da8ba3175a0b243ce8eae92fb303c60a8bab182e1e74547496992fa26444b08a6b12d130d64ae8bfb824e49724aecba112ba019c0348c3892bb0a2c054828b047a1b6c34c9217174208541aa8121024e0674104800c83373d6c92090ba809308dc0878ba10516085406382090092066c4ae9217047a326c6278f190d321b6c1aa819d001925765fd819b8092043c4ae812d0146031c821889c8093082406382371742066c2f986771546003461a8c4f0146031c1048ba1033608dc2f986771546003461a8c4f0b0e19b41df91bf06662bdc24b8048990b033c7b34c4f8952410a006ca8b017a003490b4c358cf23a8c06d80cf1c7d301e1f683fd09f1066e0638237174219641458215033e33e490b917f09521a6427d8c3503352f16051889d9922227406b8bc497f7031c5d0806718712bde254823694ef05d430c4a6b82ea401414186bb17f508de08782371cb626e633c8e54846f0a2c11b838c8c5f19e475143df976a00f460542378d321a7436b86d10db618bc4dc820900d208dc105810f1742301c535909d07be2bdc55143df9ce22a2c7c480d114ee0f7c5ff4a6b8d321a7436b86d10db618bc4dc820900d208dc1058ba10cee19b45518a8b014625245354c078d321a7436b86d10db618bc4dc806900ce2e846038c399516302609081e6980f1a6434e86d70da21b6c31789b9046e043c5d080690cb201b41ce82090416301c0518948980f0d5c61c8bff180e19b41ef49b98416080c104810f174219641458215242e321c64d852114c6003405e80a9025a0d541b490bd228e26e464c8c0906ae30e45ff84af0cda1a92604ceaf15722ffc6048eab0c3e00f45da4c098ce63a8a55ccc0318121e7460549b9992226e42dc8f3d01ae42724dccea30cf2199c2df462f851626e436d86590dae082c104810f174201a411b8f7b0c5e13ec0968a6b12ba19e455c4a6b94d60f845ff4c39997a0e2c5d44c079ce63aea5ffc03d17452ea65e18bed0592305a55ccab91d452a7e28591d294ef2ea4602814b178129ae1f08bc0940f30343c88c089373321c821812d015125767b880cf1fa924c67c780cf2129216e49882c917ea2f4442d8ba692632e8c5dc8bcd10b705d454747198e322a4c75547198e661cc485a46a5837e0724826464d97fe302c26e8c028c5b0ecc53f43ab9ee23ed47ea829d075513468f19004898f42fc85644afa12a412c93983ab837e2ef2087c5c9021e0d963e18afa86af302c5f582c91781079e1988c88821f082c5d0865905160eac101820903ce1b6c11e893106ca12bc0878aa315160d5c26384d10c62197405191bf12920ccc31684970d4a158a316ca8b12923abc24b851d172e18b482e90d11f2e000486c44d18cb2079c36d893106ca12bc08784c715460a2c11e8ba104121344653864c898f) (ReplayFast.packedGroup 6 0x1ecc5ed4357851601240068263027e0daa05ec28b00920034131836b017a04fe368838c817b04fc1458049001a098c1b58127024204b41b68659017a08de0518766817b10ec05e83ab09f61de42b18bb5175613743d984971716147476c413f85160124006826306d61b6c1c6410f949e14b2006c13f0b920d9409f800d17f6015411b810f0662329c0248659051618cc39c83af07e60fb41ab8c9f06d213ec1d581430ef2158c5da8bab1716137476c4357851619645d08ca7021e099c11b800d00aa2fec09f863300921ce41d783f307da0fbc1f8843906ae0ec435180bc86af0a2c32c8ba1194e043c1338237001a01545fd813f0c66012439c83af07e60fb41f783f10872058c1ab84a907250d5e1ab8e8c8873172410a83bf087610e436d8c9f1632157c316418f9316063c01347c592f225ec01343af8c6604fc0068bfb046e043c13380490cb208541b484fb075e0eac3bc8563176a2eac3ce84dd1dc225d472b45638bb230c42b18c108ef3305461d856389ba3a521d8c3b125a230ba1d8c3b1175e172c5d843b18ba6176461643af801a2fec319865900920da427d813f0b92015411b810f0662099c6538ba10516058c3bc83b10f8a216c01b83af0ac62e8c65985d317e630dc1648bca90b70a2c36d91f102ca196410a8c9f25620ff41ff849714fd1f164c8898d12c1191e1fa921c87631b6c10a8b190abe2dd41c183b1075a191c64f840314fd1de614586db23e20594024813f0b9200345fd82370cb20e6421c902d241e2dd239cc5c9226118ce02487670f7a216a09fc13f0f7a012409f885b0ecd04fe0068bfb046e043c1988ca71742196414587c502c62ef45dc813f033517be2848c0483372fc45cd8c33182230bc611850915d6066a09fcbb9177a00345fd8237021e0cc46538ba10cb20c5c09f919d17b61de44b48c268843303c3ce8c14827f196411b800d17f62ee409f83178d721b1460a413f8cb22e840248ca7021e0c5c1988237001a2fec3e28bbd027e0a2c0b18bbf177210842f783710c6605640d3866903b918ce32c86330e722bdc6028b9c95ef19646048bed15ee305a604cc0517ea30ec12684dd2555301637a819b11d22fdc446924e8e7330f460c8bf9187e1bd426e871311d622bc39c861503b118ce32c84fb0c662e5c24b8b8b02ea30142848c3d18322fe437086f50506137410988e9049603fc7b64c058cb22e545ce8b9309ba1bd41c588f111d622fc52991cf0892015c3499217028a16025c5cbb70a122e2a2f7c049021e0d6474f44218516303c6138c2918561b1437a842111d22e5c44684972236300c31f8c250bde00f45d645ef82b217bc0d34af7982a2bdc5d54bdb987e18cc614819b18752ee65de828b001a2fec11b810f0662099c6538049042a1b4411e885b12ea2ee25dfcbd5171e2f445f18be117b62f6436285090f26493c0cd890d17be226c44b849917ad2ef6024836895ef084c370817505060a84474888d0496493c07f8f628f8b00345fd8237021e0cc409f8ca700922e843e28e8d06d219645d486c515ee13ec2698bbf09ba3dfc6028bbd053a40d2602c1bf20692efe5fb8c3f0c662f3c0cd81b1187640dc24c851c83371e5c0cd485b81460dc23e2c0491d1a00345fd823717420a2c65e86db047a028c14591f102be08dc0068bfb021e0cc4653804906e2216c3e28bb98e0a126428e8b971fe9216e0248371028a19645d08237001a2fec5d4813f15d6216a5d1cbf518760b245e6485b95ee216c61d8a771769216e3c7885a95ef2f445f082c917712bae35d86c11875257614191ac919317f40d347798f3a1e4c61e463398522e7c2848c3e89a72fbc6448c28895f10ec05e443988722baa21dc43b0bb6374221dcc2f0bba2eba006c10f06622e840068401087500360878331174200341f7843b8ef20302006c779021e0cc40248ba101820fdc0068369136910866138bef1856066e37a88c9229102f66588c04801b2e840878331018202f41458a8b047a1b6c368865900a6134c1338215242e32fc264876722ca08dc65383bf092e003431d81b701520cc409683590ac62e5c76c819b0e6630ec5d18c288757309c61185d9175900365d0810f06620a2c545823d0db6012474981d907b206b40064237809208dc1b4c12d250108de063810f066201245d08659046e0dc41b48a8b12921ef427d439f873e137c2708d74873f35c42728d8486d34aa411bc049014608da069c0d301b33a3479980cb1efd034e75180d901a63c0a11bc0c7208605820cbce2b01aa3a920b0c161030b3a3406a8f3282c3036c7464155994a1394656414387d60fbc28f410f85160124087413f80920a2c197810f86d60e7c72140498406055411b849715ee2e8461a895d00aa3024024810f0286098c09f9217014646fc33b83ef07d6146c21d8665095d04fe0a1826302e605541f78237092e2bdc1f58ba1186a257402a8c090a36061425683ed07e60124087828b028a04fc0cb9147105e009c210823d0ece05841b486b51ace30e4319414382aa0fbc11b849715ee0fac5d08c3512ba0154604851b030a12b41f683f30092043c32c8ca7172e158c104820b028605141d581bf1d05050e145921722fe20bc34e814288430a2c41780a887a304841988112830b080c0aa83ef046e125c57b83eb174230d44ae80551812))) (q (ReplayFast.packedGroup 6 0x11401e864c80cb12b4006806506ba0a2c054823105f60be425481f300aa00dc1df80411caa0f641e9926c83e70194006835d033b012472b4197801a0d7414580a9046201247d040658952012401b800d00ca3f140cb8199851602a41188f9a832f003417c82f705f640ec0b0417f8aee41b2032c4a9009200dc006809501463a4c1b08e9f077e0bdc17c82fb043a0f641e9817f1d2a01540cb8f3720de111c204804500c9065e1b08e9f05f20bec397819720da3cd42238045182d065e2ba8e8e82ff0584840907f20d615d46848d070f3a33ea0b1d081038640d202ac39f00a9058695c816302c234020b1c4e509c2339a0aac16302aa138426e8baa82c732a465684df176905560aa8bac82c3137c677413f880a484a05ec40307fa009a024c049025a24e2024c00d05f20bec14584fb00de02a4251835d05f20bec02492db1d2501261fb8a471d2500de0248ca7001a0bec17b82f9006e04b41ae812106a2058c72186ef1bee04fc5cb4037801a0bdc14580a900de019c1188235251e00dc0b08049194e003417d82f7245e08542498443017a378472140bd8f8e48bc8fb80bc82c300dc00682e305f60bdc917828b0152405c037928f04620124653817f23ee37847218331069e058c749841909a902f613383311dee065c20c863a806f058405e8036832f148c2aa4037832e0124006828b0152058417d82f702fe05ec41782e3245e01bc11a8067194e47dc10a819904ce0cbc1a98037083218ec77b844309260e520cccdf91c85065e024800d051602a41188161034a0bec17b817f02f620bc171806f046a019c65382150b920d940cb85c9245e47dc133835303320cbc01b41998b9248bc32d84190c76158477b8caf092e110a01bc6830c1200dc32a8723076616ec7ca4197851623b41b94161801a0bdc0248ca705f648bc8fb82f9069e19b41058e4306ca1bbc3768ddf195e0ec425489ad022e04fc6ee40ff80da02a2024c00d009219cc1ae8e548093003417d82f705f20b8c14580bd06ca066402482631d2619bc05183728093098c06c80a9032e048491780c106c23a148fb863b01fe1824305860d092e07cc8f787870a360f3c2df81610092034406b8efa80934ae4024805482c33b640b08b968333003417d82f7017a0a2c13180d900de02a425180ff032f106474941858f3a3a7a0bfc3f3080a18ea0bdc3ed07fe18ea0b1d1f7028648ac28f40ffa3ee03fa0b0ced9027f011462540ff8c7610fc30491ee81b304b43e38372817b19ac74940559862304426e8c228093015405e84dd184e2fbc5ec8049184902f65f68c1508422f5460981b10b96418202acbe1186e2fdc61d80498362172c81c400d851619645d08049001a098c1b5836d025a049c05e817d030218cc0519217047a48fc0cc81590da2036464c805511da4ae46618e8d09a62ea45d184dd0b9630da02ac04905160034131836b025a049c05e8633014648fc90b815902ba036407f8055027e05840b1863b20c9058e1f983ed02f5058620283ff02f504fe4b2896702f503fe5d0804905160034131836b025a048409380bd0c66028c06c823d0d3e196427d818102fe0db4060916507ee4adc1de87b3033a41f206cc65909f6058205ec28b00920034131836b046e0a2c024800d04c60dac09f828b00920034131836b024e04b432c84fb017a0db43c78ba101fe061406c8d3f1a92325426f819681b302f4272828b00920034131836b024e04845d081630156028c06c4185809202f41108184854f02ac88a42a186460a9a0c2c21305160124006826306da1e3c1b58121025a05cc0c28d87195a319c19180a305061b84145823d0db636141a288e9049602146bd803d092e35720cbc38d12b9061605e80ff00920a2c006826306d6028c024828b001a098c1b58127025a196427d84df032d058e7bf8a8b030903fe05e828b00920034131836d0f1e0dac090812d1742196407f8d731aee34e46318ca9015a0a841638cef02c635d41a288e9111a09343d98d7885431e3c3d98d79049a244c88a40ff85160124006826306d6049c096865909f602f45d080ff1a6208861658e8c81ff02f41458049001a098c1b6878f06d6049c0908ba10cb2138407f8c611a6e0c8c05682cb0e26230c7c288571516241411e86b506ad03fe05e84e105160124006826306da1e3c1b581211742196435b80ff05060a842ec85d307260d5c1108900872719641458aa9154e34cc69a86db030608f2150c6b709c21e3c09082a111d223ac44688af06ae31643d98d3b06d31424195924e86af0b2c4fd40ff9886323419180ad05961c4c68189fa817b0a2c024800d04c60db43c7836b024e04840968ba10cb202f41ab836901fe2fb45ca8c0f182a2eac35b82a111d2223412687b3183103fe1458049001a098c1b58127025a0da41ab80bd06da04840b98ba10f6603fa0cdca4f0a5503fe3928aeb0f1e03fc5c88bf917de2fd419585ee81ff1c9457586590516084c38983931732309c6158bad06461b8414182a111d247cc1b1888d04961ddc07f8b97222a134c0b1819b033a0e842d98c25075a00f4601419d972e140c1458485014606721c9c4dd07262e7461e8509255609321c9c4dd0e4a2bac37a838d91e622dc297436986ae02f41458049001a098c1b58127024204b41b68ba10cb21ef45fb8c1715d6) (q (ReplayFast.packedGroup 6 0x7a448b867f0d0a10bc32a42438e4627ca033c12d051600dc3e3806702be088610585f506e6098c0d341f5899e405a0cec6731ca9060e5b485a480cf019c022819c80cf1f1c096828b03d2003417c8067174a060c2548bd2830704b424f800d05f22f540b88bdf05f62f8435b82a311d622bc52988f1233e23a48a885dd05061b841718bd10e26084c3e380370db60adc1458183032a0514054849300ae2f5c22088e1089e155c1c483c30b4a23dc30a8b8f0e76090c3c88be283070bec17c8be102e605dc6538bdd17c61bb43c88e43069e3a7a033c19d02e2003417c82e305f60adc0338c3b17ea2ecc19081b122d205d41224067833a003417d82e305f205c424f8221030612a415b806703ea00f44748c0b17d60d8c8b441838442003417d82f9025a067414582e3006e0adc5da8963174e25845db81b10f221dd431e863f176217945ba81830151088600682fb05f2067414582e30f8e0adc6538493048605cc2548221176a2e9c19081b122d20916429883303c908863708283007a2fac5c98c0104260c840d88085223d019e1108bf7182e302c61f81b115d6019c1514221940e1adc3c88bf90546380c8b4419d801a0be417b819d17fe12a45e041e9865e080c1b9419d801a0bdc17d819d190212a401e8ce0833b05c400682f7033a31fc0b8800d05ee12a401e8cde833b003417b82e3033a31c401e84a91989067612286c109ca1f1c00682f705c60adc1458713049206746418791044244d447d8363111a07a20cec2b70926090c63b8c41010a02b4191819c84931c4c10986e10d82139400682f7056e0a0c12483230542214442b9207120a0d5c3c882a3054a329c2498173108602142548cd6854b003417b84a919c50a8e14185dd0df5092624f800d05ee0bec15b82a504920a8a152c7c7001a0bdc1458243007a12a462342a3895200f467142498e261e441249134848b127c0b8800d05ee0b8c17d82b718ea33b466382830e260a946788791054609140689114848b091442842a5893e003417182f7198e084c0b88ced0dc21f1c15b828b194e124c121817319ca312419182a1010a4682151c49f001a0b8c17b8cc702e233b435b82fb06ae09264808245a40e07d2110cc7104423102121c333025a14543c483d1210602a20fac28309521be437e86bb0d6e17746a841f383620c8415241e9a22a4524055850307a1065e2d18a5f073105c601b86db17d10556199878880ab0ccc3d88372806f0154252805500de0034145819700aa18ac0378049006e003417b82f905c60bec15b828b02aa02a424f84a3091a04841a8836102e207a40fa81f31d2646f4216924283eb0be436e8503172e1e243558e93100611ba0f4c38f178e2f245e78bc1179a1e742eb810f22f105c60b884e1008a31346648cf3015a0c8c3898085033b0a84080c855102204020b8c171008a34020b8c19d01a205c20cec243033a0c8c19583271a5a352469e8d451a9634645c38ca7030e23a40be8d4723e632541d285b2833b09241218c6918da317462d8c65170e175c19088e918ae47cc0c381f518d505c610a817118d231b46298c5d18b631940ce8851222a230c1518c6f0e1a06c43c3865318ad06762eb920711362e1c8bc82450506149c622912321d60e946354171842a05c46968d491a7a351404285070206203c903889b170e447414183a5192a43ac6a3417182ba33dc6c08d7d1aaa175c0b8885110aa481c4088b8722f20914293810282e30a8488a82a30e1a360c0d887870ca6347a0aec0850a0e05720b1c507015a0c8c042815d8206203c406889b109e11dc34782a082ab012474a406da326131a033c8e906c64302032cfdf01ae3c4a02ac055025a0a2c054815500aa0194036839d001a08c40968525006e0be4171828b00ce3f0c2a7837306622a2c0ae4067801a08c4033803705f20b8c1af834f165a05767248e511cba398471b81c723c9055602a812d033903fe47586fa80ab003417c82f705f601540b0817105c603fc6848ce91996341c67d8bc90f3a1b041ab852f116e240a07fc00d05f20bdc17d805502c205c403282e3056e0a2c10a80ff19b22f046628cd519c2337c38986c50f3a1cf448088fb240e0d8c37a895d0542172c6398c4719ba0cc487540ff801a0be417b82fb00aa05840b8806500920b8c145815502c60e2c0ae835d01fe3f7a0aec04902ba41aa0c0c38d22f1058e0b08ce719de331c676879d0d7e45e49038bc312020d5a0aec065072e105474941558b9217342eb85db1a1a31fc0c0820b226101560b88065006e003417b82f905c60bec0b18055008a19340ae839d03d20e2c18b8155041612ba0aac04500aa3aec30f8154862f01140f4838b073a0d920aac3170416080c643815483d3305c5f68c150842175c0f4924722f10d9675d8353838640ca0aec06d001a0be417d816300ca00dc1458197008a458c326815d058f00f40aa419786ba02a20b1c049006e058c0a281c71f49058e0248037032e058a07fc0ff073908de47888eb117e294c2c086930891088638982a123220d5a0f9d0370386421a0b8c365093212ac0248037001a0bdc17c82fb0e0a05c411880a303e60cc4199834f22c614740b08c4b20f907ce14589b906e505c600682f700ca1b4425586e900920be417d828b042a02a48bb835d06a205c474a816102aa) (ReplayFast.packedGroup 6 0x417a31ccafb1a4e09dc364838923aa1fdc58685b122320b3415c8d6f19c634bc365890f129a328c31c814d1ac90e7e0408085171212646ab41fb95f6349c374832f05260eac0d786a10d3a1b3c3668d5303f6328c0ff817d06e609bc0d390bd00fe05141c48b8883f735946a98d6f065e349c0c6814d12da39c40b481fb251a0dcc17e839f25123034272805f1ea925b62e791711ad125a614c84ab035e357c3d08d6e927313cc49c496181061d224aec20703b124e63dd920c923300e46514913a34e215a481c083071123ee05d8337039521be34285c90df5216e363822490af0c6c1a54853a2d234ba102c28f040a0db241bc33104120db2419c20b194520be3668be89057130c27e481188be13ea06ed25501ba202442a480f8dce094444f9122901b18cc78247f38c660372081c0ad02051ec613b92668ef3017c02d892e8eeb18cc789475d8dca1d720cdc19b0df11d760bc80368e931af441b47418102290a39dd1412396026239cc28705ee0db204dc09b0019009e86285c3070e009a388d0b5250a407a315c4dd20e9182631586088d6312c448c84b68d4f0fdc8ef469f83a6400a349c45f251118ce0648e37018e18cc34f86928d4704ec746469f8d3e391471c813b1c762bbc1fb919a8c831dbc21485af0c822b5a34fc6731c711a4e02b8e1c8d0f3e1c3ae845310b119661e180408c9b1bbc37683b48c67035c0648e3e8b2316448d9445995821164525914e8c5b017c2d5462b8c5633443c88cce8c571e643ca8d108c133454669879f1a2517be59080748b7b18140de862488eb39340ce84748b67157c0e9817a88eb0e0472884750081167e1e18ac68ac71d043a689f28ac3129c5634475870239441c184748abf1d243ad89f28ab712f43978f248aaf471c556452b8dae08f2291c04b097e111c6bf886910de43e43f9910912d9135638d89c089a7098c12a81ac898f05e431f88d8895f01a490b445b81164ada081c3231186040c408885488af0c6c86f444f882a0e5a226c6bf0e22156c34b44438986491221dc44516b910e63d8878688431c4c150440585fa0dba201c59507ae1482027c04f005203c4118845b00f50fce21684cb080d0fc61e98ae287bf19ac7e143d1806a16f41dc43bd87823492050c41507aa0e6a028c05101410ece108831d21fa0e4a1d7c6bb153e250437c43ad84fe1aec64e91dd0b610eae149870a873f08c40149276872b1aec22088ba87271b0c1688224871f0a34368807d246d0e2611491dd23a90d5e2668518869f0c7c3cd80990eee22343fa432b8d0e1a3c2264317860e46e2163c2f923cd0a96285832b153e493c130c89f122101560068291013e015212fc6d124710926368828d22ed086603482f90da23e4a10bc2052445072e17a905483571b042d5883d0fba224c482844d0d1e1cf20ccc3c31f59061620681bb247905c612f8253035a496a033cd9700ce36843398171028a071c5c641719b42094c33d825d0ce6019c0db825f04c206146f881bf1d5605c45984185833236840c28067036e19cc33d81711ba6070c03341999b4219cc33c8067036e085c10a81990356082c18681c3039237b20d5c6b10d42086410a816702d200b42ce419980ce070c6f2417186ba05c20c2c6ad0d4219cc33d876282e31ab43508217042a0c3418580ef0ec105962e7925e80cf36840cc8171030a0f4c6cb86791b52019c35381650c06104c016841510060e642b48625119e21d456b8a0b1b3906666cb86731b5906166cb86730cf2061470b8ebb030f0f1c02041859b2e19e46d481650c062b6c6cd41719b2e19cc6d6825f1b2e19e412981ab00ce1a9c350867b0e1619cc358859f02ca05c46d48c7b1672366a0b8c25f1b2e19e412981ab0ce61a84358859f0cf61c2c03386a707a632bc6d4416580ce36c20b1c5af15f905862e88b5e82af10bc8cd40679b2e199c6d040498a2e0cfc04887890d56121201bc3270102092a006c00d006e0a2c08780a90462012472a91a90ce619e41ba4049801a0bdc17c828b021e02a4037804900ce0bec7e28161033206ec7d4410f8146043c2468497001a00dc91f836106ba0124033817105f20bec0b18e95058e055a0aece030df5043e0878037014648fc14591af001a0d84090835d0092019c0b882f705f20b8c17d82b702c605745d68bb3030a2ed20aec145247e05740b28e9f062e108474a86c10e5e137460d8c2717de1b9c04282830f22084c1918c2b194e05cc4218619105609240e5818705490c5e6148c3b17ee305c60f87970dc20a0c0428897187e228465381731485058e1ae82f705f20bec022815d82c23a52087c037014648fc006836102420d74033817105ee0be417182fb056e128c087831702ba011463c8c7702c631020aece9f069e0a0c02283570bba0e2462980ad02b90e26389879d0d6e313437d8e0305410d5e6238cd902c6335a1a7c04519fe33d40b18c5082bb340467b815d18a50c5e74f8317007a323c649879d19290c5e6948d2b0f3a34b2087c10f02cb2e7c5ce81851731043e087815795723a7a087c3df1312055c08781851835055e0c28156821f1adc01e8bad0f3a141c08786f482bb0c8c0ae4157984e2eb42ee8c02827f0e141c083ed09fa11ba05ec16502ae1b6c10a8d95027e02f412142a5978e2fbc0d88bd88493309422b8c26848b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x291e1c083831402282c5b585dd1495282e1c38381004a00448be86cd0b4527061c1866d070e19742df8163141627045ad8a470412081c31b8add140225b45b785db0f422bf42538b46948f19b40f38383070e19742df8a0b13822d6c339838102f6291c4878b6b0bae292e1ed8afc948f28d41c08025002205ac7184a0b8ce6281e1c090ac938319cc32e89c093f70f6c4f649b18b962c024bcc02500222bec48cc5c502cd1a8612986a10e15079e33681630702246470581e70cba38320f3c3810706381437586e904da1bb41fe83f5004616bc5b58b730f221e643b78b6f15ba38241ae82e90602079c4d8491983a219b40b183ff07da0e1c1c0838300ce19cc32e855f0b7e18ec48c85a30d9a25e4105896d1d7227061c08383138216bc85149c1870242c24b6c96d16dd264651c85d1146925e61c083830ce601b44bc498d870240724bcc1d107fe0fb4033855f0c760e041c385a30d9a1b6c1c1865d0b7e19cc1ed8978931328e451a85d313b125e651089ed160229f457e85d3029239c248cc1d107fe0fb433680670abe18ec32e8673004a0044482917d07060e1c2df891892eb27a43cf8a0492db2dac3cf8adc92d30e94853491987020e0c1ed806d13da2c0457e85d3215924160b1838107061714105889787b601b4439cac716021e7c58242e187fa008c08d82e0909f0e04855481d814601e23d3ca890f362a721efc03f12ad058e1c0881d1fce1e9c0b1881d1ff1058e0b1881d0cda0f7a0b1ce9f02c6225c1c188731f5a0e0c43987a7109e0e1c866865d0b7e2bf42d790ce82c7225c1c188730f4e213c1c386670ce616fc86e816321b5225e1c0838307b61e9c40e86731ff11e9e1c18e9f112e1e9c4398d24912f1e9c74f83831a4a19e45fe40b3853a02ca2f7c3fd0bdd214e4c783a51305213e40e83831fd9213636b816c9083210415d82bf1479210650e82c915c90b0641b8a1d058229e241bc2bb05722852419c9370576249a418c92712ce016450a481d9dae3a7c3d3855107da0fd421f83bf24351e9e1c08ebe8a47032c291476986ba04da3a2d10b09d9148e20485228e0b1b4c2ce4703881a4af2345c97715420b2c572425984b221321cbc41b08be0f2c1cb4639885a152c20b843f0986295a2f7c023017e0bc4062456d89ee01c427e450f9582414a27dc6331081139e20484e689c71ee41d5447980f217bc91b444d8e2e1b2c3d38762884b13d455a436b866204741b5440580ba1ec21cfc28f0416245a195d16f0c590b6e17d87bd050e080c94642b18e3a1da210fc6cd0b390866536879f14d1085e3d48b24840b022419f85150226169c7bd855483ff1aec37d41fb8d6e1e7437c410f865e07fc1b940a98d860524112881d24d1027e13b80590d860b74418409d8cda1daa045c08b171201dc3e189a11231022e045812118be049c60684ab1abe1264252809f1aae354c08788971a4e22645298744811712ac6af80a91a4e08640068c0d0112022c62f851d1aae141c252809d1aa61d9c26f84fb1fdd02a63e1820503f6328c13a80a90956357c14984a506de12646a982b71aae1b242d5883d11261d145c28c0d09ba0c046b7420583f6328c13a84ab1abe0cbc198832d1a3a317c6978175094a12641cf8d531aae225c373927c815312940548275194607ee03b81f98f862682054c07701522fa46b241ab9ce2073c86540a99aa601dc05487c3075502a605485fb194502a602b814d0d920a4c24c80a909561c146ab80891abe275c62f82b7112e08943ee88a08323020c8ea40778d9a35943688d270d9e354c3658d6f0d361bfc0fc8b890322353403b82b705b60b1416e8ce31a5e303419682b1040a317c651839f029a0e220c8c6d11a4e07e45c482770d9e354c02e86ff0e0208443668d650d9635bc0c882d1223220d441e87dd22a2224c21284911abe13743d081aa83f31bfc38086d11a4e1b3c6a986cb1ade12ac24c8d5f1aae101462f88971142469c0fc8d4d04e60c741688969068d07e63678d530da2349c2028c5f0d9635bc37f87010956357c26e84991aae1ad41cf91a300be303444b8899109e2c3444f85070a3a1b9c10886cd1aca07ec0938d1d064e087c0fc825119c605d410b8ca2843f09d410f8ca31d4e085c19544058dfe1c0c3668d650da2349c3678d530d9635bc35a844d08f23534198812115460dcc15b840504ea20ca202c1f90c5a338c2028c0c88f31b3c6a9844d0932355c22086e70d9635bc37f87010956357c26e86d11a4e08443668d650d6a09cc16889690726068c3168eaf19c63034178811b1a5e1c4c645856d1fed113604484991aae1b2c6b784ab1abe137438186d11a4e1ad441e88930e8a2e146068057023602a2195c2e710a6338a03bc6d11a4e08443668d651ade1b0422282931712017413b85ab106a20f43ee915122aa224c482863918be0cc421284911abe1374195873f0c3e338c104883706e6498c94480771e6510965c486c1088a2c246ab84b10dce110404188bd08f22e14292844d084a12f428784e31b9118e63688c9d1a4d064657d8d2704ee08441cf80fd063a18e46a986cf093a122c4328d5f1aae147465186e70a0e1a2c6b782d10f42358c86a88610322210a345c27712da459c7538059181a0c24671814906862184379889b0d1608924b6c2b7059e0ae46068d2f09ea) (ReplayFast.packedGroup 6 0x28b40968039124d2e963cb879d1482085c51e49ef8e2e24a2482c081071120be417820900ee0762417c20907020ff401182f705fa0b9417f80c320d20d44382816307fa0e0400880230cbe4b6c4f783fd25b6058c1c08011004614fc096821b00e613ec4cb89930f22266a382c07702c60ff41c080230e0a20bc75d8ba506ba1a145dc890505ee0b9417f80c30aa20ff496d83810022008c4f7cba713de13ea5d3c99713261e744c3490580ee1c145d2835d07023aec1a981630e0a20bc03b83811d762e945dc835d0d0a019c1fe8387070a008c4b3890505d2030c5d38e0b1f1e216406890b2974f28e41c38383177a287c5d38bb6977b0e1c1c08a3513122a9c8d887de920b28e41fe838125b628f43c8872f148224148594bb986ba0e0417e830102560d4c51c8a3d0f3a28b2482c93112092e9603b83811d7620bc382802500222ed4104820b174e2e940b58fd714722ede4ec85d914612ed61c08fbe97670a4448b4bb18a2a169a5d7c38117561dd627d85470ee92eae008802300e6127c03d482f852606bc382882f05fa0e041d586cf07da0ff427f802305ca030c0088afb00f613ec4cb807702c63aec1049172905f0eac3668afb00ee0e04012801102de20bc590cfd71d7520be57d83ab0d9a0094008816f052606bc51e8a3107561b3c14981af0e0a01dc0b183811d761cbc388928924d91c1603b8163070200940088ebb17562eb410486a513b21c1457d8293105e06bc8be8b99147a1cc4808470587022eb410480770d4a3ae45d58a3913121c145208931870e0e0c590470580ee2eac5d6820907021a944ec816307fa0e1c01187910f2e28f4516928b21ca259c49885d90e0a28c25d6c3811d1d2eae1c38383143e2ad4105867e8d4b425c0e186a5207d2ea65048b0516c6499454c4ba7870e0e04012801106ea16741198166974b0e047f14ba397462e945ab879116a12e963cb879d16fd2e8e5bb8b7b0f262d2a5d0c6d508dd2c0e4d98049159d193e1c383830c9e2c0a5cfc4ab007e24da5cec0ad1f052e6e01c893697333dcc0a4814b15192e5e1d28491159d079e2f985f110e501de1c081e700ee41b43359068972b0f7c5824b9397222dfc3cd8b5097231e843ca8b56971f0ce48c04b8d8f421e8c5bb4b1996322ddc3d18b5095d701e45754b8b85722e2602e8f3896d30e945674b5d96f61e545bb4b25867e2c9259cc16316321e7c3ca90a116f52cc60b18ae515c21e443ce8ae921422b52596c79d15a92c663cf87a11695295e4a9879f126d281e45588eb2281178e0368ac68b871c8c2f185b2878b0cf4793407783ce0e1c1c185c9140e01dc1e286370c622c6452b85c30bb2175c57e8a1f13d92c661c38381004a00441c18b6b16be28e450f8a0502d6052c80445c3878a18c431b8067140e17240f383ff07da0e1c0128011003e0fd41c18a570bb2170c37587170e8e157c8dc816f16322c8632585be96330e045f28a348b8718c431b806702c62c643cc879715de170c5008b4705b610f4323868285b70a3c012801105b605bc8dd45c3870e0e0c37685c30abe2c7612b912496330e1c1c18b73143e2832577c38707062b7450f89e894af18c40338163070e0e0c5ad86ed0b7e170c325855f04ae098c5b3836d0f322b621e2c3830b920e1c0f38a0700ee0f1457785bf0cb6295a57bc38107060f6a577c5c902c60e041c18b6b16de17743ce8afd168e21f621e83da878b01dc50385c903ce058c1c083c516d625b45b78a010f221e741478b73168e245c2a89068878b0e1c1c183c50b7d1c2e1c3838316b6287c4fe43c5870e0e0c50f864b140a28243c88a0c80ef17240f3816307fe0ff41f6838707020094008802307062bec1e285bf143e170c3258b1d0cb605b412b8263035e1c2c31d86cf00ee2bbc1b9836d25120b9417e80c300f62bdc43e84fb12c521f61c185c90702176c43e8b0987b62c1257bc011004601ec1c084fb131521f62e483870706170c2df83810bb621f41c08a7d15da25ec0a684e5203d2bbe57289e915b22ba42ed8793158e129c56a40778b922bec008802502da058c1c08a8b00ee2d8c804814d153101de0b187a10f2a2d5c5b384a70bb601da545ca090f2a28321e2c5c915f61ba40338a07070200940088a91078a18dc318890f0d96157c0b58a351402138c0a48a8b15b90f162e48afb140e2a440b183810022008c1c18b6f15de2dcc3c98b4709561274253894f00f22c6c57e805d078a3d02577ca0716de17240f3838115de2b741d583330d3610e432d906895df2bec54881630702004401187a1168e12ac24e894f00f22c6c575c05d1e612b6e375871713e52ae657085cb15b10e4e1398392956b470c40f8646955b2d8c2e68b04954f28e42e58a3093630ffc1fa839f051e07a432a41619362058457c49b18b9a26c2545c2cd202129fe02e8f2094bf174c2ea8b00940f281c32d81e714af0e048344a4796022c143c88b0a940f079c4c849c1843229324c8c381070641c42d79066920b264451e8a3914421e7421e8a2c83cf19b433989c10c62241452389c10c6a19b432e81e71416281a527c9751411281e31a867307060e1c2df8a071312293c0df8381070642442d79098949f0e041c190450b5e413a523c9c10c6218d433983830cda0e1c32e85bf0702293c5238eb8949f058c2e2820b12d9)) (q (ReplayFast.packedGroup 6 0x29e22b2c3bf0d4a01dc1c08385070616a41d285ff159e1594459421f82c601dc50383810e321c943528387004a00441c28383043e2b8437087910d6e1e7475d8ae915aa1cbc44b85c9109e408c4ba81e70b261794141918715ba2a840bb83a5159e01242498b8d9366418c49b484f833e213c2a88fc4912f058c03b83810e4a1a9475d872f15c21e7456a879115d2281c859893115ba174c2d785d1149e42dc5638897087a1a1210fc38102c601dc38c8387155a087c0b1807707021c645568afb004a0044811816f040e45d2556c025002217c42fd9022840b08141c0816300ee3aec3978eb494ff4094397901e940f0e041c190a90e5e42923efc20708f317ec0d443ad924e00fc5104205861601dc1c08025002211e4102876b060e0c2450383ad0f571f7c0b743ad80ee1dac1848307056e058c1c08b21147228543d18799145a290487687ab13461b5451283ad15d6249a503c205061601dc3b58309004a0c1c15b847902c60e040088167200e281c012801102ce2352503ca39142a2764518827f0f321af45cc85d91482089488b883b1422467c934420588f20c2c352816307fa008c5c68b7716a21e645bf8b95049e281c53f8bb5039a2ab407b80fb1ed6255c06290a10cce081253fcb8d16a204a453f4a07828a2ddc1c3838302b2056c2be8a9916c625b435e85cb0ab2281c2c0424f82c62ddc03b83810d4a2e345a88a3d049e2f341b2889787020e0c0cf8667112d2f360b186a5070e0e0c2be896d00ee0e04747819f1d7239b42e88872849f05140b18b770f322dfc13f86a500ee0e1c1c0802500220e14504816b02ce1b6c2ce91870b92179455f896d063221040bb8195049e2f2e4308342979342844e84b9580ee0e045ca8bc3964228f25d6c387070205240a58a9916c61b6c2d24b959716081c5d64b8b82c62e345a88aad12ae2bae0948474905f0e040fe864f0ca6403c340882f0cfd2ab601c8a088a030c0c257850114ff039c5044501860613ae10381dc88f30c2c275850110a611e4181923688f3214c54c8aad08f226824b4c05d074a3d0223cc0770bee2d8c1c0801100461b3c591896912ae29fc23c805d1e8e15dc3808f4492d30e1c1c083830e0212b424c8a1f160a2cec5b785cd12d12ab654c80770bee2d8c1c08a09029a407c556816307fa0e041fa84ab16a2126429390211f3e046c28d4aad94fe12845ca4a7f92ae0e040088023164611e453f45f7870e0e042fb485380ee0e1c1c0885312f31b34469c5f10b39229e5a884ab1729214e012801110a605b41c38381070617ec4d0857d040e1b3c5b788a7095a12645828aad12d22cea453cb2315320e04008802315d6255a429cafb060605649008a090bf22e52280c02500221404429816f047605aa429c5f112f117de36685a48a0313ac51e807711a913ae185807707020094008876b0d961d8438e83070612214c2fb816f09d614045908a308a030c1c184802500221b2c2fb816f070214045908a148a030c1c184802500221b2c2fb816f056e0e0413986c7114e235450c81eb13b22e6480f8fff044a103c30288350c4e0d8c46991152212140246ac3811641229e1c08eba8bef0e1c1c0859d0b4a17dc91244eb8d9601dc3b0871706161dac1848a41004a0e0400884ea90a71b2c03b8761004a1dac184871702c60e04008879b148213ae75d81eb22fa3f5a185c6a500ee058c4bb8b8b1786264c18587a10f36265c4cd86cb0e2e1d82185cbc313262e2c03b816307020e0c4c3830b12de2bec253849112f613ac4cb8ebb0bd61cbc42990a489d70c2c4b78bc31326261c25580230022127403a825f04922bec03b8381004a0c144b38365033e45f2185c9871786264c5c586a512ee01dc1ff83ed070200441c283f5004608741398bc9123601cc5e589970ed61b2c15b846f0ec21eac4bf88490e3a266c364805d0b620c2c4b98f471e863bfc41a81b7081e12fc1b184eb2182229c30288d4979708745e1899317161a944bb807702c60e1c1c083850e4a1e5438c899b061e3aec8c3872f0d9e3d0c02e897e97932f0c255899297872e2c352897700ee058c1fe8381004a004400c802304fe1e7c3d18799132e261c4cd876b0f56445c87687171d76279c15b86d50dae25ac05f818f00f625bc18d838108260d0c71d8eb51c4a218425f86f3034644325c5c6a512ee058c1fe838707020e140118bc31716264c3d18799130e266c37590ed0e2e019c05f885913e62a1c36b897312de0ae47504b8b8d4a25dc5e1807702c60e1c1c286e91716261c3cd899b178f019c42c844c97171a944bb8bc30d961ba41c3838100220e1401184ef095601d44bf891b0a86381c42c89f304be1c744b78b8b12e52f0e0b183fd07da13f44cb84ff0f3e12744c94bc181022efe02e873a827f0ff4367813e977b36fc42c4bb9893a01d2426c02500221b4c4264bb7829e11ea5d2c2fb221d26360cf922481cf00e44ab40e581ca039c1b7923b065a4862417c43d0aca17fa382c0ad1c6d1a96352870513722eb2352c6a500ee20bc10481d9004a1c142f880110bf64572352c705105e17ec2f885f900ee0e04012801122fa2e941c78bad0cf21a944ec8b9913192e961ae8ba513b200f4510482f870220bc1ae8e8e974b0e041b2482f905e1c1403b816307022eb4105866106aa1a9451c89d9174a) (q (ReplayFast.packedGroup 6 0xe1c1c1857d168e172c0bc85ef042e199c32f906c842f01dc1fe83810046085c5928339018a2abc93886791d1d17be1c383830afa2d1c2e582730df623a447591f3161a454c0d1863d145a081c34045938b262d5c3cc8b4a8b271e8c3cd8b7a889727e43d18a0483bf02bc003830b00ee058c0ef84f30d96112c2b2844d134215c64fc879b141915963748007070e0e142aec06710b1112e0ef86cb0616001c27981470ad202bc03b81630702112c3568de70ec60c245cc444b8d961ba41c38381070a21644f9844d0e3a1e9c0a6901105722abc224c79b1585077e0a38569015e112454c82730d8e112c58281df14122ea40a685db0bd62dbc0bb85590b0223040cac8230329077e0ef80068897001c1fe83ed0942129c27b4449828e02bc003830b00ee058c1fe83ed07021e842248ebb0c3e1874398855d172213dc544844b0b92173c2ed893109422bf22aec381028e129c01e8a7d029a399a225c6bf07020ddc1c1814d203640441c980f101d220ec7908f77117e012c02385810fca15743e54449828e1afc05781630f42001c26b830b00ee0e0475d872703be27844fc821109e212444f889f50dce1104224888b112a23843ee85710725077e1fe83ed13421b3c11f84f6828f02bc003830b0d4a01dc0b1838707020044011838303be051c1d385f716c62a344fe87a1168615f427884a709222d6c2558b1715f22cbc4a5807912d10e9e1c08a4f074e2d8c3cf8b5e874f17d41ba41df870e0e0427981df255a08de5a187a316bd077e1c383850dd217dc5a1879b178e2d9a0a3c0af02c6051c5b1879f0f422d7c5a184a7007a2be20a3c6a500ee058c1c08375016300f40f340af8d4a01dc0b18387070202bc05885a506ea1b4c0f385f5007a27a2058c0af000e135c18586a502c60e1c1c2838315b2019c0588ae509e613d456a8acb0d8a051c4f4857d03d62b745708ab90f2e2ba4375911710b229341d3817914f24504474823723e6053c46c8a1d0c7a081c8e38216828f1a9456c80b115ca01dc1c08ebb00ce02bc003830b070e0e140a3830903be21645cc8de8828f1a94185800701622b9427a8acb0d8a13cc56a80af09ae0e9c53c814d08962b842ec814688970e0405786a501622b94185800709e62b541d38a79029a404403b86cb0ec61c7455081db05810e9e352807702c61b5c91b876315c21c5c1d1c79715d102c603b83811d7602bc003830b0d4a058c1c186bf0e621c9c30f8a1d07462b8437087910f3a2ba456a84f115960e9c4f4882f0bb20a0c5268175016240446fe8571029a29e425789370df623a44758037072a2c0a1d3c0af00ee089a1d1c6a500ee0e0475d861f143a058c39880af000e0c2c1d187df13d10e8e0588381202248dc0a68a7881630e0475d80ef112e3e7a057c30b004a02bc00880b120460adc3528ad9000e01dc1fe83ed07023aec0ef8a7902de1b1c18481cd043e2b84119caad13421a14367905283bf0c1c1818ae50c3e2872058c6a5015e2b640a2800709ae0c2c03b8163070202c457286bf1d761cc430f8a1d03be2b843ce8ad509e22b2c10f815913d2176484a823315ba17b45638237054508ce2d485ff087a3a8a10fcad9028a0e1c0128011070629e40b6918d0afa20ec56e88bf0b9608162ac858083bf02c4057800707fa0fb4012801103be13dc367834d134205b20efc3810706058c35280b115ca01dc75d87312122001c1858011004613c456581df15f612ac53c893700f22e220efc5eb0bf22b745cb8ac6816302bc00384d706161a9427984f515aa2b2c3528ad9028a009400880b1040a2b8448781de840b1b14352807702c61e5c574871712621d8c56e86d70b9629e40a3c237228102c63528ad90d8a051403b81630b9202c4570879715d208dc38b91410ec61b5c53c40b18b922b643628145004a00440f585eb02da2b7412f855900ae1604448844a815f001c18586a500ee058c1c38381015e02c427986d30ec62b542ce871715d21e5c2f88ae081631a94572807702c60e1c1c0838507063aec398872d212237fc05885c90b26079c2fa85f10bca27a45708add0f221e741418177074a2ba456a8acf230e01242498b8d154102c657283811d761cc41fe83ed070e44cc27b85431d4502be0a2800706161a9403b816307fa0fb41c38381056e02bc1848303039a056c5728a7913d21b0c13a8225161a23ac058859d22661a1436684f7087a2b841518ac68163079c55682a315c102be185800701d21a9403b8163070e0e0450e80af15ca02c4119815f0b3a27a42e4814507023aec55685e50e5a2b844428adc81632b940b1802500220c340b385c515c21e445c78ae8815f0e1c1c091b1060e26341b2400786161a9403b8381004a0044102800715ca1dac1838309015e1eac0b340af8d4a001c57280770ed60c2446a8a1c800f1a9403b81630702087c003837515b21c443978eba800f0e040b18077043e29fc38c86a5000e17dc56c85fb13d205340a5884e800f0e040b18077043e29fc50387190d4a0e1c1bb838315c21e4475d8ae90e5e15942be85fd0bea2b745638ad9074a0e8c1d3861f0c2e18745678a1d00920c0c17885ef136629e45508f8b028e02bc05880068acb1a940b18ae10f3a2b543c88ae900ee0e043928ebb12ea225c56c81e70bca159456e48978c3e0534427ca1d0606) (ReplayFast.packedGroup 6 0x30c1c080110c3a2ba4550879715aa13bc03a8219060a08c45908a1c84332b541c08219190a0e0409189b3015a38ea10cc3811f0602b410c89b28c3b085436b8adb0046031c1fe80c3070200443cc8593158613bc15e80750c2e12bc10c89d48c2f085436b8adb07020c141188b211481159600380c70022008c2b285f780f6118c1d145ef8dd61c5c2c0c06713e50e8e00380c70022008c03d86d50d4a01dc0b1876117561c5c2c983a315a9159600386a500ee0e041c2830b14f209e435e84eb0ed60adc8a088eb161a18b45d08aca89d7058c352800700ce0e042758ae90f2e2b542778acb00be151c78944eb8e2e1bac06383fd07da0e1c1c08385004621644f986d5159613e402f90ed1e7202fc1618a8715410c2e0b1838707020e143cc830b0daa11bc27785930dd61c5c03389fe8617001c03b838106161dac27583030a1f019400380c707fa008c1a980c30a033d3c2d344eb800e0e0427d807707023d1c3b58007018e0ff401180c305520bcc79580651e9e070c87f8a4086a70e0427d430b800e031c1fe83ed070213e418583531e720b3c15e8f13153a29d429b85a686a7031c1fe838100460c0c87680bf150e0d4c2578a7500be2aa2257c2bd17390d4e4d5805f13750c2e1c3838504660c0c375855c86072c9c02f8a9c84670e1c1c083851b822ef2102c007018e1a940b18387070200441c2802315c202c410284ef163e032454a807b059e017c6e08dbf060503260b180070d4a2b8405884ef163e031c03b83fd070e0e041c28023042a093c0618abb057a08cc064895300b63704181c8591e71032636b8215070e0e041c28f9310b2373c0648dc08467031c0088023046601d2127c6d70e3a0bbc3b142338162031c1fe83810046030c55d82bd042e3e0c05689cd0433048c7e642178702085a102c163000e1a9457080b1018e01dc1c083850ed6081436a846f1756085e1828231042d081603b876b000e031c1ff83ed07020fd475d81f30e3a21240788305147213ec1a99057164103c60638011004601ec07841f3963e01dc3b58007018e0e04012801100461d844f386d716be2a5403d805f01e20bcc0b78a39028f053c79040f18702031c1fe8023018613ea058c0c707fa0fb41c080110046164c5a586eb0e2e019c4f986d50dae13e403d8b1f152a137c057c05f1e85001e352807702c60e1c0128011070a0c2c00380af01e2051c11981f3016213cc2c986eb0e2e019c42c89f3125221340b7819f03b102c60a2802500222c642788205149e02c40b642058b920e1c1c185f50afa25b410288c111561f744758219152a0e4c5bb42198f3e450454c4205840a1e7c5918b630ab21aec2c0420596be2ddc35f820483e708cc0a380f1028a02bc003830b0d4a01dc0b1838707020c0c2ce869b0da62c6475d824f152a2ddc5ae82730e621c9c1c98931201e20d441d896d04320d8c8cf84af149e056c51c81f315763dac19c80e9056912be1c0838324d221f452f424f80ee0e040b181470d4a0c0c1c3859d0da602bc34d86b501e205143cf8799049e2dfc0ad8931201e293c4b682190ba629da181c233028e03c4057800706161a940b1838707020094008838302da05bc50f83030f3e13ac4b684af16c513ae3d183870706287c1c084f3046e2d1c257c2070b9641b2181c23301e20094008816f02da0c2c03b830306122572181c387070603c40088233004a05b450f814716d62d7c2ac8a950d8e05bc0a280af00ee058c58c8b77040e0e4c342883b087a22fc0b08580847f0e1c1c08ffc846701dc0b181470616001c0578227047e2c620a3c0f1000e0c2c03b816307da0e1c1c0802500221ba40a3823300ce3aec8be83a702da1b44181834d089a214c28787311d450e9e1c3838112f10c0e1818163061600940788233002245f40a3893910a601dc1c08ebb0e62001c27880670dd20fb41c386d10a1e3a8a181c02501e208cc008917d028e02bc003830b00ee058c1c08b9110a61b2c181816d15f6097c07689b91f7d0c0e1c3838111a508ce078800707fa0fb41c081eb047626840ef86cf040e13dc2a38fbe828f051c18580f100ee0e1c1c080250022408c3668aad0b39051e078814703be07342b28007061601dc1fe83ed0465077e0128011123205ba0a3c30b01e22ab457d40f1800e0c2c0a381df246e03c412441df828e02bc003830b00ee058c1c081df0f3e089c2808bc2844f058c27983070605077e0a380af000e0c2c03b8163044e077c27983038dae47f42c9422787020c0c10bcb211471077e0b180770d4a2ddc0578147000e0c2c2578a5703be00e44ba41df87023aec5bb818d23ea0e9c076861f1f7e081c51c4147800e0c2c352807702c60e040a381df042e3aec2f78b77152a187c3988a39044e40440a684eb149d089e1c080ef044e25d40a68f9e8bdf077c0a38569042e0c2c0038163015e2c6427886df0d4a01dc1c383850f3e1e6454c8b7f230e2afc15c85ef061a089c5c545ef870240440a6814f141213ac51e421782c602bc0ef830b000e13cc2c986eb09ea051c03b8387070a019c42c82170f462a542f7814d029e112c2758a388bdf164c1f6838120220ae47cf8abb21c62a1a10bc06702c6164c375871713e61ad488b8a891696297410b89f9029a176453b4217a22e297403386eb0e2e27cc35a80770702)))) (q (q (ReplayFast.packedGroup 6 0x13ea064c0b100ca001c0638011004607ca058c065000e031c352807702c60ff41c080230162093c06180c90ed60c1427d861704622c840788a1d0f3628b2078c011004612ac5dc40c98162019436882150dd2001c06383fd07da0e1c00883850046216412f834d00ea12ac27c40b180ca02bc00380c702c60ff41f680c901e22e4410280b081e3058c05780c900ca08ec5458afb0bf22dfc3cd88a6816301dc1c08163015e032475d83ff07fa019437482150da227cc391800705ae2e4454982ab0161032603286e9042a1b444f980af000e031c352807702c60ffc1fe83ed07020fd45748ae50f262b54058849d1d76212427f8731152502be0328007018e1a9403b816307fa0fb41c38381070a008c1c180f101922b9405786d115f6461c0618aa101622b5427e84e1140e3e2c05685f90bd626cc5638add00922da2057c065000e031c0088023015e07ce937807a815f1a9407880c914f22b940328007018e01dc0b1838707020e1410b8719061e461c3678acb09ca02ba078c0650d9617ba064c065000e031c03b83fd07da0e040088023019203c425284ff00f607cc00380c700220324011806501e2129403d83ed07fa13fc1c08a991646017c7a184df16a21c441a940f181e2001c0638065019200440118073042e01dc1c081f383e63aea10bc3fd07da13f4102c49d09fd07ce00382d70702143c54940f1800e031c0648011004601cc35283ed0702255c54c8059059e3ce4789830f0b4e3d3c44483528193019400380c700ee058c1fe83ed070e0e04008838500461b4457d9187018602c427e823b0bd617e407884fb00ea122c064814792ae2c1401f8a0881e3001c06383fd07da13f4032807702c60e041c184a50932032459d8b23160a2d445b783a509be4292064c7a1140e2cac57a83a5168d02c60328007018e004401184ab093a01d430e4065800e031c352807702c60ff41c08023040a019406181f30432085c55d821306320af40588b1916ee3aec498872f12da1b9430e805701ba02b44e6833f2142145489081190ca6295c03f89c104fa05e489c40b18432001c032821715760af40f98023018e0ff40618163070202c40a390ed139a02b46e68adb01921b5c0784217843207cc10f821706160854119c6d715b5087e10c81630f3e07cc0118007018e0ff403280c3040a1a9403b8b19126225b410f85cb16c608fc5d7421f840a0e0475c421983e6008c00380c707fa019406182050d4a01dc0b1838707020e0c5708aa10dc2084c10c8ae50d163aec49886b70e4e1cbc3ce896d15aa1f2c4d98b31067e012428a863d0ca62b3c3c489c10d3605e42ce8ad91572156446c90a72172231423988ba84331a9457081f3040a019c56d86d30dae2b642b285d90b962bba10bc007018e004401182190bed07ce0118007018e0ff403280c30d4a058c1c081f315c22ba43c88ae5042e087c1d184fa843f1a940f9821714f22b840b18ae90f222b942c98007018e004401184ef00f613aa10bc1630d4a07cc5708ae90f222b9410c86ac83e7058c35285930046001c06383fd00ca030c10283810dbe07cc3cc8ac300ce085c10f84af13aa14c42a38110843f0e1c1c0838510b246c43768e0b16ce172c5b94217842e0e8c18542178046001c06383fd00ca030c1c0821909f507ce0b186df0d4a164c0118007018e0ff403280c300ee0e0455d82bd00ce051c06480f1042e13ea078c0c707020e1407886d5175611ba064c007018e0e1c1c08011070a008c06484ef10b22a5403d8b1f00be37020a3c007018e01dc1c0801100461dac06484ef152a01ec58f805f1e71019600380c70d4a01dc0b183810022008c0328593028e1b7c38e824f235601ec1858b1f152a017c16781f304663ce20a3c1630d4a01942c98007018e01dc1c0801100462b84574879115ca1c7412791ab14f201ec56586bd09d6017c3b589e7056e0bcc10f8ad9028e28722c9c59311b501963528163070e0e148c385a70e5a019458c8ae1165a2b92032c007018e01dc1fe83ed07020044011824f0daa01ec27c876b09f63d3c032472d800e031c3888b8e840b001c06386a502c608143968ae115ca1e443ce8ae915aa1c445c78007018e1a943968163040a2b94570879d15aa1e44574871100ee0e0475d872f0e4e1cc41fe83ed0f9626cc59886610fbe1f7427f47df870241aa3eec007018e1a94102872d15ca058c570879115d201dc1c08ebb0e621c9c397879d15aa1c443e589b31662192c56e838300922b3c24d87dd10e60e9450347dd88c618723e5caa1015a0a8442a88090fe51eae24f89368e5b001c0638163040a2c6436f8711175e001c0638163040a2c6436f87110d4a01dc30e82350e5a0c4411887ab21422c6430e8381018e3a3c33c897d025e39523d5c66103ad1cb600380c702c6081458c86df0e221cb44ef90a08eeb1984749472d87021cb43cf8abb095e2732396c381157e12bc4e84235870e0e145438235230d1c461fe802301862ec405f46df96ba1e7c3cc8b7e840b172400380c700ee058c1fe8381004608142b282150dae093c0618adb04321ab43ba85928d5b1a940b182150dae2b6c574879715aa008c00380c707fa01dc12780c30c3b0e043ba421980ee093c00386a502c60e0410c876b060a08c430b8b210f32287210cc2150dae2b6c01180c707fa) (q (ReplayFast.packedGroup 6 0xaf410bc9f9042e0bc45a18235846a093a10bc5f915ea085c252803f128d0bc62b489f9004a004457d893102da2a240b28b46857b0c6c0b187a1000e0e1c1c185c5047617ec432857d16862a243678b47042209cc58986e502f20e2c57a84ad05e2251a044c06500de0d0400383870706129c04481b705aa093c0bd849d057a08ec2fd857d09560c3c30f8eab061a0ce41c58deb164e14e42d3433994a226dc57e8a7d12761b940bc8273029e02041d9430f962e29844e38b5b151a252c18d86e502f2084413982f1a232020487e42bd80ca01bc24e8089036e093c2538007057a17242f582f115f227f4255830b807e252a178c6bf0c3e0bc41c5830a85e327b452882f115f90c2e52a89f116360bc613d8175029615642bf42bd80ca02240db806f049e05ec16a84a70682001c1f6838309562bec24e82bd0c3e3aac18682f1071642fc59391bd0b4d0bc616a8b0b13da294453e893104f602a42e78afc857b2c5c4e3894b13fa2a3404081490711093e2e285f114150226032806f000e009400880190046129c044896712f608d40c7838b093a25fa044c08908e908d631a83a6815f271c1c589ba8113019403784a7025202bc044892700762882057c4a714a200ec495408980ca01bc2538129011226dc01d891e8113019403784a7025202244ad803b161502262538129000e124404480af04260afc11a894300762bc211ac4a7070608d449d824f0aa242fa127c5fb007a248a11ac0850dce0c6c13e834310c22174421875d02ea00ec111c38707062bf42be89ec815f2a9401d893281130bc47b5406f82c61e7c4c9806f15761b7c19c87211ed60ad4070847480df058c1a0806f14ae058c5758b1880df084c1a081630f3e2c6436f80af00de273418e827d010202244218117820a192c329896d02f22702082c17302c60e1c1c185c712da05e40bb89c1149e0cf411140af82c60e1c1c186e50dce25b459b864b0b8e1444131821a8113058c3cf806f139a09f415f831d179501be0b186df16320d043cf8383067e047c59c8bb10a2a01246b3865315762cdc4b68aff1382345c10982bf02f201bc4a9827d0106210c428925501560442037c16316321b7c28a833f0112045a032c1630f421e7c1a080110046031c16b806500ae02bc15e8b190dbe1c44037807312a601d411a827d1576084c18c8105139a0cfc59c84870a2a359c3298b3712da2bfc4e0808302f24762082c08108422144796809880df031c0b187a1015e0af458c86df0e22015c16b879f04922734185831d00de123454a824f166e09cc9338abb010a20d42d3880b0a060412185c05705ae031c008802300f62c7c11a84e515760c6405680dc857b0af425284ab095a085c57a42bd80ae031c0b1838700220e140118f1f00ea1274250848b1726251c3588b2b230e17ac13e89f90dce020c5578b4702ee0264109831923ad02be0638011004602bc15e8afb24dd0af6057805705ae058c3cf8341070e0e1458c86df126225b43728469093e121c8c38953166e2aec13e808304260c6404c87f506c6092c2108179139a27043298b38849f015c16b80c70022008c54a807304e6499c41a836308422734124c33f02463f9210cc33f16c902be06381630f3e0d041fe83ed0022008c27f807b00ea2bec58c86df163e24c4272896d070612a424980a310e62cdc1d28fe880cb031c0b1879f0682001c1fe83ed070602bc0328b19049213fc58f821909ca3d2c7aa83c110e610f47a8424982c62c643cf82490a8e150c78a424981e2121c54a849f166e254c10fc083013d0866063816316321b7c388879f07fa0fb427f8b1f09ca239c10c8f570cd63d4210cc00702763cca10bc007162617c41c58b4280cb02bc10c80c7042e019416b81630f420d040038383043e1a841248f4b1e763d5418783c1049e129c374800702c60e1c1c28b93230e1b345a185750af23d5c2d98f22849f0b5c0b187a115ea29f457684ab04e6499c248893b107a2bc48aa81908493031c003838319d613940688b27094e1c445768f0107823c1a10fc0af0432031c03282d70706087c67584e501a22c9c2f585f90e22124458d8aed1e020e94587421f818e085c1a08f3b062a001c1c18f4b07863ccc0e88d251ead086606382170dd2058c3d0800707fe0fb41fa8383042a1b4457d824904be27cc42488e704323d2c12785f9043d093e2a88f5084331ba439780d11e1217c42d940af818e0ffc1f683f5015e085410c86e90da2097c4f988490c65087e1e18af48433031c0b18b190dbe1c4431940f187020e14064c6dd08dd02be06381630f4202bc0328077095602c6544805f162502be3cf834116322a5402c805f14ae127c58f40778ef22a0402c893e80cb127409f400782c60e0403b86a5000e031c03280af016203240788217040a3aec10c8b7f0e5e3d0c24e8302843301dc032816301e208641d3800701621e5418f8a9916c609cc167821f12ae01648b789c4843f01940b180af01e21a9425582048433001c063806501e2032410b80b10d4a01dc0b1838115ca29e475d872f1e86016402f8937094a2b2a102cb9315d22b943c98ad481e303c403286e9070e0e142ae80650d96032400380c700ee0ff41c080230ec61c7406186331e72033c77f40f180ca1b2c0648007018e01dc1ff83ed07020fd43b587611092) (ReplayFast.packedGroup 6 0x17f45b18a47170e23a447591f3161a131c536832f2386043c06c82b70256255c2d58059132d05960ca8b7702c61db41c38383034215f45b78ba302ca2c8c24d8a470ba20194572820b051e2a6435e8279042207e40b981ac83430594591819502c61db45d1849b034228220fcc6e3093e121c37d8957167623a404183a523e6092c3b885b482cb065454c81630eda2e8c0fc8165040a282413185f30341098e5048b7704f21af42e486fb11d62c345b185ff029a12a41148956840b058c0ca876d000e17d42fe8b630716291a0b2c1f9153201945728163032a1db45d18165040a098a0b2c1f916de2a640ca8b77070228240b285d302ee0c340a2814906ea18d451e430d95321af430c8a0884c701945728163032a1db40338ba307fe0ff41c2828f0416069c0a28263048a0dcc1b88267065a170a131c125025a27444828956840b0ffc1fa825704c60814105817d06e619542a88682840b095c01280190316080c8e281e883f306545bb81630eda2e8c003838707020e0c2be81f91412179401e887d160907e61c383830afa282454c802500222d8c0b6838b0bb2053458285ed1ce1068601e8a46832b06540d084ad094e17e42508957092a2d4457d8b2316762a64282808300ba09dc8fc88bc834308d40ca8b63000e2c141c581a1164617ec2528146832b08d403382050eda058c3c98195168612741d184ab046a2a342538af9093a0044011894b00f207e42fd803f13f907e624e8b171296017457c800707061244597803f0e160e941e38f4c832b1c3c0b18793046a0814149876d0dc6001c1ff83fd07da0e0400883f500461afc0ca84ad094e17e42508947092a2bec58984f71656146454480790882017419c8f591eaa1dbc2858ceb0e5e29ec7af89c3130e18ec32e9262832b058c3c98205032a0d041868b13094a1b3c4a381f9007e27e2186c067040a1db424e83a309561274540830d028a053c0a68a2513e2082423c430d893a12445878011004601e411a8387004a0e0c18689f1041617ec2be8b1b0b9a0e947388f4d02de01dc4bf812b24450d0657a849d15d9065638781630f26019c10282930eda1b8c003844507162bd41a085c90bd617ec57e89ed074629f40ca849115e106560a6827502ee001c1c586bf0e1e11040ca835287471ba41ff83fd0022008c25586d113e61c8c19682e3225a01d412f43538ab21b8c4658697098e08441098a5114fa2a9410182e325190d06003838b088a1afc11a80670dd2058c1c08011004612ac57d8491127629f403c8af10422017422083390682225434b8b850ae615bc3998a7b1ce216cc79e43418ffa064219cc2110af215ac8cc8228840b1db4032800702c6081424e8acb042f08d42538ad901130e2c5634065800e058c1a080650eda1e5410286df094e127411a8b0516460e2c5b140658682058c0328b7f01122ddc10b8b63067217242e5893112d90ce60328b7f02c602241a08b7704fe085c5b186b90672093c8f988e90df50ce60328b7f02c6022458c834116ee09fc10b8b63067221cc2478b3b087a1ae437090a11fba274455f831d042602145b68163070e0e0c0b982810b8e293c4b685fd02f21a0c10089c086732ddc00381630bae0e2c5918b8711d223d48f99151049e42844e88fdd157e0ce42438b3a86731b840428a430617058c1c3838302e6171c4b68179074a2704891850324a5093e31e86530c9627044b6817911b1085e0b18341011201945bf8b1916ee09fc10b824f149e00f443942f18bca24c2140c17702ea25b432789c0849f058c1c383830afa25b4127817905022702127cb7702c621cc1c383830afa25b42e882f10616093c591430b8ba21aec37d88e923e645442498b3b074a16d447b863d17910bc65bb816310e60e1c1c1857d12da17443708957049e2c8c0ff88f5096a0e0c28880490b4e27443a08abe849f17d41c38381070a1b6489991870b4618d455f814502be210423d8a98842f02240b18b1907020e0c2f9887c811308d40328b63000e085c2fd85f914122c141c580891645085e0328b7f015e2dbc3728afb1532084413981a1160a1284591816513421254256869b1676255c62a808314da475418d817923ad059654c8b63004a0044504816d02c9068657d8b63000e009400883bf07162c8c36789a102da2ea2057c5eb1261022625283de80df1b3c0d08afa80cb058c3d0806500de02240578b93201e1a6c4d0821683430a34038823d155a45da057c08900ca01bc003849d046a129c32782bd09220cf4329900f2142086c34d870d0e42140c25589a1034202bc18e82f113e22c6c49f8b0f049e2aa2178c38b13fa2d6c4a58b2f1566093e13d817701060e94109880e834327b45768af912762bc45528afd04f605dc36080830dce1104109831903410226032806f000e0224127849d05e20c2c253830f846a0af2185c00709222ec485082190e1a12ac25382350c7a0c2c4f68aed15f22bc4552864b0d8211041098be715f90c2e187838b061627f2187c9f1061b00fc49f42f1800e171425382bd04321a6c4d042bd96162d9c1c58b26849f058c3d08007070e0e0c5c98a5d00920c6c59586e7049e171411d85fb10ca15f45a18a890d9e2d1c1088273162605e41c58af5095a251c04191e0849f058c10b8b928113019403781630f4202245c98a5d1386))) (q (ReplayFast.packedGroup 6 0x2b5408b893702462a841098285017a2ba408086e1136602041918205020a0c8c1098d2310a200e44f482070402287442091691381081631e86530c962704311896c824702f4032820515d1045e0b1809f0f3a019456a80bd15d2048c0948711171e0592080c163013e1e7405e806502022ba456a8117040b14f42d3411782c6027c3ce806502022b5405e8ae90dc20e0c55082130e26045c598811f0092048c329864b0d162b3c49b89c112da020c142832102f2210c128884b10a224048aa88f504ea230a08bc06502022a841098163013e1e7456a86e113660c8c0b28129126e0a140408117058a210453c82050fea092c0b9828113d20a240ac81a4840b095402b82390072293a08bc081050a0c8c389816300ca1b8408b88511202230c10287f511d209d612a8275007621ca13ac28502c61e7456a86b7000e0efc21e88a50e7e18544374255850a0262102c0810646084c05e806515d2058c12581050ca6192c4e0875d12d9059601183fd018a01944d98aa10e26058c3ce8ad512ee1a2c15080ad10a2215440487f309ca2b2c3d581178646084c05e806515d2058c08b8d228203058c04f879d07fa008c080825502ca2e8c4c3811d018a3ca45578a5d1c7239e40d8829d145a0bf474641658dc202f4092812b025a257c4cd897312360c8c0b2820504260a14040863d0c9625ac311898e82b7056c1ba4255817a0ff40118255024a04ac05f8195133509560b18ba3130e0b9c7b5410182c6027c3ce80bd07fa008c063810105c609d45d18a8905ba095405f819484eb049413a42e3865a0a1c171836c84eb031c01183fd017e0cb413a82b50e420bde0228a4084eb0cb4905410182c6027c3ce80bd02022abc5618125025a0ccc4d78933050a081452481650c962adc0228a190e7229d410882dd00b21d7441a87b0840b194c0b2d27f0a7e3a4a080c023018e0ff40618165059602f40b182051746049409689d50202256a102c2cb02c6027c3ce83330e724714544820504ab09e41c181210092251c4b08b2a840b20e44e141f1815a18cc70c41658596058c04f879d008a28b4092812d1346249c080c323015a1084040810081bb256c01c8a0c813f02f40328ae116f60ccc04f828701ba1ce41b68a3905f201144c940dd80ca2b8406e806502ca2b8204fc06515c2027c06e816582ca264a06ec12712a6082c06cc0391409027e0328ae1017a2dec199809f056e207c1b68a05052200e44a9409f80ca2b8405e8b7b152a0364361809f01ba254c13b87b10b62089402b8059163e05144c98e8d07fe0fb41c0838505fa03bc51c846f22c61b6431d40dd9696019457080bd16f60ff41f680230242049c4e680bf132613f4270819515760c8c056880d00ae03720cac3332301027e0328ae1017a2dec19983fd004620d41b1809f12a6048409389cd017e264c21091811575027e05e8b7b0706027c0408083139a012459b409f961a019457080bd16f62a5413b8211070e0e0c01c803b140a2c04147881f0afa17f45b581ad0dca05cc0be87d314d2027c190899305ce2aea06cc125025604b44e6899312a60b7413b805924ce20d41b1842115763a4c29f85a6817b01940b1876d032a2e8c05e879115c2036412a81f1025a254c01d8e93087a2c020f8c1630f22095410281f084ab082c502803912a600f42548b00840b0cb454a80250022008c1b8837305ca0b9c14782911472264c502816712a601cc0a480591e3907c60b18791152a1c3c37183fd070e008c1c18abb064a07e41b881f105fa264c0618205140a0a3c2be89b103d20dcc5b58a69066218fc4e680ad1f01081612c82c504ea0bdc5348175040a0dcc19887051399081610882550522254c02c9267106a00dc102824a85ef09d41628211065e193c0f48b6b052205dc4a9805924ce20d41b1824b0542081604189cd166e144c08941f182c61e4455d81f904b22a5416283250d86084438786e3070a0e0c51c82f714d20cbc32781e916d6095c138828f052208140f88a0512a620d431e8177111a1dec12585030106121459b42f782c61e4451c8abb03f20e1c1c181b104c615f44d88b6b0c7e3ee2131ca39152a00940088a0502ce2482102c271051e08940a48a0483f32a5401280110412080c1058a3902ce29a4502814903623e6206cc19500ca058c05e879115c21db40338ba3004a004406c82f9225a1fe40d0820904161b6c51c817b02d60f8206cc0d902c61e444c981f905ee051a0fcc99306e205961048147808a28e2081c287065a0b8c1b740d982c61e441fe8023024a04b409589cd017e254c4c9808101b22aec19682e32279036638782cb054202b408188550a16202459b87f309ca121c58f40bd82c606543b68ba300ca0ff41f6801100462b945bb816503f22c8c05e84a912ae0a1406c81250256274405f84ff132e01d4040805b113a026415b82e30fea2afc1b18715054103660b181950eda2e8c05e843d1ca902f60fc8b2300ca2b940b2828702c606543b680671746001c1c38381003e00640118a4707162d8c36d81a1225a051c096800d01b20dbc136818305c602f20a3c011004601d491f814683f31db40b181951746126c523849f0076255a0d0c3ff07fa099c196824282cb06545bb806515ca058c3b68ba3070e0e0c54c82790d7a0684147820b0afa2dbc0b285c90bea) (q (ReplayFast.packedGroup 6 0x2ba40b1838507062b843ce827915aa01bc2d38aa1058a01dc5678049090a124c4d9848704ca24dc565821b1ace16c4329896d106a1d744e0407782c6019402a80bd15d201a453c86c315c209e43ce8ad500de169c55082c500ee21cc389809f01622cc412486530c9602ac4e0896d064217440ae88c28163027c0328ae102c6015405e8ae900d229e436182790f3a2b5403785a715420b1403b8873000e26cc24f8acb07162b64178896d074a174447b89410df5027e0b1806500aa02f4574806914f21b0c57082790f3a2b5403785a715420b1403b8873011300ec49b4077887a123c2aa8acf09ae12a424d8937159601742d88b85112620f2037c06502c62b843ce8ad500d229e413c86c3042202f457485030a22145456789b3010a01dc5508713058a01bc49b808910e602c445e809e81630194570827911322c342d8809f89362b2a044c06515c2084413c80771542021437081630112228444f8a4311e60a048a085c90ba22bba044c06515c2021437080bd15d2001c89183a507822b74831864b061501de042806515c21b840b180bd15d20e1c1c28721230e3f74807863d0c9627044b6832702f221141289101113e454c45e8ad90db22b2a037c065017a2ba40b18ae10f3a2b542888acf0a2a26cc042850300d229e413c86e10422127c56588bd133a226445085c9072a290c49885ad12d901a605e806515d2058c1c3838500de2b8435b879d15aa01a403b9187011214540b2408980ca02f4574805500de2b8435b81630f3a2b540348711011204444d94089870a0e1c05e806515d201dc8c3806f15c21adc0b1879d15aa01a407e816480ef019402a806f15c21adc0b1879d15aa01a44bb80bd15d2001c1fe83ed0d361b7436d8219159613fc56c89b309ca0e2c439843d091e15545678503095202147ba805b126d01a60328ae102c602f45748077159601a4439848f159e022434d86db04322b644d98085016224c44b684a9157224dc142809f03fd02c60328ae102c602f457485c90bfa293c14186fb013f2674474850323e6093c3c2408995c221cc2478acf0dc208543758387070a27cc8c3870d1542084c04485c903ce17f42f68ad9149e25b42ac8283072a03fa044c43d15ed01a6032807715962b840b180bd15d2001c1c38011077e0e2c0348ad912621b6c0cb896d028a057c2e88a4f0502186203bc381070a01c427880c880d317240328ae102c6001c1c58ad90db617d4527828100ee24dc034828b22ee051430c407782c617d401f8a4e80df019457d85f9158e019408b823b012624da02ac06507fa0fb404f805500ee2b5408b893700de13f40808afb047617e4058406f80ca015404f823515b2001c0828afb00de17e40448aca820b019404f805500ee2b5408b81050201045e11a8ad9000e1294565838b095a2b1a080ca79046a2b640038011004624dc0808acb00f213741c5805d158e17e424a8f55159e15e448141018d9e1284080410580ca015404f807707fa0fb427b84a50d9e128449b8101934202c65638093807e27a203bc06500aa027c03b8129126e129c01d8ac680ef0154032809f093a2b2c00383fd07da25dc27f84e5095625dc565801100460e0c49b807500b63d2c253859e80ab027c05e83fd07da015424e812b09fe01dc1ae91c480ef04ac0118011025a01d41fe8125017e227412f899b12de25fc48d8a8700ba25cc1628e2280ab027c05e83fd070a0fd41c1805504ca09741998331065a06841a88b571586275428f86d1090a2a7459f82c5249101560338093013e0a4c1b680af0022008c02a82fd0e7207cc17e809f027e008c17283fd018608d405782b70126001c01280110032040430a80b100ee25bc0c7897312fe1b0c38984dd07161cfc3e28901095a1bcc202891a80ef0fb41fa84e100ee10fc3198f5080ef12b403b40b1827e261c0588ceb1e65040611a829307da0e1c012801107ea0e0c0eb816d0bf615f44d086850cfe1a6c0d6817d0c8e055421f8503095a12540808a89130e251c10f8b2a82030404270807780ee3cca080c91b12de25fc4c1805d22cd02be1fe83ed01de13f202ac09f012608d40bd8055024e0be407581df22c628b450a8927015e289402e84dd1c5502be1c083850d9e11ba02ac0bd013e024c11a817b015e1ba41ff83fd004a00441898afb0da208ec2fc89f302d61c8c8b18055075a2762057c02305c6077c8b18a410a020652049c06706ba0d5404f82930dd202f41fe83ed004a004400c8023046a0824101820b02f605ac1c781050202047408b80af1ed6062c062826f0126122c03c84f701f104061fe83ed0022008c27e8e1102023dac08bc3e1148104061fe802301860402082c09f046a0d74012820904160e3c008816b02f60484093809f07fa0fb40088023017e04c427e84a500f604061f0889d12cd027e0b1809f0f3a040408281170472251c1048127049728b40228986847304ac096891b041208160228926822f058c04f879d02020414104820b022e04ac01c89d9008a258a091c12312ce0b2c50c412385be0b244b94117807227e2082c10102c6027c3ce86e1017a01941c3838115d22b5408b8937050a048c5508213020a2cc408f833f0a2a086431e86530c96198432e871102321a6c4e0896d0b3a01fc190817915b221148809152820b019404f81630f3a) (ReplayFast.packedGroup 6 0x197c01b80bd16fe245c1998ab1043507de0be81f684a341a42bd907a849f48241a5424980ca0e141c18091090a14ec926424580ca19d4111ce9300ab015410580650cee015410580650ce219ec3c78207031a0e041c18245028a0f6c036822314422b1c58282d50692218444786f3072629f411f8af90d7e187c2ac80410b05091602a820b00ca19c433d820704870e041c183db00da28840208b2080cb019401b8ae480df00dc05e8b7e80ab015401b867700dd080e4d782c5135506ae01c894a80df015401b806f0cf6052e1c0838300da27ea037c055006e19c41c0806f028a0dd402a8037070619ec03683db15f201a4073c38107060f6c1ba806d15f206ac7568eb880df039c02a8037070e0e04338867b00de08fc8999225039a052c0d58c7d21560e041c1806d008106ae1c083831d7637ac020414b87fa0fb47bc406f82960e0c1c38055006e19942df80e70f1e0094008816b03fa01bc0d58b5b16be1adc12141ab87060e1c02a80370cca16fc0738025002205ac0fe806f029619ec1c086bf00d201b41ed86191601052e1c1838700aa00dc33285bf0cf619c41f680e707fa009400887c10f861ebc1d3816d02d60a3436881cd03fa08f42b6814b00d2431c63e81aa829700dc3c78ad916ce2d6c530827b0652215c31f925681cf015401b838707020e0c73880690cca19c433d85bf06ea2d6c2ea83db15f101a62e785db070e0e041c186650cf616fc525405580aa2ddc5048069095a039a02aca09029601541018a6d02ea1e3c1c3838107061994338867723fe16741ba8b6f0d6a0514121c5d32589080e02a814b07020094008867103fa19dc11f816706e901560328ae50406015211cc145175901560328ae5017a2dfc19986eb0296282414186e1070e0e04012801914da01540ba8fdd0f0e2afc34d82130642060c10482f1028a48940c58b6f1c86174c03f89eb2009052e0a58a6d04720194572820914122d8c2ec86b9189e28f211cca0907020e0c01e8b050cf60baa0a5ca09029605dc3278b6e82972d8c50485d904721e3c1a288f1233e40140a581fd147908e6032820315c902ae26280aa84431004878421f83924b5210cc33d254d085e35d8b8483ff103c2ad41f38d9218b20f3c38507e5077e29a844283af103c4f141a18dba0d320cbc79306d106561848938831f10ac517417b866610e20b2c11d058d05760be9292827f14c48204111882e2a0a087c7bf251503fe20a914481d31b2c27140d988660f42058c333252900de392803681571aac23e40a98812462204fc411221900060678000811707248da4055806e0152034ca0900b300f4582405587020e0c330866700da2c2201bc16300aa01a404580371746027c148891700b2199c72a405980d2058c04580371746015404f829103d201647ee80a90f3a2abc51689f714b902a60b1808b006e01a402a8ba3013e0a4448b8333237e016451c8abb03f20be40228ba6813f01a402a8163011600dc5d1839f013e1e7406c8952813f27e401c894680b301a40b1808b006e2e8c199805507fa0fb400880230412488c39c891706e22e9c27e829105ca01cc06188e6807f2aec51c8a690362098a01bc037087a015472a4037811601a402a80bd000e058c1ff83870706019c01b828f04160e7c2be810f06e62dec5238b7314e20cc419681a10dc21adc2e8817913aa2b0c01f82bd0dba2a7413c9063022100fe105828f044217d42cb8244806f022c0348055007e02a417880b1140a27b4500809f0ba21adc370833307020e1448b825906e202ac1388291050e0adc4ee892313c205e410886fb11d223ac01b8b0d133e1ec42d885150432015c02c89f102261a6c4b180e908dd02c6178803d16022bf435b8a5f1caa0bc457e8177070202c433c86730c3205141ba40b1922e0a4408040ab922e095c329902a815300fc045806900aa02f40b18b7b148e283435b82830bba02ac54e80a914e2080c0f4837105220adc4ad86fb1dfa23ac5208b0d05fa1ec402c899a815302f401f81630116291c50680ab153a2dec2ee82830d6e01a402a817501620a4407f837306de082415b80a9148103fe14186e106620cb44ea8ac309262cfc1518085148623d2055c0bd00ce01a402a83ff07fa040c36d872313e609b400680aa807f022c05e800702c603fc15e8a47141a00fc088c49f12b503fe034805501fe0a4408089ed020b00ec4914101807200f449d40ff922e027e72a86670a7249fa045c06900aa02f400382930116127411a84a7057a245c72a8679013d03265cc89fd13c2053c4ec40b1941a02ae01f895a813f0eac34d85390f69022e0348055017a0ff41f68011004602ac04f821d01622d5c04584ad0942256c27b8b2700f2017426e8f1681630a4c1f683f5122e024c1998381070617e41d583db0d36199c3c3409f815601a41498055046a001c04f8917041205ec020409f817a2a7404f85f915f502ae02a83ed07ea0efc049409f846a019c374806900aa02f400383ff07fa0af454e86cf0206090a049c43f1ca901be0ba817714c901a6032800700de08d408b8ad9126e01a41c58acb0d9e2684049406980ca01bc04f8ad5022e01a41fe83ed158e128427b8100813f01bc032856100ca1274565800707162b642e28b9f13d101de24e8acb042e001a037c06500d229e43618211017a))))) (q (q (q (ReplayFast.packedGroup 6 0x28541768a38809301541fe83ed07ea0914042812300922cec05e815916ee02bc4ab829502ba12a4251926114da134c5a88b2301e201941b98121024e274428d89970a0e137c76c40f18f1e1ecc572827f0636093c8d640af810a09140918049167602f40ac8b77070e0e0c2be8b6f00aa020c057806515ca1e3c0788a6d0ca6020c07883c514d903c614286e502f2215c89d88610d1a481c10c40af812a02f409180850022008c3d9839f015e126c09581250a7a265c388807513a2169c0f88abe815f02f440f82b7073e0214122812300922cec0ac8b77050a020c04a8387070615f45b7805507fa0fd425980af02aa146c08e89970e922a6449e80f082ab1ecc14280830dca0e041c2815524fe169c34d8653157e11bc53682130642015c0bc91d724d5056625084ad0f5e2c8c4ab806504760eac40f8a990d360adc02e81550a06459a05ec08500922cec091824500ce0e1c1c28b7f017a1e3c0ac8ae5063e056c5bb86e9094e128425686ff16a22c8c4ab86b30a0a020c38688bd04c21dda0adcb7f017a0e041c186f110fa1f220acc08516fe02f40248b3b02460e1c1c1857d16de091402a83fd07ea0a3c3e387c316a214645bb850502b2255c57b815d0cc629b431f908882b3141405e878f01060a140d6817302fa14b453688b10c7e1a42024c085024612545bb848916461aec247849712ae091402a8383035205140ac8a9900ba0e2405d80810f1e2e8c02489d082b3015412281a9010a048c24a8b77070e0e0c2be8b6f07fe0fb40af81590c762d8c51e85cb2072070c8454123810a2c141c1824507da0e041fa8123087e01b2091c085160a0e0c122838100da0e1c1c1857d0a9e154429c80bd00ca26c493f8b7e810b00dc111854f010a088c01b86630cde091402a838107063f1c7e08fc91f962d4c7df40bb84f246dc8e4408587da088c1fa843f006e198c3378245070e0e0c2be805507fa02ec14a84ad02ba09d426981a9028a498424b84a30146048c3e48085056e065c0ad8b6b169607de3158b1e82b7056c88284570236269a0cbc18d07062bbc56a862b159502161fe83f50046021408d819712ee2274061918b16f1065e0ad899305ae3a320adc0370f1e09fc37c88f311ea22dc8d38857006e1e3c52e8a5512d61394297408587fa0fd428d8b790f161a6c11e815b010a2b3c59b81971509056e4d989a7139a080c22b4085806e1e3c04281f70a0e14b40ad88b5163e2b2c903827f0df107de56a8b4b1512065e168910482b700dc3c788bd1132226c58688b50a5a2b541c98a88824700dc3c783fd00461ecc1b08121024e02fc44e899b12fe257c152898281770154122822307ea02ec14783fd006e1ecc091851f0492198c1ac8f270cde1f0c1b08387070615f4033838120ca065c140815b1451065e13a803706c20a3c3c78263032e09640fb870f16f509261c2838304d1048e02a80bb006e0924111866f051e00dc1b0836b03b2048c7464091870a0e0c0488484849300dc05d836106b20abc02a8223006e02ec147836104921ecc3e1866f048a0e1c1c1857d07020e1434d859d05160a3413481d916662cdc5148b2f0b96330a146c3fd07ea042428f428b806e02ec1ac8361227909a6242826903590a065998b3f16562cdc52c8b2f137e18fc2e5850921a509261228037044619bc05d87c304ea0d6433180551e4e092213ac38707021ad435b86bf0b3a2d7a124c03701761ecc1b087c3051e09141c383830afa019c02a8263049229bc3868259806e1e3c0cb81f716d62dec5a58a690a5a465412c4249806e02ec3d98055070e0e0c2be828f0f860d84124826384c6256c282894684c7095401b878f043223a4479888d116e098c5a38b5714ba1c3c12c4263806e1e3c28285070a5e2754270836b133509565bd85051695092611183f507fa00dc05d87b308e214641b0866f00aa3a9c12480e3210e1cdc76c4197929e256c4a3819712a509261fa83fd006e02ec3d984710a321f0c147878f048a0e1c1c1857d00ce01541f684fd049207dc4a7895b032e251a0fbc08303ee0862124cb4b1326138476c4219850a1be20fbc8e911e622348a888b708ee14b43478b4716ae096452e40bb806e088c3318387070615f40338055070a04dc05d87c904921bac19f8aff043207dc281877d02123c9c35986b5056a00dc3c7825501060a0413a86f911e623d445b91a70a5a2b5442b8a5c83ef015411180370cc602ec3e48137049208643378245070e0e0c2be838116f243ec34d870d0b3a07dc12a828104c61adc35f8b5e85030a1413e8ae084c70954041813704922bfc01b878f04c61be413acb6b15c22aec534821302f244ea131c083026e092401b878f00aa0e041c288eb11e622bc8aa88b70132015c259846f09ae02bc297873d03b22b5416a8a2c84ab24dc4a9893312560afc22b4219806e1e3c4a18b37159e09f435b86f911ea469c42b8a5903ef05f410c40bb844600dc122806700aa0ffc1fe8387070a1ba43d78255026e04e419b80bb052e0fb41fa843f07fa12540d6851904d204620b0c1610e162bf42eb8b6a832f1adc01b878f070e0e040cb890d240e1bd48e485cb125e252c0af86db0b45065e38780370f1e065c48f8259125607dc4e5863d128614143b942598c7e456212ac6ff11bd091612285fd051e088c02a83ed0cea) (q (ReplayFast.packedGroup 6 0x4401b8025025a0fd40328037060202b41f6843f077e001c008801f0032008c1c1803924362c741ec80e91d32009c4a985d3129d05760c68025002204b6749820902ce052473540fb806e1ef40088023088a01e40938291006e0c041ff83fd07da0e1c00f83f5000e0dbc072837104ce097407b8747015a0fb41fa8e55087e0efc02040ad888a00dc1fe801100461efc0568301025613cc07d80f7157a0392056c445006e0044011812d0ece02b403a8265001904b60088065088a00dc011807b02e604b40ae87bf1b7a151c906412d806e1efc09689d682e70044222802300f600dc3df8065031a0ff401282b705d20bfc061816702920574255812d02e6239c3198175870e0e146da8db710b105ce032803702920574148818d12de25cc4b3899303d246344b5890b106a0c840d8882d03c905760ae80391235057601c820482930634012801102ce0e1c1c0812181921b4c082c6310b4903ee01b8301025613cc07d40ad8ece1efc0088023225a2e940968074810305141c38381152a05340a48b5f14721b4c3ff4065810201943c78007006e0e1c1c180670afa082c0f580ad16d60414058812116f62d7c1c58b010bfa19fc31b8a3905b629a431f8dfb207a157c0a3c1bf1d19041601b81eb070e0e0c2be8ab506020bfc05ec147132502b601b8081070e0e0c2be806700ca02b456d80bd0e52191a05ec03700ca0204056820b051e1e3c22280250022048405e810505f60bfc135816f034904862fa86310cfd04160328081015a1e3c2228037017a0bec08240bd80ce00dc56d81eb04160a3c3c783fd004a00441c283f500460e0c1b6812104ca0cc405e816f001a473403a87f90a3e46120acc3ed07ea26d205ed14d006d02b601b820b0f1e009400886990da61b5c05680bd020a04848a6816e8243082c3c7828f125904161058067000e00dc012801105fe157c0b7867f22c617f4518838b144102f61058387070615f455a89b10c8e0d444ed40ad806e1b5c369869903d6082c1c383830afa019c01280110162207c88b863d056e0c0417f855f02de458c51a8a151422259c5188aa704f205e40f9909f11b1020601b8387070a020450686eb0e2e02c4033864b015a1acc50091f30da61b2c36b88e913fa28144f085cb228102b631e87170dd60e1c1c28067222e192c35989dd14021b4c365817913fa454c5024081806e019405e89f90f1e02040a58007006e0e0421e89ed0716150c8b089fc810301943c78037017a27e40378a05088a004401185c9015a10f472a812d024a04ac4918075133e258c142805b01021d9c39d89e0815b1724032878f00de28140038037070e0e044f6838b13fa1b4c318810f0b4a258c0a28105015a0cc45d289e1244a11ec161894d13c902b64b1803707fa008c4cf80bf1caa38dc33c80ad06e20ba44f24105825a0412037c007046a129c03789fc817b1e3c0038797140a08d407489fd0bf201be1c589ec80cb00dc3de816280b32d7c2e98b5a80ab00f4563404987020e0c1ed85e2806f012402a83fd07ea0164111866f0cb600dc032806f24fe282401e8039160a255c21e8291092e245c090851a80b3012402a8381070605640a2805902ba05cc05e817513fa48544f6906907863a420bac38100aa012402c815d02e602f4128815882bb088c02c8159028a01541c38381070619d433183750b7e05745ad81750326422c846803d038e274a0bac381132241b20aec15d02fe3aea0aec5790af6422a02cc159028a012402a8381006e01940378a0904720ccc51e8739153205345b1921500b105660248159006e01bc504815d0b9224c45b785cf0ba62d8c11a8b7682bb01240ac8037141201540ae806f00ca012402a83ed02ea197c1ec91bd24fd05d6032806f06661bac01b8a0900ce009400c867f126200e4329818b12ae42f45d9415d80de00dc342803d0d022c1432985f30bf229b45b18b770d7229da0acc05502b205cc0248223017b28243c7838707020ddc1c186750cc6422c83b906d211a102c1e184270c0627b421e89f902ba111425184a12266403405e8a0510d2060426c884682e7012402a83ed07ea17240a5866302e6153c21f417387060e1c2e485bf1402052c1c0843d02ba12848998a050b9627f20aec9f907060e1c2df8a0114120ff41f684f70c5627c20acc055070e0e0c0ac85c90446198c2df815d087a05cc1d384ad094205d40bec039129d05d61f683fd09ee17241c185cf20ea2c5c5b184dd168505ce1c183870b9216fc1fe83ed070205cc2e785d316ee2d7c5a59133163e13dc31541738b920e1c1c08b6b16de2d1c14186b70bb207ec5ad88eb047e44cc5868a911636450c114822505ba0e4c02b894f056e263c52d8adc82bb0e0c1c385c90cc616fc1f683f5087e1f0452f8afd0bba2daa0acc1590445056e04884b282b31e3c02a838707020e0c33a8663211641dc83685bf211a180c1e1803902b22dbc4a78afd0c8605d42568a8f16d5056602a86750072198c3c783ed07ea05dc0ac87c70f8610fc0ad8b77050605720acc54f02ee015433a80390cc61e3c1f683f5087e05640ad8ae516ee09ec0aec4d10df9056e0bb83fd07da0e0c54789531696498425181f682b31e3c3d784ad12b6280c49b4155969629dc52e4123825a440a078c6bd017502f60d589fc815f00e40a6892e810b) (ReplayFast.packedGroup 6 0x137c02f8f3281cb00342c9803715aa261c5898b4b151209fc0f98b0d222e217c40d8a5c812700fc1f683f5012603740b180bf095a26d206ec00d15aa0adc01b838707020e143c7875500ce265456d86ed0dd22d5c5a38b4b063e09fc1a38861240e034c5a1859d0b921bf2069c6b90b961bda049c03f001a00dc1fe8387070a0fd41c18093015a019c4ca8adb0dde1bb44d68e93008a2b7433a86631c1e384c2d78e14815b003401b8163015a003408b4093806e0fb41fa809302c6001c3cd80bf094a12b421f8df315b60c3a05fc00d006e02b62f7859281371ba43758592812700fc01b838707020e143aa8067132a1bb412d826b0dd23a4c33a859d012644c437486ed1b9637d46fc80d10761024e15b83fd004a004401180c305de0bcc0b79163034e285451c8989019211ea03cc00d006e25dc4c3899312de260c3d191c900f2058a01fc03f004600dc1fe90e4807f003401b83ed07ea00fc4a48977130e3f0c21f8497094612b44c1897f13261e8c13f8163235a01e63d488f3133622dc282852c807f2f1401f4045959e1414574403f806e003409a8f0f12e600344bb80371d1a0ae405180a70a5625ba006c037013601148a680930136471403c8093066200fc00680e90261024e022809b015a00da022c07907ea097413383ed002200fc0068037070e0e041c2802305f60bfc1a88859008a1b5423780731756128c0494079813600fc01b83fd070e0e1401180bf05d20bfc06180d300f20dcc12d82530206037442c88e712cd034e01b80bf05fe0bec04d803f001a0d8406980e501d303cc02240e586c2001c01b82ff05f6026c008803f001a0e1c1c08385004601cc02286d508de1d7c07291630b4a20c451881750af6371c6e2885881cb00dc006803f00220bec17f8025008a1b541c0802300e60e14237875f070e05bc0b385f50b39034e0728044817f026c01f800d006e0ff401180d30f7e0dc41b68125050e040c05f80e51d2625fc2a5889c81a7026c01b80ad0136003401b80f71626034c59380e906ce0a4c0b18797163d034e01f80f7180e00344bf809b006e1eb405890ff06da299c3b581090206196c06940f7813600dc36a80f70f5a2b6c129836c81ef00fc08780f3026203dc28180fa821f00dc04d803f01d2040e0088023158903ee04d803f006e0ff401187bd06da439446340f787020e1401b86d508de026c1f683ff070e007c1fa838301ee10fc1ec863900ce1ef46fb8b1d0d661d1c0f788fd0cfd03de04d8e9281e7026c1f683f5094626d2074c7bd06d9039636a838100220e14011812309de01cc23740dd85fe0bec12d828f0abe48948b140bd87fa008c38e87430186252204dc0370f7a00fc01b806701361b5456d8209017a0bdc4cd40bd81ba082c104803702c600440128797017a08d4074917d0cf2439c0648e6a817b082401f80bc81bb00fc104824b007e00dc1c0802500220e14104820b013613bc36a846f17560bec34a90e6813700fc104800d008b25fc0228a24807f00dc01f80dd01360674087409b81ba01e404d803f006e0c040068b1309ea06743b540dd813600fc01b8301001a0dc43c787bf0f722c4c5a590f50daa01f40358a8900ae251c35e80bb028a00e42ab89f8813700fc01b8301013602b63de83708137026c01b8301001a02b433986670f7a02c43b584f5164d02b601f8e54813700fc01b8301013613d407b87bd0daa01f487a830107fa058c1b8842501ca1e5c38e829303f22aea04dc03f006e0c04006807902c60dc43cb8b1f137203a203cc7bd006d01ae03580658daa01f201fc0370f7a058c093812b0602003401f86d50d962c4c49f8b1f0f2e2c9c40f8064807f00dc3de816300ce049c095800d15b600fc03e8b13164e1e5c58f81eb00f101f61c0838509ea11ba03cc93f00cb00e44f8403f80ce00dc56d87bd023a049c0958301001a0e1c1c0802500220e0c076920d0eca1dac38e863100ca05bc03e80c9007e19b432e867301d239c42df83db195d00fe01b8631004a00440b7807d0192008c03c87bd02c6056458e8e93094219ac32d8e71205600fc04d89f90bb22d0a04dc79701b901f601b87bd051e082c0ac8b1d119101961fe83f50a3e0094008807121ce2c4c4dd8b2702d614241058e96801b00dc0128065031a02b436b82fb0ece439c143800d013603b43de920d0ed618c403e409b80ca06340568037001a0a1c87382fb0dae08541ff83fd07da0e1c1c08025003e0fd43de8ba502060dc40b282670412486472a874700fa19e42ce400d806e02b43b384450022008c03a800d013609943de8ba4815b02b40328445006e0ff4008802301e6301c03d80fb025a052447387e31e2105263de8007088e0634012801112de017448d829103d225ac0b9818d004a004417482ff12e6059c0a4896703624002096c0fb0022111401180f300f6386a07dc12d01f600dc3de8011088a008c079807b015a301c032818d004a05fc17f835d02b905fe0c68037004a00443b5920d0ce605760b381491e3904b601b87bd000e111c07d80370f7a111405680f3180e01940c68025002205743b5920d0ce604b20b9d20d02ce05244b39013037e40020aec18d004a004417f835d025b059c0a4900a81f700dc0ae806481e700dc3de80fb006e0c04011812d0522049c551836f065a03ca096c065031a))) (q (ReplayFast.packedGroup 6 0x24456d809d13d215c4049409d80ce00dc56d800d070e0e041c181eb0afa164c0b1867b0ce219dc2ce838107060f6c03681611f5a3ae2048c03f001a00dc1c3802500220e0c36986cb0dae02445708ad913d229e4103857d143a05bc56e814f157211ec73882b70cee0272048c0370dae1b2c35a807d007e024454a89e10f4609fc37c820111ea244c5224091806e1b2c01f80910896024e0b1867b0cee052a048c27300fa00dc36b86cb0da600fc10382010122058c3d182371472019453481a3063645ba048c025007e081c01b86d30dae00440b7867b0ce219dc121407d801a2b5401f803701262a2404286b50da61b2c5a1807d13f20534048407d840e08045168a5d063601f2048cb4b0bb248140aa81fd145902160068ad504e6019c01b8387070a2b6c5ab831f010a1acc38e8aaf05720d0c43086f3017602440b1859303d608d44fc8b43029a216a05dc6370c6228b40d18b428127019c01f800d006e1b5c56d80930ce219b40b18afb0b25024e01b86d7001a2b5401f80910ed60c1c182824a8123019c56d8b57063e0e1c1c083830f1e199433b87b70b3a16fc5a58b4301922d1a042cad5070e0e0437686e901362d1c5a5816304fe19c433b834b0b3a21845a1920701a501f6139838707020b341a188610de6068c1128b43028a1b4c0c14065952a0b3451c403f8122058c23a803f006e0e1c1c083850706019c3db87a9012602ec042857d0186031405e807d152a28e41668e8d01d61d544ca806506ca37d46dd8447163d01f613f834b10c2481c06f86d500fa03ac8e480e480d701ac06fd1c90df21aec54040c5801a00dc1fe838500320fd447d82f5026e147c746806b08b6040c1668a95153a2a044d580fb1509030e00680370dae0c1c6b08cf9018604dc0af88fb017a3a340628abb15662adc064c27f049e034a062c2bb106628e4512827d049e075205ec31f06322b0a042c0bb012602440b1803708ea00fc1c38381004a004404286d7060e358406180bd02d618c42ce85f3016902f601b86d702c61ea43db806722fe03a412d82710ac6458c51c89d9148228c405e8344810b02ec01b8387070200940088167024200fc23a8091012602ec06480df004a00440b38163006e1ea43db8067010a03e4078828d0d361b4c3a680f30189040e51c8a41144a268c51480fb84fe0eba079c2af22c60cd451c89d91462289450885d914d50216012801102ce058c1c38385056e1d544ca91630dda262404240f1807e11d404880930176032406f8163006e1ea43db80f9051a031447682b0818b00fc07c847507fa008c170815b0189037e23a801100462072064c0250022059c0b180370f521edc00686d500fa01ac02b80eb01be04dc78780e501d203240788b5f14722dec36382cd126903a61c383810209039653a88371d1902ee01b80bb007d030e038807c817b0c7c1274093806e00fc04980bb86124532049c00d0122058c01b83870702024c05d86310b3a17d42f9805513d102ee0068a1d0122058c01f8037004a004405d8307056502ee006809102c602ec334866f009102ee00690651439024e0068a1d006e009400886d30dae1d443a6816f0675024601f800d006e0094008878f0122164c38b831700ce024c4f38adb02de02b456c8a1d14f2458c0a7875b028e3fea056c037001a164c0338adb01761e8c54a80ad147102ee01b8a2d151202b68b182cd0eb63a32048c03703d600dc365878f00ce2b6c11a809081270c249064091806e1b2c006809b0f1e11d401f809113d202b45cd40918d960e1c1c280670d661c743c780070122024c90692371d1a1e9c16688371431024e03380eb06120c1c2af80650192458c8058f1d088e2892048c23503d60094008917d2046483203fc117173627a203dc091166d00fe006803707020044011803f027201ec3c7807f0d6a1b543a886d30d961b5c78f874d1e22246c4bf898b132625bc02e8f131e3615ec05d407f817a003401f813900ce00dc56d807b0f1e0ff41c383850046024c4bb891b133602fc4ca85630d660ac438680c312e638dc072807f0a0603768a48911116e14b203fce37001a25dc13e8381070a0e0c048848512be01fc727850901ba0d3a072c27d13360ff41c083f50a32260c0418505069e3a9c06ecfe10076148c7f740bf87fa0fd437789ad1bba14144c1409380f6003401f813900ce00dc6eb8387070a265404940bd80f6003401f813900ce00dc1c38385130e03746108093817a1aca03dc00d007e04e4033803707fa0e1c1c2802302c6026c03d898701261acc38e80c3120e38da049c987001a04e401b801100461b5436586d71e3e039415b8f1080f7058c006803f027200dc0088023012603a403a807b0d961b5c079407b8f36003404d8067006e02fc56d80fb13362c9c181807a81f70ffc1f68387070a0fd410a825f15b61acc42488e7133503a60b1800d007e04e401b83ed07ea1b5407d80be8127058c006803f027200dc1f6838100220e141fa8023012603a42378073042a2b6c2c980fb894203de21f8fc281d324dc4bb8011004601d456584df00b63c5a049c00d12ee00dc00880230daa1b5c78f8b81159601ee26f8f16807f003401b8011004600fc15b80930daa1d4436586d702c601ec07280f312ee2b2c0748a7881e70044011807b0f462c7c4c98a9501d3) (q (ReplayFast.packedGroup 6 0x1140138163006e0e1c1c080490f322d7c31885f30b390126033803715b601242f98b6680ab1b4c36b8a8c8093019c01b8adb007e2d9a01cc381070600e42e483da80731b14022801f006e012401c805f00ba246c4a981950df6249c4758b0d034500e602480570ad2007c01b8025002200e454a89530dae016c4c98195060e14ac120828902d500e6022802702c61e6402a802702c601143cc803880ab019c01b892f0466256a01cc38107060f6c2fe803900ce00dc4f08233141901263628067006e012402a86fb11e645540328adb0dae2a14935892e80cb009c0b180450f322cfc935895a80ab01140338027003e00dc54a8b3712a61b5c0418adb01322dec3fa87f722aa0c7c8a88a5310c622f454f8b850a06273426b8555023e264c02a82d314710156182920c8093009c01b821d00922cdc4a980830712053c0408a39140a18dc10385fd0d0901263628045003e00dc37d88eb11e62c3452991550346271415b82cf0092260c0ca8a288093009c01b82170322135c9068926808b009c003801f001a00dc03b8ae1008a012436a86d30dae2b2c56c8a79071609e4563848f09522b3c49b8083177d01260068027003e01dc570804900aa17cc56c86b90bfa27a414185ed15ba019c01b8adb15d201140b1849b091e12a437d8acb159e24dc474808323e626743b788ee80ab01240068027003e001c563805513d217d40328ad880ab003402a404980d2003400f843d009101a6006803f15b2009c003801f158e01961c58acb093e0222022c00d004e007c03b8037070e0e042e480450da60fea022c5c915c22ae456c85d915dd00fe01b83870b41009e01b87bb003f003401b801f007e058c3db8ae1001a007c01f816300d229e435e8279006e009c3a1874f15aa135c1c3838500ce1ea435986ef008a066a01fc00d003e009c01b8387070a1e3c04d806710b200fc2c98ae10e2e2b6c88b89290daa1b5c5268ad9159629e403289e90bb205345354065803e00343c7803700ce00fc2c98adb070e009c04d838510b21c5c4948ad90dae29e45709117149a2b5426b83830afa2b7455c8179228223a447991f3116e454c31e8dd50a0614a201fc78f001a007c01b81eb00fd007e013800d006e0ffc1fe83ed070e0e1400f83f5007e026c03582b700ce1d1c03284f90daa2b6c35985930e3a068416c807d03b1019600f838707fe009c006803f01360fd41f6803700d6019c3a382b70f1e0094008806500f201ec11385930e2e24a40ec816e80f7009c01b83ed004a00441fa81eb074e05b412f8afb01da17e407b407980ca007c1c383ff004e003401f809b07ea0fb401b806b00ce1d1c15b878f070a077403d80ad05821b2c22686b30f4e1c741668a1880cb007c1c383ff004e003401f809b07ea0fb401b806b00ce1d1c15b878f00f201ec03e8593010a081c03282c11ed61e8c5574085806e445c00683e480fb007c1c383ff004e003401f809b07ea0fb401b806b00ce1d1c15b83850d96113435987a70e3a0ae4224808480f748dc1134079803e0e1c1ff8027001a00fc04d83f507da00dc03580670e8e0adc3c780250022008c03c884d15b6164c1d3816d15f6097c33c92a11ca901e600f838707fe009c006803f01360fd41f6803700ce1d1c3c780250022063410381eb013a089c369816e80d700fc3c78007001a026c013803707fe0fb41c38385003e0fd41c1806710b21d1c7558e8d00d63f3c1de862f1fa901ae755878f0276001a01fc027006e0e1c1c0838502c61d5c3a787430ea601a40338adb0d6600fc27a807b00d63aac3518e0080d70ff41fa89ad0dd21bbc26b806b00fa0b3c03c846301aa370a03ec99312de266c4c1827f0d7a14140cd407b87fa0fd44d686ef1bba37640358079059e02fc4cd4079953a1414542406b95120b3c4c3403f804e301c0b1807900d200dc1fe83f50dde09b413386e90dd626b401f8a8916262d5c5958b4b04e647241d788e913860d8c47d811b155e044c15c82a6807f058c03c8069004e135c01b803f04fe0e34035403f87fa0fd44d686eb0dd2099c377802316f62cdc01f850511f6072c5888ddc80f301ec03c91a480f700dc01387430e9e160203cc00d00d2009c01b87430eae0e1c008802309ea01cc09c806713fe1bbc3748db31bb2035403c4069806e009c3a1874f0eae0e1c1c282150d66096c295806908c64692034c3fd07da3584410403f952a00fc55d4059963e2c6c2e58b16807f09cc5bd82b9222621744469149049a140c12a807b1399009e01f8037070e0e0c03e8091004e1ad436986cb0dae01a40b186650cee1ea402c4069831a003401b878f0b26445c106920d056e0bcc034827b0f46345c54a808122f501a65708ad915e629e2013c09100fa019c01f800d006e2b6c03481630b2608d401385f9015e1e6c04940af807a2c2a049c03700ce003401f809100d2058c03e8adb0b2608d401385f9022e0402013c00d02c6024c2c9818d006e0094008801f0032008c1c18afb035e05b412b8299004e02ec0578e708177173c0be409395b21e6c5b3406980ce00dc56d838707020e0c33286710cee1edc2ce80598b7e024c034805881270e0c1c386650cee16fc33d8381012605dc1ed806d15f9024e33b86710cf61e3c0068381070601241ed806d01ce2c2c0a28a028123019c01f800d006e) (ReplayFast.packedGroup 6 0x46f2092c3cf169a10ac32680670cf219ec092412b87a64442094c4551ea503ee5a688e3232e03ea092c8e5258d048e30186408153152c35386790cf6105c566845f139e113c27b80ef0151048629e826f217a042c24084b7096204dc28e870108de1aac0bd406da1360f04036402381b6008a087c1c70aee043c0234077820a442c03b40238046041208fc467014614f41eb90730be212e205cc72f0e8900a61e9841523050026014817108fe14f405190f3169a238c25b92c708d240b4004870703b202b204ecf0d225e08c404e408d8a7210d4046402581720092046c3cf08fe023208cc0cd02763fc2065c0cb22d5045e30281c3256902365a686a723d9007e0df80ba802b104c00f4009801200540468f5c80a304240338050820f106c02190e30226183c0834023a216008a089c043099200da081c4170205013e0278858814315dc0de8150805700ac20a83d5014211741cc411183760542087d0f70031003e38e87610daa1b4c007408188220202003c42d000d024e377809280f33d9403c40b3819e02ca083c46b08b1014626780511e9d026604c92031d4502f620980bc820b072491341038a9222e2003c5330222001c41540f981f2146a080c54b25b62c94058813481f710c4261803681f32c9428c40df9d1a037c74f40e9828603a207bc1c915bd03ce40c85bc81e3430c2f48fb681d3147c28e84cb099a024a04bc4030ace119203ac69704ee025a01fc2ff03b100862a380ed2296118c051912f0052283c03a813111fe0084198803e81730a740e080b881cf073c0cf8feb0b1e298a06cc0ef1fb503060a2912e817b072496140a98da644fc3b140a7a26e086a049c02d197e166c244839a80f7233c8ab405380a601ec1e5843120f211fc29e8b4d0c9a002401a8b750b820e6c35483ef258214640868787258e42f44c2405d80ba1432026c04d018101ee1e6843120f211fc29e864d006a01ec08692a5015101ee218853d20f211fc9608009002619442c2406f814e1c22029c43500f60f2c326405180de014c2cd81cd099e02f40288f4e801f003c861407b87960364219853d08fe2d3404985bb217a01ec58a402583820092072c41b03bd038644087e52451037e39887332101034e342820f0d05027604e912e81970d6c1a8826e819304240708134818b15d402b4079879603ac7de802b014601e4233898107d60e7425c801513320ee2061c0a301d604e2060c0eb130102f608382a9017902fe20880be80b7182c306805a80ff130403f40b3837e02ca05fc1c51f75027607685471e1a028c117809c817b03840604023881e008a012c40f004902be21380ae81771034842405f8822017a03bc40f00ed026e308809a808b107c02240af86f621e201fc03f023102b657d886502d102a67ae848304dd026604c8ea2813b04c48b681388137133493c409981b603547a84093821a1e0c28e40918f420afc757408d81d608b2044c1bb1651021606b8527097a111c05440838c662eec7114057881a3e4202ac031027a0a740dc80550096015a040c4470faa011c3f287e90fe2242203fc29d0fad01e6051807880d71514035407d81b6035c0688ea724423ce203dc4650f020d5a03cc467253901de25f929a80df038415580c080db463c43b40498c1a0122035c757102101a6077868680cb04f4302908f036a0a6c797405f81b63ec202ec72f08e207fc28584450f4a1bc425a405b88ca163202cc0fd1c3d015e3e783e723f50156065804b027a0a743e6880112b101262668036807b182c01e40458eb23eca003c00709a900fe003808c807b001c6f7403b800e1c6a01cc0070c9100de0038406804f034471b402587c60fa2011c0db1591007e31980468033104c7a44011885610541e483b722560ed2006c40b24f5001e0228067004e058c00f800d006e001c00884a7093612a458f8799164e43b456d86d30dae11d458b8a810a7a04bc2d38dd5032a2aa43258a25106e01645db4011800e007c2928011093a12ac1a0803b127d00460088007008a009c0b1801f006e0e041c18019163e2bb43cc803f164d0066033801f006e1b5424f8adb003200ec022802700ba058a00cc045004e01540b140118022007a003c01f000e00462a88474800f11140228027000e058c00f8039009212ac01e8011057a1e64580838b16bd004601c8037003e0124255804500ce00940088019004643b456d86b50dae015c58089b708ea29f413f831d02521f14167832a80af007c01b802707020e0c01fc4750a7a37543ba806c807b019c01b86d315b600f402d8b0a807b00dc369803f0bea011401381630f322c0401e8a04809300e4022802702c6007c02b849100ca012402f805592a61e644ad4049888a0114013800702c6012402a82bd07161e645804065804e007c01b838507061c5c459405f808a019c0138163006e1b4c56d803b00bb2c043cc8b0a80b700dc369803f0bea019c56d803d14190156022827d088a019c013800702c6007c01b838107062d7c57c879900da0af42e490ed15b6271c5e0805480af00e42228027003e00dc25a81eb020201ba024c93b0716252a01cc045003e129c24784a9007209f413f8952807301140138163003e00dc01c80490da601545af894b165e08443cc808303222d9c5df87f521da445c2e489c714c224c43ae8b5a8093)))) (q (q (ReplayFast.packedGroup 6 0xf42618207007600fc07c800b091a48b2005c01d001603bc08d865703b6487c4f7816c807f105c2619260807702cc21682090a6e44443338039000e00f409b803b053e059a01dcb2503da059a01bc5372222199c01c842d006e28da01cc417085a130c250849501f213da01bca2b02ce1e8c3cb8247143602c451f401b8166001c043803d0a6e01bc00d80ef008a07645158a170072286c0488a3b09ea288c01b865714260ae47464037943628ac2818137124a14a445a889b252e289c28b8037147d00e6077811d024e487c492881f23d1006e043806f0166444421680070086002c00d803d098614dc4d6850325b648b436a84a1007200fc5158965146e18cc01d80830ec62c7438b921f022a042c0868e4300e500ee15b82fb142609e435e85ab107a22dc294403981664444003922d0a6e4a8a01bc79b01b9001e0598417156200e4059842d082e130c01b803b0cce14dc3008087007a02ac00380c7091205d427b8725030100e6059842d082e130c01d853700721462055c41701b100ee29b80b3082e00f4558842d0986048401b803b0c261a74055876301b3122406c403b882e10b401d80ab89123df2043c03d01663a6c33c8eeb030e04ac75d403d807a02cc33992111d3900f601e80b2808b0ab441f921e807b18f48e8842d0a6e19cc26189ad008a19ac01e8e9f010e03d44329127053d00f60228067082e10b42618037015600f2059c5371cfe060c0a68ed323a2107c75180551d6602cc71e85b721c6191471484451d8203541e1801e81670154759840d1cfe474475181bf019e011c74987ed0fca20a487c8875016603f4336813f1da22b5c76040559cfe2d1471e8fd31c5247447518da100a62b9c7608e6b06f601520a6ce7f03063b5c749813b029a3aca0c1ced702c23b4c30281831c523f4c759813b0139060e03a841b08be036410f8ea2829b106c7e9845f1c5203640a64181827645ac4b8417f8c0a4aca0bece9f1d3a1dbc74b417b8ce63a7a0bccdc90a19000e0b486751b32019c001852509ae3a7c2938e970cbe466c74e80351d2205ec037c1c31cf100d61ec86a70cbe01c401a847f00de24720bad19b1d1d05a633d8667000619cc0b3852702d2466c33c8125008304ec02041259d6e04947584169800619cc0b380030ce6466c32c8ebb1d7a05ec0e18e7c82cf3bcc8cd813b1d7d000e001816702d219cc2158e91085e3a7425e81750cd63a620bac41102e702bc73c416982ce000c215842f02d205cc74f8169000610bc215816702e63a6c2088167097a000c215817902ea3a645b08e9082f3000c2178e9c82eb19d4001417382e619ec77a4173897a19ec7658ef30cf2103c5b08eee82d72d847584167800605ac0ba40e18cf2396a001c0031ca901ee2ca802d16f901d6759800582763a4a001ce7f082205cc0b583eb084601ec6cf8da31d9e3b4c76084bd0c0a070c2198ed51d2604ec75983cb1f7a38a406b8b2901c21fb43f487eb000a0dfc001837d12a220a43f891090366078c0f0816709ba1cac39a806300ea01820b3c4ed087618a203dc3a102d610dc1bd841102e605ac21181671da612f4070888109c201ea0b9c16902de3b5a0b5c169085a3b5c0b5816f8ce23a4a0b5c42d1da610b421a8ed508623b040b48ed702e6180c2088e9302d605e4313416b8822136433b8b611da105a6292816902d610b421884351daa3954760816f1da605cc0bdc6030e5e10442f3817992e2233c26d923282e710b4568416f885a10d476a84311d820fac0b781731d2605de21680990cda3b4204cc42d1c5210d476a841108623b041fc83eb09ae2b5c43b87e7165206dc04c8e6b16822b8c2cc8489094618ec28e80b1026d026656b88770fce1f8404c80950ed105ce8288f6908ce2d645398ed1077e39ac2b48ad70b5e064c2f0416f9daa104476080310f1e3acc1e18e930332172456b85af00da40641ed887710f638a473587db0fa2028c0e78b490bbe2a6a0b5c5271d9e149c0b483f71cb205bc1f384bf1c822cf4716816b02e23b920b5c173256905a60b4852702d605d60b783e709b2136c0b88ee512e205ce0e18e8282e319cc74b416f882210ac76281671dce3a5c33c8ee3015e3a0a0b5c5271d9e05a607e83eb084610b421884351daa3954760810906f638f420884bf1d2605a443f87fb10ee201c56b861b1da2066471490511d6505a63038e7e82cf10bc7674165837e39e20b1ce75246639a2020c041078e3baa0b0c20f1da9057e7d18e7e82bb3a5c33d8ee882b7103c001928682b33a5c0eb8e9e82ab39640eb8e60829f035c72880a31c4905360458ea28297180c919884706f23ac20a3d16b1f5504860a3803680df01bc0868120801b0034894900c826b15d48719031088a1c941c89129026901a62a38068815702ac0f341498d5e1a742c4869e80270f3c009414784421464266871f006d00d601a85b9031d05160a38145160d051e45188cf122a10ec0ff414596aa37545a7413d882a4a0a09cc66f1d3d04d62ba92cc824b10b429e83cf08fe1a9c9608519021a0492098c66d1d2502961e78b4c80e30f6429c842d0c9a1a9c1ec8539085a11fc48e8e8108fe0eec052400988fe028c25b90f311c600cc01a80091ec20434038929915f5029696380a50e1104be25e901481f719d474f401391c6004c07d412d8832) (q (ReplayFast.packedGroup 6 0x10a425e8411007e06a40e9803d08560f3c00b8e9f0a4e1dbc73c8e8f0c0e0de41e3808502f2388423880f1076900fe01c803f03a600f421583cf002e3edc0bd8e8f1c4201061e38084807f00e421484bd007a0f3c0bd85270ede00fc238850d115a399473c8e8f102615e4088403f885610441da85a91cca233474740118076002c0068025006200cc01c83f1235200f4337801108e23a7c21484bd0a4e1dbc28688ad0fce399471080891cf100f625e841102e63a4201dc00d0ce600ca01cc6731d3100d60068033004a00d4208803901b606fc02387eb2212017c3398138807319cc7464035806600343378e8b004a00d473180bf1cf500d60198025001a0fc473e8e7b1fa219cc0b24033804a10440198ed7006a3a8c06d805f11521fbc0238037837e39fa01ac0331dae00c47688025001a002c01a803715c60f2c73f90271d8100de005800d004a00c401980351da23b5c7358037077e3da47148e7f03762ca43f6881711ba05442e68cc0806f0034005802500623b4401980351cd63a4c0e881931dae1dbc2818e7f204e06ec76083cb19c6029c63940359da23b5c75983c701a602140e88e29006e00d4735403782be104443480b701d6395201ac193030a39fa019c16f001900c60188131001900c6335800c804b003401280011caa00043398e4c804b05c4767400d80163a6c012800d1dc9009676986791dd612f420880251d9202bc74340259dd6061c75d8ed30856466c72e400d80023972005ce9d1daa002c3398ef080173a740058ebd0276397a005ce9d1daa46a471983d30c2a397c33d80a91dea3b7c08b8e88801318040894007a3d621a4206800d24661c9425d8702800300240008419004a002c29f80071d1e19ac74c83c7006638846bf886910ea48448ed80311d3900ce00492110016000401983cf1d22001c2db8e39097e00243358e99082205cc74e4033801204b4000403195ae3a42004c00b006238e40128e8f1d36019c000800700763a4406880331c4201c401c83c7001100ce005803b1d2200041e788e3006602940c480311c7200947478d9900ce14fc00384d7006e0f1c01a8e98806f366474d8067006e032c047403b8016009474783c30073002c74d80070002009474780311c7201bc01bc0d11d36135c92080bb00ae031471084450af63a640518e6500060f6405a929f01be492a018c00700163a6c20780251d1e16dc710844700622ca43f4886d0c8a2d247484031801601ba004cdab014600040338025001614fc23f80a5079e43cc47184b7088a11a40c489451b5e40b40048e70804b03fc000400b800219e4000842d233600043398041000e002c2818ea100fa3aec54b8ebd004a38ec2db88f9005f389475f81171cf9009600086731d76001c0b48076803b3bbc77a8b611d95002e0008673085a140c8cd86790082002c092808d1d61002e0038001085a466c29f835d019219cc33c80411c7612fc75c8ebb08222d843338ebc80033a4c73f8da1000e00040058e3d008616dc0848e290a7a014c094801d1d823b440128ed3083a058404c804915ae462c43b80930fce02247354025801638f400e8ed11b4200040298ec1000e16dc71480d71cfe48a408b87e51dae21d447c8ad71da900760058e3d021216dc2678043000236846d280070a7a007402d81771b7100766d0800100a63b04018837b000e002c71e85b71c52035c08484cf082239fc76981c324521fb4414801d00ca39aa00ece7f000e002c71e85b71c52035c76992290fda254429e8109000236846d284d700a201ec33b8ea30ed6050c76b89c91ed63b5404d80968017000400384111cfe368406884bf001638a40258053003a3b04768837b00620f5c8478e6b15c619dc2018ed31dae111405c9228803b012c00384bf01a2104473f8da11b4a14f40298ec106f600c4057908f02c23b547358ed3086a070c08b87d91dae03f43bf80e88017001c25f80d10002104473f8da100163b4402984671d8202bc0b08ed324521fb43f28817105243e405080251cd64a7c751400b823e000673f80071d6604ec76981610a7a002c71e80011d460d740618e7f1d6604ec7698161000e002c71e80011d460d7406883791c52012c04783c707863b4476080e71fd639ac01781bb0101002e09d8ed302c2001c2db86451c523b04018806d0331001e00580070a8200ec01e8417003a077c33d80391d1e00fc01b8e9c807f3a342098135028e033c71c4039800e00f400584170cf6077c746801d22d6104c01d8fd31c42035405e87ed0fca254443a80371d3a043c7a48ad71cca15a401c8e90807b00ec033800b000e15046d28e93007a3b4c0c38eb31fa603947148ea301aa02f43f687e5105243e401f8ed5086a041c4338e7f00b238f201fc03d1da6002c0038e930076061c75980e51d463f4c71480bd0fca21d456b8b351d8100f601d800b0986001c2288f0b23a211140638ea31cfe01540df8eb3078e02ea00ec0070cf6007474d403b800e00ec74986771da100ee003867b0cea3a6201cc3c9205d00de3318006803b19bc003400b9d2a001c33d8ecc800f001c766800b003719cc74a400b800e3b740058eb502763a52005c00701fe3b32003c537098602cc01e8087000e444400d86670072002c01b80f7038603bc1ae8e8b020207b2005c53701664444333842d000e) (ReplayFast.packedGroup 6 0x663448004802f0014217802880130024009c0050cce001a004ce8f001e3a6c7108013000a005474e842f13be3a642ba840b000a105c3c683c710e203144a886330012189200ac63d000f001c002401380de3a6a007c0052422001a002c00f1d26006c00980951b4a368400a8017000a3b3423084531dee39542a38019083e0d74077806903a21d7c0a48ef9062a269409988c7235d006e0028ecd002e117c7598445002a19b476883c7003238a475180d5003e39fa009c0051d9a005c009845f1d660054767801b1dae39542a3866d1da20f1c76a876f003238a4222841f205238f40719031134a375475180d5181a128c5c1401b82de005200bc0051d9a005472a8547215e3a8c00c8e29006e005a00cce55000a00847664017800a3b3400a841f1caa151c8718e3d215e3a8c0098ed51d9e39fc402807f1cd610345a08eb2802b3954769807500263b5476986031caa001476680151d46072400d80191dae1cc404589711c52033c00b401980263b540e480051d9a106c20986031caa3b3c2a690e31c7a033c08287ed0fca254491a8ec1072e15a400c401b800a117c7664015800a3b3472a80ef00d6004c0028ecd1caa106c6d08da50d2601a43a586af0b2219f2009ce93002638a41078ed3002a39ac73f81c31caa4afc0028ecd1b42369409d80ed1d66106c4d4846d0b0e26f42c58e3d158213fc392804f12e2033c7514015802638a400a8e54802f26f471e4015800a0304766401380261dd47684013841e3b4c20980131cd639fc2bb80f30141004e72a820f1da601d41078ed300263b5c20980051d9a26a474992bf1cfe087c0e18ea306ba0734077801711ae1fbc5a28014802f172431286270ad21c9405683110b4e1822009c6651d2500167498003000a199476b4005800a38f472a80011d9e149c001820f1da61cbc06890e911521fbc01640059caa0014759801324a238a2009ce5500023b3c29384bd0006083c769872f15a2027a002ce550006083c0028ed2800f001c00180131e7e006a009c0070cd6003400586731d2e3a64748866f1cf2409c74f4007801a000c00580110026105c2a180170cf219d41ec8e4d1d363a4474f817d013a1a9c710808b1d1a03bc4e784f902023a3c22283c302a6001a00bc01300060044006800b002e008c0138187004a3aea013cec703323ae2012c413001a002c0c38e511d623adc0b5802115ae048c2608e2510ee3afc71d87e7020602f475040239d323a6c7488b531d1d005e92c80171d323a6c74883a91cc9005e1e9867b0152398472c8e5d1ca6048c72d401380060044006800b1db23b7474a8ec30cf23b6c091867b1dc100462158f3f1cae3b7474a86792336046475a400d80060004006800f1cae3934339818702563942007c0011ca900360008e5501fe000c006800f0cd60f648888edc801f3a6433c86731dd500360018615001a19e476d8eb9082e19640098ec6801b000400683d91f8d003600080032222395a001c003001a002c0088023002e39bc72c8a971d4e3b3c30a84d7001e38b40ae81171d05005e00880170046003400180250016180c00080271ca100ae0e1817e804f000472a8e4b2352070c70d867b256a3982011c003004500960668022802f000c00680171d9e39bc7718e9716e23adc09d8e58802f000472a80e11c990046001800b001a180c0e380170e5e4ad42f38a9712e2233c46880d100ce00444128815004a0284754829b0056000401381f51c3500ae6d38ecf1cb23b8c74b8e411c5a04ec841802b1d6d009674180011c95005e00681c70006002c3018411002e15dc31288d1102a028474180011c9a395433d8e6080473a5c00ec0011c99005e001801702ba3b3a00bc0010049004675380011c9d003e075835d039a08c40a08ff30cf6003a001c00b001a000c25e8011002e00c400e8e5102d2008c750886b0cf600ba00ec4bd082200cc06b92291c960f4c33d8415097a140c30186790aa205a48ed801d0e5e1dbc0a24033a352105470d86790aa238bc8ed8b611c4d00c67598e55005a035c06d80d11c523a8c0268e3c805b48a473f40178006004425e860308221fb43f287e90fd625449198b0702b61fc48848017005a00c454b8ea28063000c7598ec1097a3b5c1af82b71b3e368c1be837f1caa154c03c8e2901ae00c439a872b0cee2384768883510ba25541a48ad309ba018c0308277044900c62a980791c52035c1e58603082213b4222862112e215a40e385211cd500b639791571cfd005e00b87e5085212f4208814b079e00b433d8ebe805b1fac88487e511061fb44438429097a075c293876f025e053c02e4017882212f43f292332352005c713842b2336386a00bc3d30c0610443f287eb221212f491987ed12a2035c0eb8017088a113c5558569005a00c40e386248063058c09e8e76802f035c25e8503082213a40b48e53027a0552008c5031d263a3c1e991a91c42035c00887ed0fd6254488481590cea3a644aa8e65100615a4037801880233a4c8d48e2100de2ca2001c4bd08220de494388690f1a00c474c8e931c9a000c0118e8d002e0042018c41106f24a1c434878d1a4a005e11580170276009672d8e550cea398200bce9901f63a4a008cd25220e40346bf8e4d1cca111494f8e20801b0034019866f002200ec005800d004a00c401980350072))) (q (ReplayFast.packedGroup 3 0x3a5c25e8527078e1e342738871088a254494f800d07b9002e007800b1d3d00460078007000a46a4747400fa422061c0078007000a00248d480db1ca221ac750400f800e00148d4800b1d7e3aec004802b1cf900360e38e6480170024001866300090026003800900160004010400b802a006400540099d2a001400486791db500260078007000a46a475a801b00223b0a003c007001a0014333801c800f004c00f80050012001c00b86631d1e3a5c71080411d3d007e0098007000a197c74c4009800e002400f89df1db5007e0039211002e002475a81871d29006e5198e94802f001c00c8157000900260048017000d) (q (ReplayFast.packedGroup 1 0x4003800523523ae409d8e5a800300240019211001e3a6c0058011001e0024397857500023a3407b80db104e0412000ce4d0aea002439780070002) (ReplayFast.packedGroup 0 0x12000c002865f0002001c775801524223bb2003c0011d32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42232 : (runProg 6 (evenMask 217) (s42232,get4 s42232 0) p42232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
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
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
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
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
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
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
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
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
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
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h68 h70 h71 h85 h108 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u6 (R u4 (R u1 Z36 1) 4) 6)
  have u72 := (R u8 Z353 8)
  have u7 := (R u8 (R u6 (R u4 Z354 4) 6) 8)
  have u16 := (R u8 (R u6 (R u4 Z364 4) 6) 8)
  have u24 := (R u8 (R u6 (R u4 Z365 4) 6) 8)
  have u40 := (R u8 (R u6 (R u4 Z366 4) 6) 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s42232 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3445,(R Z7495 u85 85),(R u1 Z15 1)⟩,⟨(R u120 Z1234 120),Z4296,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u101 Z1901 101),Z5149,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2700,Z6496,Z2700,Z2700⟩⟩,⟨⟨(R u27 Z518 27),Z3663,(R Z7675 u24 24),(R u27 Z518 27)⟩,⟨(R u27 Z1402 27),Z4436,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2203 108),Z5325,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u120 Z2909 120),(R (R (R Z7101 u7 7) u71 71) u85 85),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R (R Z745 u7 7) u16 16),Z3876,(R (R Z745 u7 7) u16 16),(R (R Z745 u7 7) u16 16)⟩,⟨Z1542,Z4580,Z1542,Z1542⟩,⟨Z2381,Z5492,Z2381,Z2381⟩,⟨(R u108 Z3092 108),Z7179,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u91 Z971 91),Z4158,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4910,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2565,Z5835,Z2565,Z2565⟩,⟨Z3251,(R Z7341 u24 24),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3512,Z7526,(R u65 Z31 65)⟩,⟨Z1324,Z4332,Z1324,Z1324⟩,⟨(R Z1957 u70 70),Z5171,(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨(R Z2774 u56 56),(R (R (R Z7041 u7 7) u24 24) u71 71),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z603,Z3724,Z7727,Z603⟩,⟨Z1467,Z4472,Z1467,Z1467⟩,⟨(R u108 Z2263 108),Z5380,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2934 121),(R (R Z7118 u7 7) u71 71),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z809,Z4058,Z809,Z809⟩,⟨(R u27 Z1564 27),Z4614,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2433,Z5574,Z2433,Z2433⟩,⟨(R u121 Z3144 121),Z7205,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z1030,Z4194,Z1030,Z1030⟩,⟨Z1765,Z5072,Z1765,Z1765⟩,⟨Z2590,(R (R (R Z6138 u7 7) u40 40) u71 71),Z2590,Z2590⟩,⟨Z3280,(R Z7405 u16 16),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u2 2) 4),Z3572,(R Z7584 u85 85),(R u4 (R Z165 u2 2) 4)⟩,⟨Z1358,Z4368,Z1358,Z1358⟩,⟨(R u57 Z2067 57),Z5193,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2827 u56 56),(R (R Z7063 u7 7) u71 71),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z668,Z3783,(R Z7773 u40 40),Z668⟩,⟨Z1505,Z4510,Z1505,Z1505⟩,⟨(R u37 Z2291 37),Z5432,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2952 57),(R (R (R Z7137 u7 7) u40 40) u71 71),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4090,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1606,Z4650,Z1606,Z1606⟩,⟨Z2471,Z5693,Z2471,Z2471⟩,⟨Z3186,Z7248,Z3186,Z3186⟩⟩,⟨⟨Z1104,Z4226,Z1104,Z1104⟩,⟨Z1821,Z5092,Z1821,Z1821⟩,⟨Z2642,Z6196,Z2642,Z2642⟩,⟨(R u120 Z3307 120),(R (R Z7425 u16 16) u24 24),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R Z481 u2 2),Z3616,(R Z7629 u85 85),(R Z481 u2 2)⟩,⟨(R u91 Z1385 91),Z4400,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2155 108),Z5282,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u120 Z2892 120),(R (R (R Z7081 u7 7) u16 16) u71 71),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z700,Z3833,Z700,Z700⟩,⟨Z1521,Z4544,Z1521,Z1521⟩,⟨Z2345,Z5471,Z2345,Z2345⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7162 u7 7) u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z926,Z4126,Z926,Z926⟩,⟨Z1648,Z4686,Z1648,Z1648⟩,⟨(R u121 Z2525 121),Z5774,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3205,(R (R Z7294 u16 16) u85 85),Z3205,Z3205⟩⟩,⟨⟨Z1161,Z4264,Z1161,Z1161⟩,⟨(R u37 Z1880 37),Z5113,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2670 u56 56),(R Z6338 u16 16),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3351,(R Z7448 u16 16),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R Z7502 u24 24),(R u65 Z19 65)⟩,⟨(R u120 Z1242 120),Z4308,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u37 Z1910 37),Z5154,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u101 Z2729 101),Z6552,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3670,(R Z7680 u24 24),(R u91 Z544 91)⟩,⟨(R u91 Z1422 91),Z4444,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2251 108),Z5337,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2916 57),(R (R (R Z7105 u7 7) u71 71) u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z754,Z3881,Z754,Z754⟩,⟨Z1546,Z4587,Z1546,Z1546⟩,⟨Z2392,Z5497,Z2392,Z2392⟩,⟨(R u108 Z3098 108),Z7185,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨(R u91 Z982 91),Z4166,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1712,Z5020,Z1712,Z1712⟩,⟨Z2574,Z5854,Z2574,Z2574⟩,⟨Z3260,Z7349,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3524,(R Z7542 u40 40),(R u65 Z69 65)⟩,⟨Z1331,Z4340,Z1331,Z1331⟩,⟨(R u37 Z1972 37),Z5176,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2778,(R (R (R Z7045 u7 7) u40 40) u71 71),Z2778,Z2778⟩⟩,⟨⟨(R Z612 u68 68),Z3749,Z7738,(R Z612 u68 68)⟩,⟨Z1476,Z4480,Z1476,Z1476⟩,⟨(R u108 Z2267 108),Z5388,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2939 121),(R (R Z7124 u7 7) u71 71),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z816,Z4066,Z816,Z816⟩,⟨(R u27 Z1571 27),Z4622,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z5665,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3161,(R Z7216 u85 85),Z3161,Z3161⟩⟩,⟨⟨(R Z1038 u68 68),Z4202,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1788,Z5078,Z1788,Z1788⟩,⟨Z2594,(R (R Z6154 u7 7) u71 71),Z2594,Z2594⟩,⟨(R u120 Z3292 120),(R (R (R Z7411 u16 16) u24 24) u85 85),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨Z406,Z3578,(R Z7592 u85 85),Z406⟩,⟨(R u27 Z1371 27),Z4376,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2138 u44 44),Z5213,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u120 Z2834 120),(R (R (R Z7068 u7 7) u16 16) u71 71),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u6 Z676 6),Z3789,(R Z7807 u40 40),(R u6 Z676 6)⟩,⟨Z1509,Z4518,Z1509,Z1509⟩,⟨(R u101 Z2311 101),Z5447,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2956 57),(R (R Z7142 u7 7) u71 71),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z894,Z4098,Z894,Z894⟩,⟨(R (R Z1630 u16 16) u24 24),Z4662,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2475,Z5705,Z2475,Z2475⟩,⟨Z3193,(R Z7257 u40 40),Z3193,Z3193⟩⟩,⟨⟨(R u6 Z1115 6),Z4234,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨Z1845,Z5096,Z1845,Z1845⟩,⟨Z2647,(R Z6234 u16 16),Z2647,Z2647⟩,⟨Z3313,(R (R Z7431 u16 16) u24 24),Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z497,Z3632,(R (R Z7644 u24 24) u40 40),Z497⟩,⟨(R u91 Z1390 91),Z4412,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2159 108),Z5301,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u120 Z2896 120),(R (R Z7086 u7 7) u71 71),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z707,Z3858,Z707,Z707⟩,⟨Z1530,Z4552,Z1530,Z1530⟩,⟨Z2351,Z5475,Z2351,Z2351⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7166 u7 7) u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z931,Z4134,Z931,Z931⟩,⟨Z1652,Z4698,Z1652,Z1652⟩,⟨Z2541,Z5782,Z2541,Z2541⟩,⟨Z3209,(R Z7298 u16 16),Z3209,Z3209⟩⟩,⟨⟨(R (R Z1173 u7 7) u24 24),Z4272,(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5127,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2677,Z6364,Z2677,Z2677⟩,⟨Z3375,(R Z7455 u16 16),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,Z7512,(R u65 Z23 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4316,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 (R u6 Z1914 6) 37),Z5159,(R u37 (R u6 Z1914 6) 37),(R u37 (R u6 Z1914 6) 37)⟩,⟨(R u101 Z2740 101),(R Z6614 u40 40),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3712,Z7688,(R u91 Z557 91)⟩,⟨(R u91 Z1426 91),Z4452,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2255 108),Z5357,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2925 57),(R (R (R Z7109 u7 7) u24 24) u71 71),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z772 u71 71),Z3885,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1550,Z4594,Z1550,Z1550⟩,⟨Z2414,Z5506,Z2414,Z2414⟩,⟨(R u57 Z3110 57),(R Z7191 u16 16),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u4 Z999 4),Z4178,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R Z1737 u2 2),Z5061,(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨Z2581,Z5861,Z2581,Z2581⟩,⟨Z3265,Z7365,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3539,(R (R Z7567 u24 24) u85 85),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1350,Z4348,Z1350,Z1350⟩,⟨(R u101 Z1995 101),Z5181,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2790 120),(R (R Z7050 u7 7) u71 71),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z634,Z3758,(R Z7746 u40 40),Z634⟩,⟨Z1496,Z4490,Z1496,Z1496⟩,⟨(R u108 Z2271 108),Z5405,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2943 121),(R (R Z7128 u7 7) u71 71),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4074,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1585 91),Z4630,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2462 108),Z5673,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3173,(R Z7228 u24 24),Z3173,Z3173⟩⟩,⟨⟨Z1044,Z4210,Z1044,Z1044⟩,⟨Z1801,Z5083,Z1801,Z1801⟩,⟨Z2616,(R (R Z6162 u7 7) u71 71),Z2616,Z2616⟩,⟨Z3297,(R (R Z7417 u16 16) u85 85),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z443 65),Z3593,(R (R Z7597 u40 40) u85 85),(R u65 Z443 65)⟩,⟨(R u27 Z1377 27),Z4384,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2143 u44 44),Z5219,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u120 Z2840 120),(R (R (R Z7072 u7 7) u16 16) u71 71),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u6 Z680 6),Z3813,Z7836,(R u6 Z680 6)⟩,⟨Z1513,Z4526,Z1513,Z1513⟩,⟨(R u101 Z2320 101),Z5462,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2976 121),(R (R (R Z7148 u7 7) u40 40) u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z906 u2 2),Z4110,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1635,Z4668,Z1635,Z1635⟩,⟨(R u108 Z2479 108),Z5759,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3197,(R Z7266 u40 40),Z3197,Z3197⟩⟩,⟨⟨Z1136,Z4248,Z1136,Z1136⟩,⟨(R u108 Z1852 108),Z5103,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2655,Z6276,Z2655,Z2655⟩,⟨Z3326,(R Z7438 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z504,Z3639,(R Z7650 u24 24),Z504⟩,⟨Z1394,Z4420,Z1394,Z1394⟩,⟨Z2170,Z5315,Z2170,Z2170⟩,⟨(R u120 Z2900 120),(R (R Z7091 u7 7) u71 71),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z716,Z3862,Z716,Z716⟩,⟨Z1534,Z4560,Z1534,Z1534⟩,⟨Z2368,Z5480,Z2368,Z2368⟩,⟨Z3052,(R (R Z7170 u7 7) u71 71),Z3052,Z3052⟩⟩,⟨⟨Z935,Z4142,Z935,Z935⟩,⟨Z1656,Z4706,Z1656,Z1656⟩,⟨Z2548,Z5796,Z2548,Z2548⟩,⟨Z3220,(R Z7303 u16 16),Z3220,Z3220⟩⟩,⟨⟨(R Z1196 u85 85),Z4280,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1892 101),Z5132,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2684 120),(R Z6438 u85 85),(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3415,(R Z7475 u16 16),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3496,Z7519,(R u65 Z27 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4324,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z1934 101),Z5164,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2760,(R (R Z7037 u7 7) u71 71),Z2760,Z2760⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3718,Z7695,(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1430 91),Z4464,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2259 108),Z5375,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2930 121),(R (R (R Z7114 u7 7) u24 24) u71 71),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4050,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u27 Z1554 27),Z4602,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2429,Z5530,Z2429,Z2429⟩,⟨(R u121 Z3136 121),(R Z7198 u16 16),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z1019,Z4186,Z1019,Z1019⟩,⟨Z1760,Z5066,Z1760,Z1760⟩,⟨Z2586,(R (R (R Z6124 u7 7) u24 24) u71 71),Z2586,Z2586⟩,⟨Z3271,(R (R Z7398 u16 16) u85 85),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3566,(R (R Z7574 u24 24) u85 85),(R u8 (R u4 Z158 4) 8)⟩,⟨Z1354,Z4360,Z1354,Z1354⟩,⟨(R u120 Z2045 120),Z5186,(R u120 Z2045 120),(R u120 Z2045 120)⟩,⟨Z2797,(R (R (R Z7056 u7 7) u24 24) u71 71),Z2797,Z2797⟩⟩,⟨⟨(R Z643 u5 5),Z3763,Z7759,(R Z643 u5 5)⟩,⟨Z1501,Z4502,Z1501,Z1501⟩,⟨(R u108 Z2275 108),Z5410,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z2948 57),(R (R Z7133 u7 7) u71 71),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z829 u72 72),Z4082,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1592 91),Z4642,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2466 108),Z5678,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3179,Z7238,Z3179,Z3179⟩⟩,⟨⟨Z1100,Z4218,Z1100,Z1100⟩,⟨Z1814,Z5088,Z1814,Z1814⟩,⟨Z2630,(R Z6182 u85 85),Z2630,Z2630⟩,⟨Z3303,(R (R Z7421 u16 16) u85 85),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z471,Z3603,(R Z7623 u85 85),Z471⟩,⟨(R u91 Z1381 91),Z4392,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2148,Z5249,Z2148,Z2148⟩,⟨(R u120 Z2887 120),(R (R (R Z7077 u7 7) u16 16) u71 71),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z690,Z3818,Z7848,Z690⟩,⟨Z1517,Z4532,Z1517,Z1517⟩,⟨Z2332,Z5466,Z2332,Z2332⟩,⟨(R u121 Z2980 121),(R (R Z7158 u7 7) u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z920,Z4118,Z920,Z920⟩,⟨Z1642,Z4674,Z1642,Z1642⟩,⟨(R u57 Z2490 57),Z5768,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3201,Z7283,Z3201,Z3201⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4256,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u108 Z1861 108),Z5108,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2662,(R Z6308 u16 16),Z2662,Z2662⟩,⟨Z3335,(R Z7442 u16 16),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z509,Z3645,(R (R Z7663 u24 24) u40 40),Z509⟩,⟨(R u27 Z1398 27),Z4428,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2194 u44 44),Z5320,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u120 Z2904 120),(R (R (R (R Z7095 u7 7) u24 24) u71 71) u85 85),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R Z722 u70 70),Z3868,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1538,Z4568,Z1538,Z1538⟩,⟨Z2377,Z5487,Z2377,Z2377⟩,⟨(R Z3075 u44 44),Z7174,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u27 Z954 27),Z4150,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4726,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2557,Z5816,Z2557,Z2557⟩,⟨Z3236,(R (R Z7320 u24 24) u85 85),Z3236,Z3236⟩⟩,⟨⟨(R (R Z1200 u71 71) u85 85),Z4288,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u101 Z1896 101),Z5137,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2690 120),(R Z6480 u24 24),(R u120 Z2690 120),(R u120 Z2690 120)⟩,⟨Z3434,(R Z7487 u16 16),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3446,(R Z7497 u85 85),(R u1 Z16 1)⟩,⟨(R u120 Z1236 120),Z4302,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u101 Z1902 101),Z5150,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u37 Z2703 37),Z6516,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3665,(R Z7676 u24 24),(R u27 Z522 27)⟩,⟨(R u27 Z1403 27),Z4438,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2205 108),Z5326,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u120 Z2910 120),(R (R (R Z7102 u7 7) u71 71) u85 85),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R Z747 u16 16),Z3878,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1543,Z4582,Z1543,Z1543⟩,⟨Z2382,Z5493,Z2382,Z2382⟩,⟨(R u108 Z3094 108),(R Z7180 u40 40),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u91 Z977 91),Z4160,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4920,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2566,Z5837,Z2566,Z2566⟩,⟨Z3257,Z7343,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3515,Z7527,(R u65 Z32 65)⟩,⟨Z1328,Z4334,Z1328,Z1328⟩,⟨Z1958,Z5172,Z1958,Z1958⟩,⟨(R Z2775 u56 56),(R (R Z7042 u7 7) u71 71),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u108 Z604 108),Z3742,(R Z7733 u40 40),(R u108 Z604 108)⟩,⟨Z1468,Z4474,Z1468,Z1468⟩,⟨(R u108 Z2264 108),Z5381,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2935 121),(R (R (R Z7120 u7 7) u40 40) u71 71),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z810,Z4060,Z810,Z810⟩,⟨(R u27 Z1565 27),Z4616,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2434,Z5587,Z2434,Z2434⟩,⟨Z3155,Z7209,Z3155,Z3155⟩⟩,⟨⟨Z1033,Z4196,Z1033,Z1033⟩,⟨Z1771,Z5073,Z1771,Z1771⟩,⟨Z2591,(R (R (R Z6139 u7 7) u40 40) u71 71),Z2591,Z2591⟩,⟨Z3283,(R Z7406 u16 16),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3574,(R Z7585 u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1363 27),Z4370,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2112,Z5199,Z2112,Z2112⟩,⟨(R Z2829 u56 56),(R (R Z7064 u7 7) u71 71),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z669,Z3784,(R Z7775 u40 40),Z669⟩,⟨Z1506,Z4512,Z1506,Z1506⟩,⟨(R u101 Z2304 101),Z5443,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2953 57),(R (R Z7139 u7 7) u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z878 u85 85),Z4092,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R Z1627 u16 16) u24 24),Z4652,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u108 Z2472 108),Z5695,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3187,Z7251,Z3187,Z3187⟩⟩,⟨⟨(R u6 Z1105 6),Z4228,(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨(R u4 Z1822 4),Z5093,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2644,Z6216,Z2644,Z2644⟩,⟨(R u120 Z3308 120),(R (R (R Z7426 u16 16) u24 24) u40 40),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R Z484 u2 2),Z3618,(R Z7633 u24 24),(R Z484 u2 2)⟩,⟨(R u91 Z1387 91),Z4402,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2156 108),Z5283,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u120 Z2893 120),(R (R (R Z7082 u7 7) u71 71) u85 85),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z701,Z3835,Z701,Z701⟩,⟨Z1527,Z4546,Z1527,Z1527⟩,⟨Z2346,Z5472,Z2346,Z2346⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7163 u7 7) u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z927,Z4128,Z927,Z927⟩,⟨Z1649,Z4688,Z1649,Z1649⟩,⟨(R u121 Z2529 121),Z5776,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3206,(R (R Z7295 u16 16) u24 24),Z3206,Z3206⟩⟩,⟨⟨Z1163,Z4266,Z1163,Z1163⟩,⟨(R u37 Z1882 37),Z5114,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2672 u56 56),(R Z6340 u16 16),(R Z2672 u56 56),(R Z2672 u56 56)⟩,⟨Z3359,(R Z7449 u16 16),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R Z7506 u24 24),(R u65 Z20 65)⟩,⟨(R u120 Z1245 120),Z4310,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u37 Z1911 37),Z5155,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u101 Z2732 101),Z6556,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3707,(R Z7682 u24 24),(R u91 Z548 91)⟩,⟨(R u91 Z1423 91),Z4446,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2252 108),Z5341,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2917 57),(R (R (R Z7106 u7 7) u71 71) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z757,Z3882,Z757,Z757⟩,⟨Z1547,Z4588,Z1547,Z1547⟩,⟨Z2401,Z5498,Z2401,Z2401⟩,⟨Z3100,(R Z7188 u16 16),Z3100,Z3100⟩⟩,⟨⟨Z985,Z4168,Z985,Z985⟩,⟨Z1726,Z5057,Z1726,Z1726⟩,⟨Z2577,Z5855,Z2577,Z2577⟩,⟨Z3262,Z7356,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3530,(R Z7543 u40 40),(R u65 Z70 65)⟩,⟨Z1344,Z4342,Z1344,Z1344⟩,⟨(R u101 Z1985 101),Z5177,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R Z2779 u56 56),(R (R Z7047 u7 7) u71 71),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z618,Z3750,(R Z7742 u40 40),Z618⟩,⟨Z1483,Z4482,Z1483,Z1483⟩,⟨(R u108 Z2268 108),Z5397,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2940 121),(R (R Z7125 u7 7) u71 71),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z819,Z4068,Z819,Z819⟩,⟨(R u27 Z1572 27),Z4624,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2458 u16 16) u44 44),Z5669,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3166,(R Z7217 u85 85),Z3166,Z3166⟩⟩,⟨⟨(R Z1039 u68 68),Z4204,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1798,Z5079,Z1798,Z1798⟩,⟨Z2597,(R (R Z6156 u7 7) u71 71),Z2597,Z2597⟩,⟨Z3293,(R (R Z7412 u16 16) u85 85),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3579,(R Z7593 u85 85),(R u1 Z411 1)⟩,⟨(R u27 Z1372 27),Z4378,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2139 u44 44),Z5214,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u120 Z2837 120),(R (R (R (R Z7069 u7 7) u16 16) u71 71) u85 85),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z677,Z3792,(R Z7812 u40 40),Z677⟩,⟨Z1510,Z4520,Z1510,Z1510⟩,⟨(R u101 Z2313 101),Z5448,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2973 121),(R (R Z7144 u7 7) u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z896,Z4100,Z896,Z896⟩,⟨(R (R Z1631 u16 16) u24 24),Z4664,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2476,Z5707,Z2476,Z2476⟩,⟨Z3194,Z7259,Z3194,Z3194⟩⟩,⟨⟨(R Z1117 u24 24),Z4242,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u108 Z1846 108),Z5097,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2649,(R Z6248 u24 24),Z2649,Z2649⟩,⟨Z3317,(R (R Z7432 u16 16) u24 24),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z498,Z3633,(R Z7646 u24 24),Z498⟩,⟨(R u91 Z1391 91),Z4414,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2160,Z5305,Z2160,Z2160⟩,⟨(R u120 Z2897 120),(R (R (R Z7087 u7 7) u40 40) u71 71),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z709,Z3859,Z709,Z709⟩,⟨Z1531,Z4554,Z1531,Z1531⟩,⟨Z2353,Z5476,Z2353,Z2353⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7167 u7 7) u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z932,Z4136,Z932,Z932⟩,⟨Z1653,Z4700,Z1653,Z1653⟩,⟨Z2544,Z5786,Z2544,Z2544⟩,⟨Z3210,(R (R Z7299 u16 16) u40 40),Z3210,Z3210⟩⟩,⟨⟨(R Z1174 u7 7),Z4274,(R Z1174 u7 7),(R Z1174 u7 7)⟩,⟨(R u101 Z1889 101),Z5128,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2678 120),Z6390,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3376,(R Z7457 u16 16),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,Z7516,(R u65 Z24 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4318,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 (R u6 Z1915 6) 37),Z5160,(R u37 (R u6 Z1915 6) 37),(R u37 (R u6 Z1915 6) 37)⟩,⟨(R Z2748 u85 85),Z6676,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z560,Z3713,Z7691,Z560⟩,⟨(R u91 Z1427 91),Z4458,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2256 108),Z5360,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2926 57),(R (R (R (R Z7110 u7 7) u24 24) u40 40) u71 71),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z773,Z3886,Z773,Z773⟩,⟨Z1551,Z4596,Z1551,Z1551⟩,⟨Z2415,Z5507,Z2415,Z2415⟩,⟨(R u57 Z3112 57),(R Z7192 u16 16),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u4 Z1005 4),Z4180,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1750,Z5063,Z1750,Z1750⟩,⟨Z2582,Z5862,Z2582,Z2582⟩,⟨Z3267,Z7383,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,(R (R Z7568 u24 24) u85 85),(R u65 Z129 65)⟩,⟨Z1351,Z4350,Z1351,Z1351⟩,⟨(R u101 Z1996 101),Z5182,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2791 120),(R (R Z7051 u7 7) u71 71),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R Z639 u5 5),Z3759,Z7755,(R Z639 u5 5)⟩,⟨(R Z1498 u85 85),Z4492,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2272 108),Z5406,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2945 121),(R (R (R Z7129 u7 7) u40 40) u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z826,Z4076,Z826,Z826⟩,⟨(R u91 Z1586 91),Z4632,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2463,Z5674,Z2463,Z2463⟩,⟨Z3174,(R Z7232 u24 24),Z3174,Z3174⟩⟩,⟨⟨(R Z1065 u5 5),Z4212,(R Z1065 u5 5),(R Z1065 u5 5)⟩,⟨Z1811,Z5085,Z1811,Z1811⟩,⟨Z2618,(R Z6176 u16 16),Z2618,Z2618⟩,⟨(R u120 Z3299 120),(R (R Z7418 u16 16) u85 85),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z450 65),Z3594,(R Z7601 u85 85),(R u65 Z450 65)⟩,⟨(R u91 Z1378 91),Z4386,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2144 108),Z5220,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u120 Z2841 120),(R (R (R Z7073 u7 7) u16 16) u71 71),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z681,Z3814,Z7844,Z681⟩,⟨Z1514,Z4527,Z1514,Z1514⟩,⟨(R u101 Z2322 101),Z5463,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2977 121),(R (R (R Z7149 u7 7) u40 40) u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z909 u2 2),Z4112,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1636,Z4670,Z1636,Z1636⟩,⟨(R u108 Z2480 108),Z5760,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3198,Z7278,Z3198,Z3198⟩⟩,⟨⟨Z1139,Z4250,Z1139,Z1139⟩,⟨(R u108 Z1855 108),Z5105,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2656,(R (R Z6298 u16 16) u85 85),Z2656,Z2656⟩,⟨Z3327,(R Z7439 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z506,Z3641,(R Z7651 u24 24),Z506⟩,⟨(R u27 Z1395 27),Z4422,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2181,Z5317,Z2181,Z2181⟩,⟨(R u120 Z2901 120),(R (R Z7092 u7 7) u71 71),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R Z718 u70 70),Z3863,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1535,Z4562,Z1535,Z1535⟩,⟨Z2371,Z5481,Z2371,Z2371⟩,⟨Z3070,(R (R Z7171 u7 7) u71 71),Z3070,Z3070⟩⟩,⟨⟨Z936,Z4144,Z936,Z936⟩,⟨Z1657,Z4708,Z1657,Z1657⟩,⟨Z2551,Z5800,Z2551,Z2551⟩,⟨Z3232,(R Z7304 u16 16),Z3232,Z3232⟩⟩,⟨⟨(R (R Z1197 u71 71) u85 85),Z4282,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u101 Z1893 101),Z5133,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2685 120),(R (R Z6462 u24 24) u40 40),(R u120 Z2685 120),(R u120 Z2685 120)⟩,⟨Z3417,(R Z7477 u16 16),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3508,Z7522,(R u65 Z28 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4326,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z1936 101),Z5165,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2762,(R (R (R Z7038 u7 7) u16 16) u71 71),Z2762,Z2762⟩⟩,⟨⟨Z592,Z3719,Z7696,Z592⟩,⟨Z1447,Z4466,Z1447,Z1447⟩,⟨(R u108 Z2260 108),Z5376,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2931 121),(R (R (R Z7115 u7 7) u24 24) u71 71),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z804,Z4052,Z804,Z804⟩,⟨(R u27 Z1558 27),Z4604,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2430,Z5548,Z2430,Z2430⟩,⟨(R u121 Z3137 121),(R Z7199 u16 16),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z1022,Z4188,Z1022,Z1022⟩,⟨Z1761,Z5067,Z1761,Z1761⟩,⟨Z2587,(R (R Z6130 u7 7) u71 71),Z2587,Z2587⟩,⟨Z3274,(R (R Z7399 u16 16) u24 24),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3568,(R (R Z7575 u24 24) u85 85),(R u8 (R u4 Z159 4) 8)⟩,⟨Z1355,Z4362,Z1355,Z1355⟩,⟨(R u120 Z2049 120),Z5190,(R u120 Z2049 120),(R u120 Z2049 120)⟩,⟨Z2804,(R (R Z7058 u7 7) u71 71),Z2804,Z2804⟩⟩,⟨⟨Z647,Z3776,Z7762,Z647⟩,⟨Z1502,Z4504,Z1502,Z1502⟩,⟨Z2276,Z5411,Z2276,Z2276⟩,⟨(R u57 Z2949 57),(R (R Z7134 u7 7) u71 71),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z830,Z4084,Z830,Z830⟩,⟨(R u91 Z1596 91),Z4644,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2467 108),Z5679,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3180,Z7242,Z3180,Z3180⟩⟩,⟨⟨(R u6 Z1101 6),Z4220,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨Z1815,Z5089,Z1815,Z1815⟩,⟨Z2632,(R Z6188 u24 24),Z2632,Z2632⟩,⟨(R u120 Z3304 120),(R (R Z7422 u16 16) u85 85),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨Z472,Z3613,(R Z7624 u85 85),Z472⟩,⟨(R u91 Z1382 91),Z4394,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2150,Z5256,Z2150,Z2150⟩,⟨(R u120 Z2888 120),(R (R (R Z7078 u7 7) u16 16) u71 71),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u6 Z691 6),Z3823,Z7850,(R u6 Z691 6)⟩,⟨Z1518,Z4534,Z1518,Z1518⟩,⟨Z2333,Z5467,Z2333,Z2333⟩,⟨(R u121 Z2981 121),(R (R Z7159 u7 7) u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z922,Z4120,Z922,Z922⟩,⟨Z1644,Z4676,Z1644,Z1644⟩,⟨(R u57 Z2493 57),Z5771,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3202,Z7286,Z3202,Z3202⟩⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z4258,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R Z1867 u68 68),Z5109,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2663,(R Z6328 u16 16),Z2663,Z2663⟩,⟨Z3337,(R Z7443 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z510,Z3649,(R (R Z7664 u24 24) u40 40),Z510⟩,⟨(R u27 Z1399 27),Z4430,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2195 u44 44),Z5321,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u120 Z2905 120),(R (R (R Z7096 u7 7) u71 71) u85 85),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R Z723 u70 70),Z3873,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1539,Z4570,Z1539,Z1539⟩,⟨Z2378,Z5488,Z2378,Z2378⟩,⟨(R Z3076 u44 44),(R Z7176 u24 24),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u91 Z964 91),Z4152,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4728,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2560,Z5821,Z2560,Z2560⟩,⟨Z3237,(R Z7321 u85 85),Z3237,Z3237⟩⟩,⟨⟨Z1229,Z4290,Z1229,Z1229⟩,⟨(R u101 Z1897 101),Z5139,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 Z2691 120),(R Z6488 u24 24),(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3437,(R (R Z7489 u24 24) u85 85),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3447,(R Z7498 u85 85),(R u1 Z17 1)⟩,⟨Z1238,Z4304,Z1238,Z1238⟩,⟨(R u101 Z1903 101),Z5151,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u37 Z2710 37),Z6536,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3666,(R Z7677 u24 24),(R u27 Z531 27)⟩,⟨(R u27 Z1404 27),Z4440,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2222,Z5330,Z2222,Z2222⟩,⟨(R u120 Z2911 120),(R (R (R Z7103 u7 7) u71 71) u85 85),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z3879,(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨Z1544,Z4584,Z1544,Z1544⟩,⟨Z2388,Z5494,Z2388,Z2388⟩,⟨(R u108 Z3095 108),Z7182,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R u91 Z979 91),Z4162,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4980,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2570,Z5841,Z2570,Z2570⟩,⟨Z3258,Z7347,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3517,Z7528,(R u65 Z33 65)⟩,⟨Z1329,Z4336,Z1329,Z1329⟩,⟨(R u37 Z1969 37),Z5173,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2776 u56 56),(R (R Z7043 u7 7) u71 71),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u108 Z607 108),Z3746,Z7735,(R u108 Z607 108)⟩,⟨Z1469,Z4476,Z1469,Z1469⟩,⟨(R u108 Z2265 108),Z5383,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2936 121),(R (R Z7122 u7 7) u71 71),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z813,Z4062,Z813,Z813⟩,⟨(R u27 Z1566 27),Z4618,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2435,Z5599,Z2435,Z2435⟩,⟨Z3158,Z7211,Z3158,Z3158⟩⟩,⟨⟨(R Z1036 u68 68),Z4198,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1773,Z5074,Z1773,Z1773⟩,⟨Z2592,(R (R (R Z6140 u7 7) u40 40) u71 71),Z2592,Z2592⟩,⟨(R Z3285 u56 56),(R Z7407 u16 16),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u8 (R u6 Z261 6) 8),Z3575,(R Z7588 u85 85),(R u8 (R u6 Z261 6) 8)⟩,⟨(R u27 Z1365 27),Z4372,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2117,Z5206,Z2117,Z2117⟩,⟨(R Z2830 u56 56),(R (R Z7065 u7 7) u71 71),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z670,Z3786,Z7793,Z670⟩,⟨Z1507,Z4514,Z1507,Z1507⟩,⟨(R u101 Z2307 101),Z5444,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2954 57),(R (R Z7140 u7 7) u71 71),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z883,Z4094,Z883,Z883⟩,⟨(R Z1628 u24 24),Z4654,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u108 Z2473 108),Z5696,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3188,Z7253,Z3188,Z3188⟩⟩,⟨⟨(R u6 Z1112 6),Z4230,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u4 Z1828 4),Z5094,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2645,Z6222,Z2645,Z2645⟩,⟨Z3309,(R (R Z7428 u16 16) u24 24),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R Z485 u2 2),Z3619,(R Z7640 u24 24),(R Z485 u2 2)⟩,⟨(R u91 Z1388 91),Z4404,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2157 108),Z5290,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u120 Z2894 120),(R (R (R Z7083 u7 7) u24 24) u71 71),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z703,Z3841,Z703,Z703⟩,⟨Z1528,Z4548,Z1528,Z1528⟩,⟨Z2348,Z5473,Z2348,Z2348⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7164 u7 7) u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z929,Z4130,Z929,Z929⟩,⟨Z1650,Z4690,Z1650,Z1650⟩,⟨(R u121 Z2532 121),Z5778,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3207,(R Z7296 u16 16),Z3207,Z3207⟩⟩,⟨⟨(R (R Z1169 u7 7) u24 24),Z4268,(R (R Z1169 u7 7) u24 24),(R (R Z1169 u7 7) u24 24)⟩,⟨(R u37 Z1883 37),Z5115,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 Z2674 120),(R Z6350 u85 85),(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3372,(R Z7450 u16 16),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R Z7508 u24 24),(R u65 Z21 65)⟩,⟨(R Z1248 u72 72),Z4312,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 (R u6 Z1912 6) 37),Z5156,(R u37 (R u6 Z1912 6) 37),(R u37 (R u6 Z1912 6) 37)⟩,⟨(R u101 Z2734 101),Z6564,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3708,(R Z7683 u24 24),(R u91 Z550 91)⟩,⟨(R u91 Z1424 91),Z4448,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2253 108),Z5354,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2918 57),(R (R (R Z7107 u7 7) u24 24) u71 71),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z760,Z3883,Z760,Z760⟩,⟨Z1548,Z4590,Z1548,Z1548⟩,⟨Z2403,Z5500,Z2403,Z2403⟩,⟨Z3105,(R (R Z7189 u16 16) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z989,Z4170,Z989,Z989⟩,⟨(R Z1734 u2 2),Z5058,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2579,Z5856,Z2579,Z2579⟩,⟨Z3263,Z7357,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,Z7553,(R u65 Z71 65)⟩,⟨Z1345,Z4344,Z1345,Z1345⟩,⟨(R u101 Z1986 101),Z5178,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u120 Z2780 120),(R (R Z7048 u7 7) u71 71),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z621,Z3752,(R Z7744 u40 40),Z621⟩,⟨(R Z1494 u85 85),Z4486,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2269 108),Z5401,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2941 121),(R (R Z7126 u7 7) u71 71),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z822,Z4070,Z822,Z822⟩,⟨(R u91 Z1580 91),Z4626,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),Z5670,(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,⟨Z3169,(R Z7221 u85 85),Z3169,Z3169⟩⟩,⟨⟨(R Z1040 u68 68),Z4206,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1799,Z5081,Z1799,Z1799⟩,⟨Z2598,(R (R Z6158 u7 7) u71 71),Z2598,Z2598⟩,⟨Z3294,(R (R Z7414 u16 16) u85 85),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z3589,(R Z7594 u85 85),(R u65 Z437 65)⟩,⟨(R u27 Z1374 27),Z4380,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2140 u44 44),Z5215,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u120 Z2838 120),(R (R (R (R Z7070 u7 7) u16 16) u24 24) u71 71),(R u120 Z2838 120),(R u120 Z2838 120)⟩⟩,⟨⟨Z678,Z3799,(R Z7816 u40 40),Z678⟩,⟨Z1511,Z4522,Z1511,Z1511⟩,⟨(R u101 Z2316 101),Z5451,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2974 121),(R (R (R Z7146 u7 7) u40 40) u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z898,Z4102,Z898,Z898⟩,⟨(R (R Z1632 u16 16) u24 24),Z4666,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2477,Z5716,Z2477,Z2477⟩,⟨Z3195,Z7261,Z3195,Z3195⟩⟩,⟨⟨Z1132,Z4244,Z1132,Z1132⟩,⟨Z1847,Z5099,Z1847,Z1847⟩,⟨Z2650,Z6254,Z2650,Z2650⟩,⟨Z3321,(R Z7434 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z499,Z3635,(R Z7648 u24 24),Z499⟩,⟨(R u91 Z1392 91),Z4416,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2161,Z5310,Z2161,Z2161⟩,⟨(R u120 Z2898 120),(R (R Z7089 u7 7) u71 71),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z710,Z3860,Z710,Z710⟩,⟨Z1532,Z4556,Z1532,Z1532⟩,⟨Z2354,Z5478,Z2354,Z2354⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7168 u7 7) u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z933,Z4138,Z933,Z933⟩,⟨Z1654,Z4702,Z1654,Z1654⟩,⟨Z2545,Z5787,Z2545,Z2545⟩,⟨Z3211,(R Z7301 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z1181,Z4276,Z1181,Z1181⟩,⟨(R u101 Z1890 101),Z5129,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2679 120),(R Z6406 u85 85),(R u120 Z2679 120),(R u120 Z2679 120)⟩,⟨Z3378,(R Z7460 u16 16),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,Z7517,(R u65 Z25 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4320,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1932 101),Z5162,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2753,Z6684,Z2753,Z2753⟩⟩,⟨⟨Z565,Z3715,Z7693,Z565⟩,⟨(R u91 Z1428 91),Z4460,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2257 108),Z5361,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2927 57),(R (R (R Z7112 u7 7) u24 24) u71 71),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z774 u71 71),Z3891,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1552,Z4598,Z1552,Z1552⟩,⟨Z2418,Z5508,Z2418,Z2418⟩,⟨(R u57 Z3118 57),(R (R Z7194 u16 16) u40 40),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z1011 u24 24),Z4182,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1752,Z5064,Z1752,Z1752⟩,⟨Z2583,(R (R (R Z6109 u7 7) u16 16) u71 71),Z2583,Z2583⟩,⟨Z3268,Z7384,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3563,(R (R Z7572 u24 24) u85 85),(R u65 Z130 65)⟩,⟨Z1352,Z4352,Z1352,Z1352⟩,⟨(R u101 Z1998 101),Z5184,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2792 120),(R (R Z7052 u7 7) u71 71),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R Z640 u5 5),Z3760,Z7756,(R Z640 u5 5)⟩,⟨(R Z1499 u85 85),Z4494,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2273 108),Z5407,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2946,(R (R Z7131 u7 7) u71 71),Z2946,Z2946⟩⟩,⟨⟨(R Z827 u72 72),Z4078,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1590 91),Z4638,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2464,Z5675,Z2464,Z2464⟩,⟨Z3175,(R Z7234 u24 24),Z3175,Z3175⟩⟩,⟨⟨(R Z1067 u5 5),Z4214,(R Z1067 u5 5),(R Z1067 u5 5)⟩,⟨Z1812,Z5086,Z1812,Z1812⟩,⟨Z2619,Z6178,Z2619,Z2619⟩,⟨Z3300,(R (R Z7419 u16 16) u85 85),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z455,Z3595,(R (R Z7609 u40 40) u85 85),Z455⟩,⟨(R u91 Z1379 91),Z4388,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2145 108),Z5221,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2858,(R (R (R (R Z7074 u7 7) u16 16) u40 40) u71 71),Z2858,Z2858⟩⟩,⟨⟨(R u6 Z688 6),Z3816,Z7845,(R u6 Z688 6)⟩,⟨Z1515,Z4528,Z1515,Z1515⟩,⟨Z2325,Z5464,Z2325,Z2325⟩,⟨(R u121 Z2978 121),(R (R (R Z7150 u7 7) u40 40) u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z914,Z4114,Z914,Z914⟩,⟨Z1640,Z4671,Z1640,Z1640⟩,⟨Z2485,Z5766,Z2485,Z2485⟩,⟨Z3199,Z7279,Z3199,Z3199⟩⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z4252,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1856,Z5106,Z1856,Z1856⟩,⟨Z2657,(R (R Z6301 u16 16) u24 24),Z2657,Z2657⟩,⟨Z3331,(R Z7440 u16 16),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z507,Z3642,(R Z7654 u24 24),Z507⟩,⟨(R u27 Z1396 27),Z4424,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2191 u44 44),Z5318,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u120 Z2902 120),(R (R Z7093 u7 7) u71 71),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R Z719 u70 70),Z3864,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1536,Z4564,Z1536,Z1536⟩,⟨Z2374,Z5485,Z2374,Z2374⟩,⟨(R Z3073 u44 44),(R (R Z7172 u7 7) u71 71),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u27 Z941 27),Z4146,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1658,Z4722,Z1658,Z1658⟩,⟨Z2553,Z5805,Z2553,Z2553⟩,⟨Z3233,Z7309,Z3233,Z3233⟩⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z4284,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u101 Z1894 101),Z5135,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2686 120),(R Z6472 u24 24),(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3432,(R Z7479 u16 16),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3509,(R Z7523 u40 40),(R u65 Z29 65)⟩,⟨Z1307,Z4328,Z1307,Z1307⟩,⟨(R u101 Z1937 101),Z5169,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2770,(R (R Z7039 u7 7) u71 71),Z2770,Z2770⟩⟩,⟨⟨(R u108 Z595 108),Z3721,Z7719,(R u108 Z595 108)⟩,⟨Z1455,Z4468,Z1455,Z1455⟩,⟨(R u108 Z2261 108),Z5377,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2932 121),(R (R (R Z7116 u7 7) u24 24) u71 71),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z806,Z4054,Z806,Z806⟩,⟨(R u27 Z1559 27),Z4610,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2431,Z5550,Z2431,Z2431⟩,⟨(R u121 Z3138 121),(R Z7203 u24 24),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z1026,Z4190,Z1026,Z1026⟩,⟨Z1762,Z5070,Z1762,Z1762⟩,⟨Z2588,(R (R Z6134 u7 7) u71 71),Z2588,Z2588⟩,⟨Z3276,(R Z7400 u16 16),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3569,(R (R Z7576 u24 24) u85 85),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1356,Z4364,Z1356,Z1356⟩,⟨(R u120 Z2054 120),Z5191,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨Z2806,(R (R (R Z7060 u7 7) u40 40) u71 71),Z2806,Z2806⟩⟩,⟨⟨Z665,Z3778,Z7763,Z665⟩,⟨Z1503,Z4506,Z1503,Z1503⟩,⟨(R u37 Z2278 37),Z5428,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2950 57),(R (R Z7135 u7 7) u71 71),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z836 1),Z4086,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1597 91),Z4646,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2468 108),Z5685,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3181,Z7244,Z3181,Z3181⟩⟩,⟨⟨Z1102,Z4222,Z1102,Z1102⟩,⟨Z1817,Z5090,Z1817,Z1817⟩,⟨Z2639,Z6191,Z2639,Z2639⟩,⟨(R u120 Z3305 120),(R (R Z7423 u16 16) u24 24),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨Z475,Z3614,(R Z7626 u85 85),Z475⟩,⟨(R u91 Z1383 91),Z4396,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2152,Z5275,Z2152,Z2152⟩,⟨(R u120 Z2889 120),(R (R (R Z7079 u7 7) u16 16) u71 71),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z694 u16 16),Z3824,Z7852,(R Z694 u16 16)⟩,⟨Z1519,Z4536,Z1519,Z1519⟩,⟨Z2341,Z5468,Z2341,Z2341⟩,⟨(R u121 Z2982 121),(R (R Z7160 u7 7) u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z923,Z4122,Z923,Z923⟩,⟨Z1646,Z4682,Z1646,Z1646⟩,⟨(R u57 Z2497 57),Z5772,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3203,Z7287,Z3203,Z3203⟩⟩,⟨⟨(R Z1147 u70 70),Z4260,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u37 Z1876 37),Z5110,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2667,(R Z6332 u16 16),Z2667,Z2667⟩,⟨Z3339,(R Z7444 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z511,Z3651,(R Z7673 u24 24),Z511⟩,⟨(R u27 Z1400 27),Z4432,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2197 108),Z5322,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u120 Z2906 120),(R (R (R Z7097 u7 7) u71 71) u85 85),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z724,Z3874,Z724,Z724⟩,⟨Z1540,Z4572,Z1540,Z1540⟩,⟨Z2379,Z5489,Z2379,Z2379⟩,⟨(R Z3077 u44 44),Z7177,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u91 Z967 91),Z4154,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z4730,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2562,Z5826,Z2562,Z2562⟩,⟨Z3240,(R Z7332 u24 24),Z3240,Z3240⟩⟩,⟨⟨(R u120 Z1231 120),Z4292,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u101 Z1898 101),Z5142,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2692 120),Z6493,(R u120 Z2692 120),(R u120 Z2692 120)⟩,⟨Z3439,(R Z7490 u85 85),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3449,(R Z7501 u24 24),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u120 Z1240 120),Z4306,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u101 Z1904 101),Z5152,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u37 Z2716 37),(R Z6538 u40 40),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3668,(R Z7679 u24 24),(R u91 Z541 91)⟩,⟨(R u91 Z1421 91),Z4442,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2250 108),Z5334,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2915 57),(R (R (R Z7104 u7 7) u71 71) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z753,Z3880,Z753,Z753⟩,⟨Z1545,Z4586,Z1545,Z1545⟩,⟨Z2389,Z5496,Z2389,Z2389⟩,⟨(R u108 Z3097 108),Z7184,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u91 Z980 91),Z4164,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5003,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2571,Z5850,Z2571,Z2571⟩,⟨Z3259,Z7348,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,(R Z7531 u40 40),(R u65 Z34 65)⟩,⟨Z1330,Z4338,Z1330,Z1330⟩,⟨(R u37 Z1970 37),Z5175,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2777 u56 56),(R (R Z7044 u7 7) u71 71),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u108 Z610 108),Z3747,Z7737,(R u108 Z610 108)⟩,⟨Z1470,Z4478,Z1470,Z1470⟩,⟨(R u108 Z2266 108),Z5387,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2938 121),(R (R Z7123 u7 7) u71 71),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z815,Z4064,Z815,Z815⟩,⟨(R u27 Z1570 27),Z4620,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2438,Z5616,Z2438,Z2438⟩,⟨Z3160,Z7212,Z3160,Z3160⟩⟩,⟨⟨Z1037,Z4200,Z1037,Z1037⟩,⟨Z1775,Z5076,Z1775,Z1775⟩,⟨Z2593,(R (R Z6152 u7 7) u71 71),Z2593,Z2593⟩,⟨Z3291,(R Z7408 u16 16),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u6 (R (R Z272 u2 2) u5 5) 6),Z3577,(R (R Z7589 u40 40) u85 85),(R u6 (R (R Z272 u2 2) u5 5) 6)⟩,⟨(R u27 Z1369 27),Z4374,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2135,Z5212,Z2135,Z2135⟩,⟨(R u120 Z2833 120),(R (R Z7067 u7 7) u71 71),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z671,Z3787,(R Z7804 u40 40),Z671⟩,⟨Z1508,Z4516,Z1508,Z1508⟩,⟨(R u101 Z2310 101),Z5445,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2955 57),(R (R Z7141 u7 7) u71 71),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z892,Z4096,Z892,Z892⟩,⟨(R Z1629 u16 16),Z4656,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u108 Z2474 108),Z5700,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3192,Z7254,Z3192,Z3192⟩⟩,⟨⟨(R u6 Z1114 6),Z4232,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u4 Z1834 4),Z5095,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2646,Z6224,Z2646,Z2646⟩,⟨(R u120 Z3310 120),(R (R Z7430 u16 16) u24 24),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨Z488,Z3620,(R Z7643 u24 24),Z488⟩,⟨(R u91 Z1389 91),Z4410,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2158 108),Z5296,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u120 Z2895 120),(R (R Z7085 u7 7) u71 71),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z704,Z3854,Z704,Z704⟩,⟨Z1529,Z4550,Z1529,Z1529⟩,⟨Z2350,Z5474,Z2350,Z2350⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7165 u7 7) u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z930,Z4132,Z930,Z930⟩,⟨Z1651,Z4692,Z1651,Z1651⟩,⟨Z2537,Z5780,Z2537,Z2537⟩,⟨Z3208,(R Z7297 u16 16),Z3208,Z3208⟩⟩,⟨⟨(R Z1170 u24 24),Z4270,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u37 Z1885 37),Z5116,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2675,Z6362,Z2675,Z2675⟩,⟨Z3373,(R Z7452 u16 16),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R Z7509 u24 24),(R u65 Z22 65)⟩,⟨Z1254,Z4314,Z1254,Z1254⟩,⟨(R u37 Z1913 37),Z5158,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u101 Z2738 101),Z6584,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3710,(R Z7684 u24 24),(R u91 Z555 91)⟩,⟨(R u91 Z1425 91),Z4450,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2254 108),Z5356,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2924 57),(R (R (R Z7108 u7 7) u24 24) u71 71),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z771 u71 71),Z3884,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1549,Z4592,Z1549,Z1549⟩,⟨Z2406,Z5501,Z2406,Z2406⟩,⟨(R u57 Z3106 57),(R (R Z7190 u16 16) u24 24),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z993,Z4172,Z993,Z993⟩,⟨(R Z1735 u2 2),Z5059,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2580,Z5860,Z2580,Z2580⟩,⟨Z3264,Z7358,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z88,Z3538,Z7554,Z88⟩,⟨Z1347,Z4346,Z1347,Z1347⟩,⟨(R u101 Z1987 101),Z5180,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u120 Z2781 120),(R (R Z7049 u7 7) u71 71),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z630,Z3756,(R Z7745 u40 40),Z630⟩,⟨(R Z1495 u85 85),Z4488,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2270 108),Z5403,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2942 121),(R (R Z7127 u7 7) u71 71),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4072,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1584 91),Z4628,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),Z5671,(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,⟨Z3172,(R Z7227 u24 24),Z3172,Z3172⟩⟩,⟨⟨(R Z1041 u68 68),Z4208,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1800,Z5082,Z1800,Z1800⟩,⟨Z2600,(R (R Z6160 u7 7) u71 71),Z2600,Z2600⟩,⟨(R u120 Z3295 120),(R (R (R Z7415 u16 16) u40 40) u85 85),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z3591,(R Z7595 u85 85),(R u65 Z441 65)⟩,⟨(R u27 Z1376 27),Z4382,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R Z2141 u44 44),Z5216,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u120 Z2839 120),(R (R (R Z7071 u7 7) u16 16) u71 71),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u6 Z679 6),Z3810,(R Z7817 u40 40),(R u6 Z679 6)⟩,⟨Z1512,Z4524,Z1512,Z1512⟩,⟨(R u101 Z2317 101),Z5461,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2975 121),(R (R (R Z7147 u7 7) u40 40) u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z901,Z4104,Z901,Z901⟩,⟨Z1634,Z4667,Z1634,Z1634⟩,⟨(R u108 Z2478 108),Z5758,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3196,Z7263,Z3196,Z3196⟩⟩,⟨⟨Z1134,Z4246,Z1134,Z1134⟩,⟨(R u108 Z1849 108),Z5100,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2651,Z6256,Z2651,Z2651⟩,⟨Z3325,(R Z7435 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z501,Z3637,(R Z7649 u24 24),Z501⟩,⟨(R u91 Z1393 91),Z4418,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2168,Z5312,Z2168,Z2168⟩,⟨(R u120 Z2899 120),(R (R Z7090 u7 7) u71 71),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z713,Z3861,Z713,Z713⟩,⟨Z1533,Z4558,Z1533,Z1533⟩,⟨Z2367,Z5479,Z2367,Z2367⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7169 u7 7) u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z934,Z4140,Z934,Z934⟩,⟨Z1655,Z4704,Z1655,Z1655⟩,⟨Z2547,Z5788,Z2547,Z2547⟩,⟨Z3219,(R Z7302 u16 16),Z3219,Z3219⟩⟩,⟨⟨(R (R Z1195 u71 71) u85 85),Z4278,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u101 Z1891 101),Z5131,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2680 120),(R Z6432 u85 85),(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3380,(R Z7474 u16 16),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,Z7518,(R u65 Z26 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4322,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1933 101),Z5163,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2758,Z6690,Z2758,Z2758⟩⟩,⟨⟨(R u4 Z567 4),Z3716,Z7694,(R u4 Z567 4)⟩,⟨(R u91 Z1429 91),Z4462,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2258 108),Z5373,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2929 57),(R (R (R Z7113 u7 7) u24 24) u71 71),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z775 u71 71),Z3915,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1553,Z4600,Z1553,Z1553⟩,⟨Z2427,Z5529,Z2427,Z2427⟩,⟨(R u121 Z3132 121),(R Z7196 u16 16),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z1016,Z4184,Z1016,Z1016⟩,⟨Z1759,Z5065,Z1759,Z1759⟩,⟨Z2585,(R (R (R Z6122 u7 7) u24 24) u71 71),Z2585,Z2585⟩,⟨Z3270,Z7391,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3564,(R (R Z7573 u24 24) u85 85),(R (R Z139 u68 68) u71 71)⟩,⟨Z1353,Z4358,Z1353,Z1353⟩,⟨(R Z2009 u71 71),Z5185,(R Z2009 u71 71),(R Z2009 u71 71)⟩,⟨(R u120 Z2794 120),(R (R (R Z7053 u7 7) u16 16) u71 71),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R Z642 u5 5),Z3762,Z7757,(R Z642 u5 5)⟩,⟨Z1500,Z4496,Z1500,Z1500⟩,⟨(R u108 Z2274 108),Z5409,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z2947 57),(R (R Z7132 u7 7) u71 71),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z828 u72 72),Z4080,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1591 91),Z4640,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2465,Z5677,Z2465,Z2465⟩,⟨Z3178,(R Z7235 u24 24),Z3178,Z3178⟩⟩,⟨⟨Z1095,Z4216,Z1095,Z1095⟩,⟨Z1813,Z5087,Z1813,Z1813⟩,⟨Z2621,Z6180,Z2621,Z2621⟩,⟨(R u120 Z3301 120),(R (R Z7420 u16 16) u85 85),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨Z459,Z3596,(R Z7620 u85 85),Z459⟩,⟨(R u91 Z1380 91),Z4390,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2147 108),Z5233,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u120 Z2886 120),(R (R (R Z7076 u7 7) u16 16) u71 71),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u6 Z689 6),Z3817,Z7847,(R u6 Z689 6)⟩,⟨Z1516,Z4530,Z1516,Z1516⟩,⟨Z2329,Z5465,Z2329,Z2329⟩,⟨(R u121 Z2979 121),(R (R (R Z7151 u7 7) u40 40) u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z918,Z4116,Z918,Z918⟩,⟨Z1641,Z4672,Z1641,Z1641⟩,⟨Z2488,Z5767,Z2488,Z2488⟩,⟨Z3200,Z7280,Z3200,Z3200⟩⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z4254,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u108 Z1858 108),Z5107,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2661,(R (R Z6304 u16 16) u24 24),Z2661,Z2661⟩,⟨Z3333,(R Z7441 u16 16),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z508,Z3644,(R Z7656 u24 24),Z508⟩,⟨(R u27 Z1397 27),Z4426,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2193 u44 44),Z5319,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u120 Z2903 120),(R (R Z7094 u7 7) u71 71),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R Z721 u70 70),Z3866,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1537,Z4566,Z1537,Z1537⟩,⟨Z2376,Z5486,Z2376,Z2376⟩,⟨Z3074,(R Z7173 u16 16),Z3074,Z3074⟩⟩,⟨⟨(R u27 Z945 27),Z4148,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1659,Z4724,Z1659,Z1659⟩,⟨Z2554,Z5814,Z2554,Z2554⟩,⟨Z3234,Z7310,Z3234,Z3234⟩⟩,⟨⟨(R Z1199 u71 71),Z4286,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u101 Z1895 101),Z5136,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2688,(R Z6476 u24 24),Z2688,Z2688⟩,⟨Z3433,(R Z7485 u16 16),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3510,Z7525,(R u65 Z30 65)⟩,⟨Z1319,Z4330,Z1319,Z1319⟩,⟨(R u101 Z1939 101),Z5170,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2771,(R (R (R Z7040 u7 7) u71 71) u85 85),Z2771,Z2771⟩⟩,⟨⟨(R u108 Z598 108),Z3722,Z7722,(R u108 Z598 108)⟩,⟨Z1461,Z4470,Z1461,Z1461⟩,⟨(R u108 Z2262 108),Z5379,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2933 121),(R (R (R Z7117 u7 7) u24 24) u71 71),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z807,Z4056,Z807,Z807⟩,⟨(R u27 Z1560 27),Z4612,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2432,Z5564,Z2432,Z2432⟩,⟨(R u121 Z3142 121),Z7204,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z1028,Z4192,Z1028,Z1028⟩,⟨Z1763,Z5071,Z1763,Z1763⟩,⟨Z2589,(R (R (R Z6137 u7 7) u40 40) u71 71),Z2589,Z2589⟩,⟨Z3277,(R Z7401 u16 16),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3570,(R Z7578 u85 85),(R u4 Z161 4)⟩,⟨Z1357,Z4366,Z1357,Z1357⟩,⟨(R Z2059 u72 72),Z5192,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2824,(R (R Z7062 u7 7) u71 71),Z2824,Z2824⟩⟩,⟨⟨Z666,Z3780,(R Z7772 u40 40),Z666⟩,⟨Z1504,Z4508,Z1504,Z1504⟩,⟨(R u37 Z2285 37),Z5431,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2951 57),(R (R Z7136 u7 7) u71 71),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4088,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1598 91),Z4648,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2470,Z5691,Z2470,Z2470⟩,⟨Z3183,Z7247,Z3183,Z3183⟩⟩,⟨⟨(R u6 Z1103 6),Z4224,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨Z1818,Z5091,Z1818,Z1818⟩,⟨Z2641,Z6194,Z2641,Z2641⟩,⟨Z3306,(R (R Z7424 u16 16) u24 24),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z478,Z3615,(R Z7627 u85 85),Z478⟩,⟨(R u91 Z1384 91),Z4398,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2154 108),Z5276,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u120 Z2891 120),(R (R (R Z7080 u7 7) u16 16) u71 71),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z698,Z3830,Z698,Z698⟩,⟨Z1520,Z4542,Z1520,Z1520⟩,⟨Z2342,Z5470,Z2342,Z2342⟩,⟨Z2998,(R (R Z7161 u7 7) u71 71),Z2998,Z2998⟩⟩,⟨⟨Z924,Z4124,Z924,Z924⟩,⟨Z1647,Z4684,Z1647,Z1647⟩,⟨(R u121 Z2516 121),Z5773,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3204,Z7288,Z3204,Z3204⟩⟩,⟨⟨Z1148,Z4262,Z1148,Z1148⟩,⟨(R u37 Z1879 37),Z5112,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2668 u56 56),(R Z6336 u16 16),(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3341,(R Z7447 u16 16),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z512,Z3661,(R Z7674 u24 24),Z512⟩,⟨(R u27 Z1401 27),Z4434,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2201 108),Z5324,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u120 Z2907 120),(R (R (R (R Z7099 u7 7) u40 40) u71 71) u85 85),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z737,Z3875,Z737,Z737⟩,⟨Z1541,Z4578,Z1541,Z1541⟩,⟨Z2380,Z5491,Z2380,Z2380⟩,⟨(R u108 Z3090 108),Z7178,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u91 Z970 91),Z4156,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z4732,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2563,Z5829,Z2563,Z2563⟩,⟨Z3245,(R Z7337 u24 24),Z3245,Z3245⟩⟩,⟨⟨Z1232,Z4294,Z1232,Z1232⟩,⟨(R u101 Z1899 101),Z5148,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2697,Z6495,Z2697,Z2697⟩,⟨Z3441,(R Z7491 u85 85),Z3441,Z3441⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42232 ok42232)
