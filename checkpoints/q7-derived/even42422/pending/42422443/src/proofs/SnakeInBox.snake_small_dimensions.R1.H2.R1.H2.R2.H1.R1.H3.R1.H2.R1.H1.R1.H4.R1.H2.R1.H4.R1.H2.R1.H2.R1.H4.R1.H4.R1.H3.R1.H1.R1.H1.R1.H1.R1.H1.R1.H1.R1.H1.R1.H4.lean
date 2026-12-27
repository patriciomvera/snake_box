import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34969 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 130853695766576) (lf 57349)) (node (lf 53330676293657) (lf 900818891721572376) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592315) (lf 8707863076682223829000) (lf 4362592315) (lf 4362592315)) (node (lf 8121032807) (lf 8117504222524730900500) (lf 8121032807) (lf 8121032807))) (node (node (lf 756688309476966532) (lf 3359063) (lf 129756331606096) (lf 756688309476966532)) (node (lf 11342766243) (lf 9298167905236374257692) (lf 11342766243) (lf 11342766243)) (node (lf 127007083520135) (lf 8560136003903971360780) (lf 127007083520135) (lf 127007083520135)) (node (lf 8657936489) (lf 8560136011600552755226) (lf 8657936489) (lf 8657936489))) (node (node (lf 1237015) (lf 1135006070465912884) (lf 1237015) (lf 1237015)) (node (lf 846773498580074636) (lf 9298276008120105762874) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122060220809414) (lf 90169483231246) (lf 122060220809414) (lf 122060220809414)) (node (lf 17114833147) (lf 129753110380576) (lf 17114833147) (lf 17114833147))) (node (node (lf 33537050976269) (lf 125356003328046) (lf 33537050976269) (lf 33537050976269)) (node (lf 3825639465) (lf 8707556831907562078216) (lf 3825639465) (lf 3825639465)) (node (lf 123709890896033) (lf 7231817312605183361044) (lf 123709890896033) (lf 123709890896033)) (node (lf 8658034753) (lf 1540156) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1089541) (lf 3391797) (lf 120958896275516) (lf 1089541)) (node (lf 1008894837821505688) (lf 9297915703657241051164) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325167) (lf 5903651734897633214476) (lf 17114325167) (lf 17114325167)) (node (lf 136904835670185) (lf 8707863083279293595668) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11543879812) (lf 3490145) (lf 129757942218856) (lf 11543879812)) (node (lf 57727112224777) (lf 9372080983420424912926) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 127552744914956) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 811091) (lf 122056126218266) (lf 811091) (lf 811091))) (node (node (lf 18143619768329) (lf 116558702215196) (lf 18143619768329) (lf 18143619768329)) (node (lf 1071961176664227982) (lf 9150621005030519259220) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725987057749) (lf 130851414065166) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180221) (lf 129753378816036) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914654638229) (lf 13423296570) (lf 103914654638229) (lf 103914654638229)) (node (lf 67624059232283) (lf 8707601867903835865096) (lf 67624059232283) (lf 67624059232283)) (node (lf 59930162520133) (lf 8707583860102396117012) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162371) (lf 127556637229126) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074117765) (lf 3375425) (lf 120959433146436) (lf 11074117765)) (node (lf 55528357404707) (lf 7822203199355556839452) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115557171377) (lf 7231844329804901122060) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315693613) (lf 8707583863400931000346) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161191059) (lf 3375473) (lf 8781713156148537688168) (lf 14161191059)) (node (lf 128104447385737) (lf 9298194933431208296488) (lf 128104447385737) (lf 128104447385737)) (node (lf 1071978771065127054) (lf 6493920524759159963662) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8389566517) (lf 9445804907121590779930) (lf 8389566517) (lf 8389566517))) (node (node (lf 828746454143238280) (lf 138549069316126) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864788446912544936) (lf 8707493781512778776584) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 138553297895580) (lf 107761669537806) (lf 138553297895580) (lf 138553297895580)) (node (lf 2089087) (lf 107763145932836) (lf 2089087) (lf 2089087))) (node (node (lf 18144022421519) (lf 139650862661696) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064504365) (lf 8191147077034557440008) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307766132933) (lf 1212436) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326221) (lf 2097280) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355901063) (lf 3195211) (lf 9445777908613570691140) (lf 13355901063)) (node (lf 125905424130181) (lf 954873082634993692) (lf 125905424130181) (lf 125905424130181)) (node (lf 1613893) (lf 107761535320076) (lf 1613893) (lf 1613893)) (node (lf 61030076833839) (lf 122056126218266) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 83418980840616371656237060) (lf 3506553) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 59926672416781) (lf 9372080991117006307372) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132995510293) (lf 8191048001141289992206) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710125199416) (lf 130852622024736) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 18143888236565) (lf 102266124582956) (lf 18143888236565) (lf 18143888236565)) (node (lf 846777897163456660) (lf 81372987424776) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 53332690051105) (lf 8560280120191559106574) (lf 53332690051105) (lf 53332690051105)) (node (lf 2105473) (lf 8707854084876131860516) (lf 2105473) (lf 2105473))) (node (node (lf 122608365609119) (lf 125359358771296) (lf 122608365609119) (lf 122608365609119)) (node (lf 95509714830349899516968988) (lf 8117459179931387346952) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 61029942616135) (lf 7305757411287486660628) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490073) (lf 8117450194722365145136) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 286727) (lf 3457321) (lf 8707854091473201627184) (lf 286727)) (node (lf 10625756967207516209176) (lf 7895918118056491204636) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228341791) (lf 8781713103371979554824) (lf 4228341791) (lf 4228341791)) (node (lf 7047258153) (lf 120956211920916) (lf 7047258153) (lf 7047258153))) (node (node (lf 900812294652502150) (lf 3490135) (lf 9445723872015111913552) (lf 900812294652502150)) (node (lf 11745419427) (lf 9298185919634883772444) (lf 11745419427) (lf 11745419427)) (node (lf 114912455614661) (lf 8781532961585907662860) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315529777) (lf 8117450182627737239578) (lf 7315529777) (lf 7315529777))) (node (node (lf 2080563219) (lf 13423018008) (lf 2080563219) (lf 2080563219)) (node (lf 26941189316623) (lf 9298167925027583557696) (lf 26941189316623) (lf 26941189316623)) (node (lf 999917328870719638) (lf 8707601871202370748430) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 8781650066171335786528) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280084) (lf 139649654702126) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 3825541145) (lf 7674566185375712411656) (lf 3825541145) (lf 3825541145)) (node (lf 1013431976714698912) (lf 8117261028144852451348) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304359002305) (lf 130854501072956) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 130854501072956) (lf 4630585349)) (node (lf 1008911880453062808) (lf 6862963500321660567580) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35738221944865) (lf 6936669403027247153164) (lf 35738221944865) (lf 35738221944865)) (node (lf 1117020816129196200) (lf 8781695095570539806740) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1215988393071165446) (lf 3457381) (lf 140753327095916) (lf 1215988393071165446)) (node (lf 89464347826477860678582280) (lf 7822257249148155150376) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 876635) (lf 8191345237617185357836) (lf 876635) (lf 876635)) (node (lf 2007251) (lf 140747824168986) (lf 2007251) (lf 2007251))) (node (node (lf 31338296188937) (lf 136349911810076) (lf 31338296188937) (lf 31338296188937)) (node (lf 35737416622121) (lf 9298185957018279116896) (lf 35737416622121) (lf 35737416622121)) (node (lf 12839492374438441861204) (lf 8117360104038119899150) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224653533) (lf 7674638258362913259556) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121508719763613) (lf 126456320278586) (lf 121508719763613) (lf 121508719763613)) (node (lf 1414197357364863002) (lf 107761266884616) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 57731139018789) (lf 6936714443421567451156) (lf 57731139018789) (lf 57731139018789)) (node (lf 3514795) (lf 1704016) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 130855037943876) (lf 13221798021)) (node (lf 88253503491431971867082756) (lf 9297942725255005323292) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115288670369) (lf 8707583855704349605900) (lf 106115288670369) (lf 106115288670369)) (node (lf 139104127590573) (lf 7231862351899992031258) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220629) (lf 3539313) (lf 1220629) (lf 1220629)) (node (lf 128105521160329) (lf 7084360466799689891884) (lf 128105521160329) (lf 128105521160329)) (node (lf 15034097864) (lf 81373390077966) (lf 15034097864) (lf 15034097864)) (node (lf 16980582645) (lf 8117306070738196004896) (lf 16980582645) (lf 16980582645))) (node (node (lf 17044376608787) (lf 98967321215016) (lf 17044376608787) (lf 17044376608787)) (node (lf 105564995944616) (lf 6051171642093026263048) (lf 105564995944616) (lf 105564995944616)) (node (lf 53332690034719) (lf 8707745986390446866446) (lf 53332690034719) (lf 53332690034719)) (node (lf 14093889002892771967038) (lf 8781532974780047196196) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 52228882915351) (lf 15302459492) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723570860077) (lf 103363220307976) (lf 68723570860077) (lf 68723570860077)) (node (lf 128108474179749) (lf 129752305074196) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260687) (lf 130856648556636) (lf 3260687) (lf 3260687)))) (node (node (node (lf 22541666164743) (lf 3342667) (lf 8781587036667273412678) (lf 22541666164743)) (node (lf 125906229436549) (lf 1117002669220626460) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377215173) (lf 127552744914956) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114718383) (lf 140747824168986) (lf 17114718383) (lf 17114718383))) (node (node (lf 86321931657349) (lf 3375485) (lf 86321931657349) (lf 86321931657349)) (node (lf 59927477723149) (lf 9372080992216517935150) (lf 59927477723149) (lf 59927477723149)) (node (lf 117112149942421) (lf 9445426598155821203470) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956283625) (lf 103364830920736) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15944730714125) (lf 123156845821996) (lf 15944730714125) (lf 15944730714125)) (node (lf 1098981675319459988) (lf 81372987424776) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 70925010313297) (lf 8781650056275731136526) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841345) (lf 8781713118765142343716) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 7010483411371519295630) (lf 126459138850916) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100906021045) (lf 120955406614536) (lf 139100906021045) (lf 139100906021045)) (node (lf 131407277777123) (lf 8781496937186935144468) (lf 131407277777123) (lf 131407277777123)) (node (lf 3277083) (lf 8781532981377116962864) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 8707908134668730171440) (lf 77978150488493595035746308)) (node (lf 106113677910169) (lf 9371657643955939688476) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575611) (lf 8559928838321111941132) (lf 12953575611) (lf 12953575611)) (node (lf 128108608659657) (lf 130851816718356) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 221195) (lf 3244381) (lf 127558113624156) (lf 221195)) (node (lf 15503515783) (lf 9298275991627431346204) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614601) (lf 8781541968785162420236) (lf 114912455614601) (lf 114912455614601)) (node (lf 8657707057) (lf 8781532969282489057306) (lf 8657707057) (lf 8657707057))) (node (node (lf 14429659287) (lf 86871887822876) (lf 14429659287) (lf 14429659287)) (node (lf 11142328850567662002214) (lf 1117009269243183188) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6241869851) (lf 103363622961166) (lf 6241869851) (lf 6241869851)) (node (lf 68726792364093) (lf 103365099356196) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506840682651) (lf 116560312827956) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416622745) (lf 9445453616455050592264) (lf 12416622745) (lf 12416622745)) (node (lf 6913040483) (lf 87970862596116) (lf 6913040483) (lf 6913040483)) (node (lf 141304224751809) (lf 127556503011396) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 8781641074365243818044) (lf 2483200005)) (node (lf 1306097770557636643) (lf 8264916049926136627228) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 96718788228421268019740704) (lf 8117261023746805940236) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449960547) (lf 9445804903823055896596) (lf 7449960547) (lf 7449960547))) (node (node (lf 96217938911367) (lf 3457383) (lf 8707908158857985982556) (lf 96217938911367)) (node (lf 97318121824393) (lf 1035937876733116456) (lf 97318121824393) (lf 97318121824393)) (node (lf 1958097) (lf 8560289126291302236172) (lf 1958097) (lf 1958097)) (node (lf 137455329886418) (lf 9445723842328297963546) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 88520954929289) (lf 94568603549726) (lf 88520954929289) (lf 88520954929289)) (node (lf 3288703017) (lf 9371981942711529554020) (lf 3288703017) (lf 3288703017)) (node (lf 12839492374438441811996) (lf 8781442890692871716878) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664527037) (lf 8707655926492527198244) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121508719730829) (lf 13423345728) (lf 121508719730829) (lf 121508719730829)) (node (lf 137451705696443) (lf 122054918258696) (lf 137451705696443) (lf 137451705696443)) (node (lf 107598678076773038304280612) (lf 8191093040436098662420) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211529) (lf 129756331606096) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543626759) (lf 3260741) (lf 8707854102468317904964) (lf 1543626759)) (node (lf 88255274414894044026257412) (lf 7084387479601361141788) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7121298999747529801888) (lf 7231862344203410636812) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 138554371768492) (lf 8707601877799440515098) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 46731190509587) (lf 3506547) (lf 46731190509587) (lf 46731190509587)) (node (lf 8560118005452542083208) (lf 954873083708735532) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6107619411) (lf 8707529813608332689422) (lf 6107619411) (lf 6107619411)) (node (lf 16980549861) (lf 103364830920736) (lf 16980549861) (lf 16980549861))) (node (node (lf 85232590831888008332066826) (lf 123156577386536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11363716799950966136868) (lf 78074452492296) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 69825364418591) (lf 8117459183229922230286) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887615) (lf 8560226089090658467876) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 86441664369572614550798358) (lf 17047289982) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311925) (lf 8781496930589865377800) (lf 68723839311925) (lf 68723839311925)) (node (lf 134705543946405) (lf 7674638249566820237332) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178773) (lf 129757942218856) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740061028098481635332) (lf 3260753) (lf 129755660517446) (lf 9740061028098481635332)) (node (lf 8412526037914533249156) (lf 8412670146501176623132) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276696404100) (lf 7231916387398939181068) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7449976913) (lf 8191147086930162090010) (lf 7449976913) (lf 7449976913))) (node (node (lf 117110136316053) (lf 3473789) (lf 117110136316053) (lf 117110136316053)) (node (lf 130304007577765) (lf 1035937877538422836) (lf 130304007577765) (lf 130304007577765)) (node (lf 134704470204565) (lf 8117288046444081840142) (lf 134704470204565) (lf 134704470204565)) (node (lf 140754200461496) (lf 107762877497376) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 51129237069837) (lf 138550008840236) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515687) (lf 8781316786604770230280) (lf 1515687) (lf 1515687)) (node (lf 12987084341976450695200) (lf 9445777878926756741134) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658083937) (lf 1441840) (lf 8658083937) (lf 8658083937))) (node (node (lf 8191210140627843072142) (lf 136354877866086) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139101174472885) (lf 130851011411976) (lf 139101174472885) (lf 139101174472885)) (node (lf 1071984270166999206) (lf 8191237155624174780436) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3490079) (lf 8117504237917893689392) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 8560172059089269456956) (lf 1204359)) (node (lf 123705863938201) (lf 7822176177757792567324) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819325103) (lf 6936642381429482881036) (lf 12819325103) (lf 12819325103)) (node (lf 128108608430249) (lf 8707854076080038838292) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1206988891270258698) (lf 3318163) (lf 127558247841886) (lf 1206988891270258698)) (node (lf 26940786663433) (lf 9297942726354516951070) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595131529) (lf 8781587004781436207116) (lf 128106595131529) (lf 128106595131529)) (node (lf 1007733) (lf 8117504225823265783834) (lf 1007733) (lf 1007733))) (node (node (lf 14429642887) (lf 98966515908636) (lf 14429642887) (lf 14429642887)) (node (lf 131404458762415) (lf 1117018065336205412) (lf 131404458762415) (lf 131404458762415)) (node (lf 53332555817045) (lf 120955809267726) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792886373586534460) (lf 1343524) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103914386186381) (lf 136351522422836) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711688377) (lf 7674584199774221926408) (lf 16711688377) (lf 16711688377)) (node (lf 15369789603) (lf 7674566191972782178324) (lf 15369789603) (lf 15369789603)) (node (lf 1157564759124410560) (lf 114362497499206) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 10000343173) (lf 3178813) (lf 108864805060676) (lf 10000343173)) (node (lf 124255955353763) (lf 9297933718055750565916) (lf 124255955353763) (lf 124255955353763)) (node (lf 141300197744829) (lf 6051252709085342334988) (lf 141300197744829) (lf 141300197744829)) (node (lf 7315742821) (lf 7231844337501482516506) (lf 7315742821) (lf 7315742821))) (node (node (lf 1812111379) (lf 3195245) (lf 8781695136252470034526) (lf 1812111379)) (node (lf 97318121808009) (lf 9371900844932887904296) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630351) (lf 9445777877827245113356) (lf 1630351) (lf 1630351)) (node (lf 8121131093) (lf 8707908122574102265882) (lf 8121131093) (lf 8121131093))) (node (node (lf 101715631349897) (lf 116558836432926) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751783085) (lf 9372081032898448162936) (lf 106114751783085) (lf 106114751783085)) (node (lf 139103053717661) (lf 8117414147233648443406) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345000124) (lf 8117414159328276348964) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117414157133615890572) (lf 125357211287616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738222026805) (lf 140746616209416) (lf 35738222026805) (lf 35738222026805)) (node (lf 130307497681093) (lf 103364025614356) (lf 130307497681093) (lf 130307497681093)) (node (lf 3195149) (lf 1818718) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 8781650085962545086532) (lf 10134560903)) (node (lf 125906229436579) (lf 8412553052910864777244) (lf 125906229436579) (lf 125906229436579)) (node (lf 9445602264933327044768) (lf 8707601870102859120652) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449960495) (lf 107762474844186) (lf 7449960495) (lf 7449960495))) (node (node (lf 83417800140907063963435012) (lf 3408249) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538393350181) (lf 9150539918246993887276) (lf 33538393350181) (lf 33538393350181)) (node (lf 117661972979858) (lf 6936669404126758780942) (lf 117661972979858) (lf 117661972979858)) (node (lf 16443547829) (lf 120957017227296) (lf 16443547829) (lf 16443547829))) (node (node (lf 102265185861787) (lf 138549740404776) (lf 102265185861787) (lf 102265185861787)) (node (lf 103916265447573) (lf 8707502788712033533960) (lf 103916265447573) (lf 103916265447573)) (node (lf 1144037465621446814) (lf 127552879132686) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1153061709118554302) (lf 129753378816036) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 122606352326811) (lf 123159664394326) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570810909) (lf 8560172030501967134728) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003056068993060733092) (lf 8560081965106489327636) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293461) (lf 140753461313646) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110511187370119) (lf 3424597) (lf 9445732873716808532038) (lf 110511187370119)) (node (lf 2751782947) (lf 8265105201110486532124) (lf 2751782947) (lf 2751782947)) (node (lf 1468220762288046086) (lf 8560081960708442816524) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 7449944113) (lf 7231970438291049119770) (lf 7449944113) (lf 7449944113))) (node (node (lf 7822230220957885309074) (lf 3408255) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103915460010125) (lf 9298113878533520130106) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098995421161226388) (lf 90169483231246) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523849851) (lf 114359947362336) (lf 8523849851) (lf 8523849851))) (node (node (lf 51129505521685) (lf 105564793733166) (lf 51129505521685) (lf 51129505521685)) (node (lf 1368215) (lf 6936669400828223897608) (lf 1368215) (lf 1368215)) (node (lf 141302345490653) (lf 6051225691885624573972) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889590881) (lf 129754184122416) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 53328528793629) (lf 139654620758136) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401697964) (lf 8707854069482969071624) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1908841) (lf 9445615752638705991700) (lf 1908841) (lf 1908841)) (node (lf 3326241) (lf 120958090969136) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 155653) (lf 3375401) (lf 140749300564016) (lf 155653)) (node (lf 10625612834976808796184) (lf 8265006119719660945432) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592303) (lf 9445732839631948070920) (lf 4362592303) (lf 4362592303)) (node (lf 7047274537) (lf 8560226080294565445652) (lf 7047274537) (lf 7047274537))) (node (node (lf 900803497552822404) (lf 3408215) (lf 130855843250256) (lf 900803497552822404)) (node (lf 11745435815) (lf 9371954881531346681884) (lf 11745435815) (lf 11745435815)) (node (lf 15503909063) (lf 107761535320076) (lf 15503909063) (lf 15503909063)) (node (lf 7315726417) (lf 8707709964190497603610) (lf 7315726417) (lf 7315726417))) (node (node (lf 1677910035) (lf 85772107743256) (lf 1677910035) (lf 1677910035)) (node (lf 1062952877965025444) (lf 9372080998813587701818) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 122060220809366) (lf 8117306060842591354894) (lf 122060220809366) (lf 122060220809366)) (node (lf 16980598971) (lf 130852622024736) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237020685) (lf 126455514972206) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120639541) (lf 8781343808202534502408) (lf 8120639541) (lf 8120639541)) (node (lf 141302345474209) (lf 7305604288900155785236) (lf 141302345474209) (lf 141302345474209)) (node (lf 8657838145) (lf 120958896275516) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 872488965) (lf 3473717) (lf 122058407919676) (lf 872488965)) (node (lf 8265006124671624773784) (lf 9371702679952213475356) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325151) (lf 6051225687487578062860) (lf 17114325151) (lf 17114325151)) (node (lf 1117020816129425608) (lf 8781650059574266019860) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11544002701) (lf 3514795) (lf 130857453863016) (lf 11544002701)) (node (lf 31339370061833) (lf 7822194198753371848744) (lf 31339370061833) (lf 31339370061833)) (node (lf 1044945627757707400) (lf 129751768203276) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1666398940121808978) (lf 127553684439066) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 18143619751945) (lf 123155772080156) (lf 18143619751945) (lf 18143619751945)) (node (lf 1450033) (lf 9298276022413756923988) (lf 1450033) (lf 1450033)) (node (lf 53332555767837) (lf 140747018862606) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067049149) (lf 130852890460196) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506840682645) (lf 116560715481146) (lf 121506840682645) (lf 121506840682645)) (node (lf 1414197357364871227) (lf 9445471630853560107016) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 55531981545509) (lf 8781370836397368541204) (lf 55531981545509) (lf 55531981545509)) (node (lf 3195139) (lf 129755660517446) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3408193) (lf 122058944790596) (lf 13221601413)) (node (lf 29140078370853) (lf 8264925057125391384604) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557105825) (lf 87970325725196) (lf 106115557105825) (lf 106115557105825)) (node (lf 8389500973) (lf 90170288537626) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403111059) (lf 3441009) (lf 9445795942803289505896) (lf 10403111059)) (node (lf 101716705222793) (lf 9371981909726180720680) (lf 101716705222793) (lf 101716705222793)) (node (lf 1712209) (lf 6936642382528994508814) (lf 1712209) (lf 1712209)) (node (lf 7852564565) (lf 90170691190816) (lf 7852564565) (lf 7852564565))) (node (node (lf 828750302635278472) (lf 139648580960286) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 97318457409704) (lf 8781280757807751200776) (lf 97318457409704) (lf 97318457409704)) (node (lf 1135030266232471708) (lf 8117450176030667472910) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70927023726687) (lf 8117450188125295378468) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 34636831121423) (lf 14228717652) (lf 34636831121423) (lf 34636831121423)) (node (lf 33539064504349) (lf 8560081958509419560968) (lf 33539064504349) (lf 33539064504349)) (node (lf 130307766132901) (lf 120956211920916) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162383) (lf 122060555403356) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13356032135) (lf 3244363) (lf 8781713136357328388164) (lf 13356032135)) (node (lf 99517413499013) (lf 1008916278163537948) (lf 99517413499013) (lf 99517413499013)) (node (lf 1459212463387459588) (lf 114358605185036) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 69826438324271) (lf 127553684439066) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 86321931657363) (lf 3539321) (lf 86321931657363) (lf 86321931657363)) (node (lf 33538124849165) (lf 9297996778346138517550) (lf 33538124849165) (lf 33538124849165)) (node (lf 12544308438262509879316) (lf 8559982882616152113166) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693423836756607032) (lf 140748226822176) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 18143888236557) (lf 105564659515436) (lf 18143888236557) (lf 18143888236557)) (node (lf 1098981675520925860) (lf 6493920521460625080328) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 70925010329681) (lf 8707854072781503954958) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841401) (lf 8781641061171104284708) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 87421577519247) (lf 136354475212896) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557187765) (lf 114358336749576) (lf 106115557187765) (lf 106115557187765)) (node (lf 57731273252903) (lf 103364025614356) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162395) (lf 8191237171017337569328) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548871) (lf 3506473) (lf 8781641067768174051376) (lf 548871)) (node (lf 88521357631641) (lf 8264852999531353325596) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341883) (lf 9445795890026731372552) (lf 8523341883) (lf 8523341883)) (node (lf 66527500738601) (lf 122055723565076) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 900812294652502148) (lf 3539287) (lf 8560289163674697580624) (lf 900812294652502148)) (node (lf 15503515811) (lf 9371972895929856196636) (lf 15503515811) (lf 15503515811)) (node (lf 128106595147973) (lf 9445615748240659480588) (lf 128106595147973) (lf 128106595147973)) (node (lf 8657903697) (lf 8191237158922709663770) (lf 8657903697) (lf 8657903697))) (node (node (lf 5838659603) (lf 116558433779736) (lf 5838659603) (lf 5838659603)) (node (lf 34637904994319) (lf 1008922878186094676) (lf 34637904994319) (lf 34637904994319)) (node (lf 6376104027) (lf 8781388847497343172622) (lf 6376104027) (lf 6376104027)) (node (lf 70926889492573) (lf 9445777888822361391136) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88521223397525) (lf 102266661453876) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120639529) (lf 8117288043145546956808) (lf 8120639529) (lf 8120639529)) (node (lf 1153045214564941984) (lf 8559982885914686996500) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358969537) (lf 1605700) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1409392645) (lf 3473719) (lf 140750105870396) (lf 1409392645)) (node (lf 1335331) (lf 7084324429206577840156) (lf 1335331) (lf 1335331)) (node (lf 70922862567457) (lf 7231817308207136849932) (lf 70922862567457) (lf 70922862567457)) (node (lf 1117020815994978472) (lf 9445777882225291624468) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1215997189164187654) (lf 3359079) (lf 140753461313646) (lf 1215997189164187654)) (node (lf 97318121824421) (lf 9297996775047603634216) (lf 97318121824421) (lf 97318121824421)) (node (lf 1486246157188874250) (lf 8560280119092047478796) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 2056419) (lf 8191345245313766752282) (lf 2056419) (lf 2056419))) (node (node (lf 10330428900450345598996) (lf 138548935098396) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3288719401) (lf 9298276029010826690656) (lf 3288719401) (lf 3288719401)) (node (lf 12839366271999406669852) (lf 8191147080333092323342) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224653501) (lf 96768029491236) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914386137229) (lf 136351925076026) (lf 103914386137229) (lf 103914386137229)) (node (lf 105016045559963) (lf 114358336749576) (lf 105016045559963) (lf 105016045559963)) (node (lf 64328745918533) (lf 7231862348601457147924) (lf 64328745918533) (lf 64328745918533)) (node (lf 3547567) (lf 120960238452816) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3178821) (lf 140750642741316) (lf 1105927)) (node (lf 88255274414894044227608610) (lf 6862999529118679597084) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197695665) (lf 8781370831999322030092) (lf 141300197695665) (lf 141300197695665)) (node (lf 16913375460) (lf 90170288537626) (lf 16913375460) (lf 16913375460))) (node (node (lf 15944596496403) (lf 3359091) (lf 15944596496403) (lf 15944596496403)) (node (lf 6789194545579406164104) (lf 7084387488397454164012) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5839167571) (lf 8117234003248553295886) (lf 5839167571) (lf 5839167571)) (node (lf 16712114405) (lf 8560027928508030550048) (lf 16712114405) (lf 16712114405))) (node (node (lf 32437673631771) (lf 102265856147496) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482805) (lf 78074452492296) (lf 1482805) (lf 1482805)) (node (lf 69825498701911) (lf 8781532962685419290638) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358985967) (lf 108862657576996) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 34636696870927) (lf 15436677222) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570860061) (lf 8117414143935113560072) (lf 68723570860061) (lf 68723570860061)) (node (lf 134706081079493) (lf 130851816718356) (lf 134706081079493) (lf 134706081079493)) (node (lf 3293455) (lf 127558247841886) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740061028098481635332) (lf 3178833) (lf 120959567364166) (lf 9740061028098481635332)) (node (lf 6641602578041397330052) (lf 1135017067730141212) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125358554284229) (lf 129751768203276) (lf 125358554284229) (lf 125358554284229)) (node (lf 139654017630382) (lf 7674638252865355120666) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 99516339658901) (lf 3391869) (lf 99516339658901) (lf 99516339658901)) (node (lf 11068532865974057410596) (lf 7084387492795500675124) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 134705007206597) (lf 87970459942926) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303956185273) (lf 8117414157129253093408) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537051025429) (lf 125355869110316) (lf 33537051025429) (lf 33537051025429)) (node (lf 516153) (lf 8117233999950018412552) (lf 516153) (lf 516153)) (node (lf 53332555735073) (lf 9445732842930482954254) (lf 53332555735073) (lf 53332555735073)) (node (lf 8658083961) (lf 9445804912619148918820) (lf 8658083961) (lf 8658083961))) (node (node (lf 8191075032088930599054) (lf 136354743648356) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100906021037) (lf 122054918258696) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108608643271) (lf 7674728321559367811092) (lf 128108608643271) (lf 128108608643271)) (node (lf 3326235) (lf 108863462883376) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 8781695110963702595632) (lf 1106053)) (node (lf 123705863954585) (lf 6346436651858344083484) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575599) (lf 9445372553860781031436) (lf 12953575599) (lf 12953575599)) (node (lf 128108608659625) (lf 140747421515796) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1155085) (lf 3277149) (lf 129757136912476) (lf 1155085)) (node (lf 8486285992611741450374) (lf 9372062967922403770396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147913) (lf 114358605185036) (lf 128106595147913) (lf 128106595147913)) (node (lf 13577380159482921549872) (lf 108861986488346) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 10671546515) (lf 92369446043676) (lf 10671546515) (lf 10671546515)) (node (lf 97318524477583) (lf 1144030867007455316) (lf 97318524477583) (lf 97318524477583)) (node (lf 8255168603) (lf 107761669537806) (lf 8255168603) (lf 8255168603)) (node (lf 114852675792889672658419804) (lf 107763145932836) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86322065875085) (lf 123157382692916) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622837) (lf 90169080578056) (lf 16711622837) (lf 16711622837)) (node (lf 6778806307) (lf 6493974571253223391252) (lf 6778806307) (lf 6778806307)) (node (lf 141304224555201) (lf 129755526299716) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 8707863105269526151228) (lf 4630683653)) (node (lf 11208532131) (lf 8412490002516081475612) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228420168508112928) (lf 8191048000041778364428) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 8255299691) (lf 6051252716781923729434) (lf 8255299691) (lf 8255299691))) (node (node (lf 11745353871) (lf 3506535) (lf 9445777921807710224476) (lf 11745353871)) (node (lf 128104984289447) (lf 1117002670025932840) (lf 128104984289447) (lf 128104984289447)) (node (lf 1712271) (lf 9445732841830971326476) (lf 1712271) (lf 1712271)) (node (lf 2007157) (lf 8707863086577828479002) (lf 2007157) (lf 2007157))) (node (node (lf 88520954912905) (lf 95668115193886) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362477609) (lf 9298276031209849946212) (lf 4362477609) (lf 4362477609)) (node (lf 139103322218709) (lf 7231970431693979353102) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664395965) (lf 8781442902787499622436) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6936696433977169445004) (lf 116561118134336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 137451571470490) (lf 127552476479496) (lf 137451571470490) (lf 137451571470490)) (node (lf 130307766132963) (lf 8707601874500905631764) (lf 130307766132963) (lf 130307766132963)) (node (lf 3227913) (lf 130855843250256) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 8781641078763290329156) (lf 4764852231)) (node (lf 88255274414894044227608580) (lf 900822190524940316) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9445602264933595545776) (lf 90169349013516) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 138554371768492) (lf 8781388854094412939290) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 46731190542357) (lf 3342709) (lf 46731190542357) (lf 46731190542357)) (node (lf 8560118009301034123400) (lf 1026930677746794540) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14430150867) (lf 8781316789903305113614) (lf 14430150867) (lf 14430150867)) (node (lf 16980549845) (lf 108862389141536) (lf 16980549845) (lf 16980549845))) (node (node (lf 85232590957988797898440714) (lf 125355600674856) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11363716799950966136852) (lf 8117206978352254140424) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 12913288357932669026334) (lf 114358739402766) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 141304358756543) (lf 120957285662756) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88521357615255) (lf 123159530176596) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221912093) (lf 7674728314962298044424) (lf 35738221912093) (lf 35738221912093)) (node (lf 9003074085041039229124) (lf 96766955749396) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195157) (lf 130857453863016) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188972293469052934) (lf 3342673) (lf 130855172161606) (lf 1188972293469052934)) (node (lf 8412526040113556504708) (lf 9150539909450900865052) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125358554259588) (lf 96766418878476) (lf 125358554259588) (lf 125358554259588)) (node (lf 7449976881) (lf 8560081968405024210970) (lf 7449976881) (lf 7449976881))) (node (node (lf 117110136348821) (lf 3539325) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915728511117) (lf 8412670162993851039802) (lf 103915728511117) (lf 103915728511117)) (node (lf 1098999269653364932) (lf 8560009904213916385294) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905574121656) (lf 8117450185926272122912) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 51131384569883) (lf 139649520484396) (lf 51131384569883) (lf 51131384569883)) (node (lf 1515671) (lf 9445399573259522048008) (lf 1515671) (lf 1515671)) (node (lf 12987084341976450596896) (lf 8781713106670514438158) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658083905) (lf 120958090969136) (lf 8658083905) (lf 8658083905))) (node (node (lf 8191210140077751713934) (lf 138553901154406) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472861) (lf 140746616209416) (lf 139101174472861) (lf 139101174472861)) (node (lf 1044962122311188646) (lf 8560172037099036901396) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3178785) (lf 8191291214212866113584) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 8781532987974186729532) (lf 1335431)) (node (lf 123708011454621) (lf 8264898035527627112476) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325087) (lf 7674512144379207122956) (lf 12819325087) (lf 12819325087)) (node (lf 136904835899593) (lf 8781641052375011262484) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887652997285959254020) (lf 3342687) (lf 129757271130206) (lf 9887652997285959254020)) (node (lf 26940786647049) (lf 9150539910550412492830) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035209) (lf 9445669791436188024844) (lf 128107132035209) (lf 128107132035209)) (node (lf 958563) (lf 8191291202118238208026) (lf 958563) (lf 958563))) (node (node (lf 7895918115861830975622) (lf 102265050841116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 131403519221903) (lf 1117019164847833190) (lf 131403519221903) (lf 131403519221903)) (node (lf 68725987057755) (lf 122055320911886) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224768237) (lf 120957285662756) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 121506572230797) (lf 138550545711156) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416524441) (lf 90169080578056) (lf 12416524441) (lf 12416524441)) (node (lf 15504007331) (lf 87970862596116) (lf 15504007331) (lf 15504007331)) (node (lf 1157564759124213952) (lf 1622086) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11074084997) (lf 3195197) (lf 114362363281476) (lf 11074084997)) (node (lf 1351717) (lf 9371720694350722990108) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 87970325725196) (lf 106115691323553) (lf 106115691323553)) (node (lf 8389501035) (lf 87971265249306) (lf 8389501035) (lf 8389501035))) (node (node (lf 10109185061857406386195) (lf 3244397) (lf 9445777922907221852254) (lf 10109185061857406386195)) (node (lf 128104984289445) (lf 8486529186987256873000) (lf 128104984289445) (lf 128104984289445)) (node (lf 1958111) (lf 9445804899425009385484) (lf 1958111) (lf 1958111)) (node (lf 8121131061) (lf 8781695098869074690074) (lf 8121131061) (lf 8121131061))) (node (node (lf 6789122479188201341064) (lf 117658348077086) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783081) (lf 6493884492663606050824) (lf 106114751783081) (lf 106114751783081)) (node (lf 138553499295956) (lf 8560136005003482988558) (lf 138553499295956) (lf 138553499295956)) (node (lf 9445872513899808129212) (lf 8560136017098110894116) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1302559) (lf 126456722931776) (lf 1302559) (lf 1302559)) (node (lf 35738222026797) (lf 7231916385199915925512) (lf 35738222026797) (lf 35738222026797)) (node (lf 130307497681061) (lf 107762072190996) (lf 130307497681061) (lf 130307497681061)) (node (lf 3244301) (lf 1900648) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 9445732872617296904260) (lf 11208302727)) (node (lf 99517413531813) (lf 9150422815860589019164) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445602263833815416992) (lf 9445471633052583362572) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8523735143) (lf 114359544709146) (lf 8523735143) (lf 8523735143))) (node (node (lf 83418980732527781374738436) (lf 3424633) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 26941055082509) (lf 9298113870836938735660) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 7231817309306648477710) (lf 1744981) (lf 1744981)) (node (lf 16443416757) (lf 122056528871456) (lf 16443416757) (lf 16443416757))) (node (node (lf 102265051635858) (lf 139649252048936) (lf 102265051635858) (lf 102265051635858)) (node (lf 101716973625493) (lf 8781289765007005958152) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843297) (lf 129751902421006) (lf 1843297) (lf 1843297)) (node (lf 1153061709118423230) (lf 130852890460196) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 88521357582479) (lf 125358687682646) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570745373) (lf 8707745983091911983112) (lf 68723570745373) (lf 68723570745373)) (node (lf 9003074083391570215076) (lf 8707655917696434176020) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375385) (lf 103365904662576) (lf 3375385) (lf 3375385)))) (node (node (node (lf 92919001325701) (lf 3473749) (lf 120960238452816) (lf 92919001325701)) (node (lf 3154452519) (lf 9371909845535072895004) (lf 3154452519) (lf 3154452519)) (node (lf 1468229558381068294) (lf 8707655913298387664908) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 8657952849) (lf 7305757414586021543962) (lf 8657952849) (lf 8657952849))) (node (node (lf 7822230218758660702340) (lf 3441023) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 130304812884133) (lf 8486529196882861523002) (lf 130304812884133) (lf 130304812884133)) (node (lf 1098999269653250196) (lf 6493992582353198022670) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389615675) (lf 120957017227296) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537319477261) (lf 13423198254) (lf 33537319477261) (lf 33537319477261)) (node (lf 104465954029718) (lf 7231817306008113594376) (lf 104465954029718) (lf 104465954029718)) (node (lf 123710025212065) (lf 84672327663636) (lf 123710025212065) (lf 123710025212065)) (node (lf 8658067553) (lf 130853695766576) (lf 8658067553) (lf 8658067553))) (node (node (lf 35736342749209) (lf 139654889193596) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401632412) (lf 8781641045777941495816) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7047274597) (lf 108861583835156) (lf 7047274597) (lf 7047274597)) (node (lf 3457315) (lf 122057602613296) (lf 3457315) (lf 3457315)))))) (node (node (node (node (node (lf 286725) (lf 3408169) (lf 8191345257408394657840) (lf 286725)) (node (lf 10625756950164884652056) (lf 6862900449926877265948) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523358271) (lf 8707908112678497615880) (lf 8523358271) (lf 8523358271)) (node (lf 66527500754985) (lf 8707800032884510294036) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 900812293645844612) (lf 3424599) (lf 140751448047696) (lf 900812293645844612)) (node (lf 11342766215) (lf 8486529180390187106332) (lf 11342766215) (lf 11342766215)) (node (lf 127008023044231) (lf 8560172032700990390284) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315726385) (lf 8781496940485470027802) (lf 7315726385) (lf 7315726385))) (node (node (lf 2080579607) (lf 86871619387416) (lf 2080579607) (lf 2080579607)) (node (lf 1062952877763625100) (lf 954873085050912832) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 118211594469526) (lf 8191093037137563779086) (lf 118211594469526) (lf 118211594469526)) (node (lf 17114816699) (lf 8560280130087163756576) (lf 17114816699) (lf 17114816699))) (node (node (lf 51131384569877) (lf 136351119769646) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362543145) (lf 87970057289736) (lf 4362543145) (lf 4362543145)) (node (lf 141302345375905) (lf 7674539170375017906196) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304359002361) (lf 127555966140476) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1409359877) (lf 3522869) (lf 127555966140476) (lf 1409359877)) (node (lf 1008911880453079196) (lf 6420241642551826022428) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9371810785588751483038) (lf 84671790792716) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1117020816129425576) (lf 9445732846229017837588) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 94568470126724) (lf 3391845) (lf 140753058660456) (lf 94568470126724)) (node (lf 57727649128457) (lf 7822203205952626606120) (lf 57727649128457) (lf 57727649128457)) (node (lf 1044949476249747592) (lf 130851279847436) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2056437) (lf 129752707727386) (lf 2056437) (lf 2056437))) (node (node (lf 31338296188949) (lf 125354795368476) (lf 31338296188949) (lf 31338296188949)) (node (lf 26941189365801) (lf 9372062998708729348180) (lf 26941189365801) (lf 26941189365801)) (node (lf 68725987057693) (lf 7231916388498450808846) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719085) (lf 140748495257636) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914654638221) (lf 123157785346106) (lf 103914654638221) (lf 103914654638221)) (node (lf 11585104751533025091610) (lf 96766150443016) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 59930430971973) (lf 90169885884436) (lf 59930430971973) (lf 59930430971973)) (node (lf 3252619) (lf 130855172161606) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 3440961) (lf 127556503011396) (lf 11074183301)) (node (lf 55528357437477) (lf 8412499009715336232988) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197728433) (lf 8117288045344570212364) (lf 141300197728433) (lf 141300197728433)) (node (lf 68726792429613) (lf 6493992588950267789338) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161240211) (lf 3457393) (lf 9445804950002544263272) (lf 14161240211)) (node (lf 128105521225897) (lf 9372080988917983051816) (lf 128105521225897) (lf 128105521225897)) (node (lf 22549364817) (lf 7231790287708884205582) (lf 22549364817) (lf 22549364817)) (node (lf 7852564533) (lf 7674584212968361459744) (lf 7852564533) (lf 7852564533))) (node (node (lf 828750302635262088) (lf 94569274638376) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105564995961004) (lf 9445363544462503018504) (lf 105564995961004) (lf 105564995961004)) (node (lf 1826911) (lf 8191237152325639897102) (lf 1826911) (lf 1826911)) (node (lf 14093889002893577404478) (lf 8191237164420267802660) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 52229017165839) (lf 14362935382) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570860085) (lf 8707655911099364409352) (lf 68723570860085) (lf 68723570860085)) (node (lf 134705812644037) (lf 122055723565076) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211535) (lf 127558113624156) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7305658333200028598407) (lf 3260747) (lf 9445804930211334963268) (lf 7305658333200028598407)) (node (lf 125906229502117) (lf 1026930676673052700) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459221259480481796) (lf 1146892) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 69826438291503) (lf 129752707727386) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516071190675) (lf 3187075) (lf 99516071190675) (lf 99516071190675)) (node (lf 59927477723173) (lf 9150539919346505515054) (lf 59927477723173) (lf 59927477723173)) (node (lf 121510330785989) (lf 8707556835206096961550) (lf 121510330785989) (lf 121510330785989)) (node (lf 1693419988130267192) (lf 96767761055776) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 33537319477275) (lf 13423181868) (lf 33537319477275) (lf 33537319477275)) (node (lf 1098981675520925844) (lf 6936642379230459625480) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 53332689952801) (lf 8781641049076476379150) (lf 53332689952801) (lf 53332689952801)) (node (lf 8658083965) (lf 9445723847825856102436) (lf 8658083965) (lf 8658083965))) (node (node (lf 105014032031887) (lf 138553498501216) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472891) (lf 8560226073697495678984) (lf 139101174472891) (lf 139101174472891)) (node (lf 61029808365639) (lf 8117414150532183326740) (lf 61029808365639) (lf 61029808365639)) (node (lf 3195163) (lf 8560172052492199690288) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286739) (lf 3522857) (lf 8560289146082511536176) (lf 286739)) (node (lf 106113677910173) (lf 8412426952121298173980) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228243487) (lf 9445804897225986129928) (lf 4228243487) (lf 4228243487)) (node (lf 8121032745) (lf 127553281785876) (lf 8121032745) (lf 8121032745))) (node (node (lf 106507) (lf 3178845) (lf 9445777915210640457808) (lf 106507)) (node (lf 11745419399) (lf 9150620974244193681436) (lf 11745419399) (lf 11745419399)) (node (lf 110514274869385) (lf 108861046964236) (lf 110514274869385) (lf 110514274869385)) (node (lf 8657903665) (lf 8560172040397571784730) (lf 8657903665) (lf 8657903665))) (node (node (lf 5838725143) (lf 138548666662936) (lf 5838725143) (lf 5838725143)) (node (lf 61026184060943) (lf 1026937276695609428) (lf 61026184060943) (lf 61026184060943)) (node (lf 6241869907) (lf 9445471634152094990350) (lf 6241869907) (lf 6241869907)) (node (lf 70926889492541) (lf 9445804910420125663264) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 88521223397517) (lf 105565196386356) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526453) (lf 8560009900915381501960) (lf 12953526453) (lf 12953526453)) (node (lf 1153045214564843680) (lf 8707556838504631844884) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304358772929) (lf 120959433146436) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 8191345264005464424508) (lf 2483134469)) (node (lf 2617548835) (lf 900814493943431196) (lf 2617548835) (lf 2617548835)) (node (lf 70922862469153) (lf 7674539165976971395084) (lf 70922862469153) (lf 70922862469153)) (node (lf 7449976939) (lf 8781713109969049321492) (lf 7449976939) (lf 7449976939))) (node (node (lf 1215997190170861578) (lf 3408231) (lf 8560289170271767347292) (lf 1215997190170861578)) (node (lf 92919941079177) (lf 954873083440300072) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712327) (lf 8707854071681992327180) (lf 1712327) (lf 1712327)) (node (lf 2056403) (lf 8560280126788628873242) (lf 2056403) (lf 2056403))) (node (node (lf 88520954929301) (lf 139648446742556) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362477615) (lf 9150621013826612281444) (lf 4362477615) (lf 4362477615)) (node (lf 12839492374438441861148) (lf 8560081961807954444302) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224522429) (lf 8117360116132747804708) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506572181645) (lf 138550948364346) (lf 121506572181645) (lf 121506572181645)) (node (lf 138001394393243) (lf 1114120) (lf 138001394393243) (lf 138001394393243)) (node (lf 59930162274341) (lf 90169885884436) (lf 59930162274341) (lf 59930162274341)) (node (lf 3383707) (lf 122059750096976) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 8191345268403510935620) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 7084360458003596869660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197695649) (lf 90169349013516) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906668716) (lf 8117306067439661121562) (lf 15906668716) (lf 15906668716))) (node (node (lf 29138736029715) (lf 3391859) (lf 29138736029715) (lf 29138736029715)) (node (lf 8560118009301034123428) (lf 7822257251347178405932) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107603027) (lf 8191020979543525720078) (lf 6107603027) (lf 6107603027)) (node (lf 16712114389) (lf 8707601881097975398432) (lf 16712114389) (lf 16712114389))) (node (node (lf 50029859676187) (lf 105564391079976) (lf 50029859676187) (lf 50029859676187)) (node (lf 33538661720085) (lf 6936615357632695353352) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332690001951) (lf 9445615749340171108366) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358985951) (lf 8560181053094384680996) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 52228882915343) (lf 16644636792) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221977645) (lf 8560136001704948105224) (lf 35738221977645) (lf 35738221977645)) (node (lf 134706081079461) (lf 140747421515796) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326223) (lf 129757271130206) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1188963496369373188) (lf 3211601) (lf 122059079008326) (lf 1188963496369373188)) (node (lf 8412526040113757855906) (lf 1144024266984898588) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 116561655931012) (lf 130851279847436) (lf 116561655931012) (lf 116561655931012)) (node (lf 7449976937) (lf 96767358402586) (lf 7449976937) (lf 7449976937))) (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (node (lf 103915728511141) (lf 954873084245606452) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510330671253) (lf 6936696425724523053070) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754200461544) (lf 8560136014899087638560) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 51129237069845) (lf 126455380754476) (lf 51129237069845) (lf 51129237069845)) (node (lf 1396149973103722518) (lf 8191020976244990836744) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 70925010313249) (lf 8707908115977032499214) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023808609) (lf 103365904662576) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8191210140627843104918) (lf 138553766936676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557138605) (lf 127552476479496) (lf 106115557138605) (lf 106115557138605)) (node (lf 131407277777095) (lf 107762072190996) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375389) (lf 8117459201921619902512) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3440943) (lf 8781713125362212110384) (lf 1204357)) (node (lf 123708011454623) (lf 6862945485923151052828) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575583) (lf 5682263784414951669772) (lf 12953575583) (lf 12953575583)) (node (lf 136904835915977) (lf 8191345242015231868948) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1206980094170578948) (lf 3342685) (lf 130856648556636) (lf 1206980094170578948)) (node (lf 1384489) (lf 9372080982320913285148) (lf 1384489) (lf 1384489)) (node (lf 128107132035269) (lf 8117504218126684389388) (lf 128107132035269) (lf 128107132035269)) (node (lf 13577299093589848621104) (lf 8117459189826991996954) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 14429642899) (lf 94568469331996) (lf 14429642899) (lf 14429642899)) (node (lf 131403519221927) (lf 1026943873765376096) (lf 131403519221927) (lf 131403519221927)) (node (lf 6376087579) (lf 114358739402766) (lf 6376087579) (lf 6376087579)) (node (lf 114852675792889672658419772) (lf 108862657576996) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914386186389) (lf 125356405981236) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526441) (lf 6493992579054663139336) (lf 12953526441) (lf 12953526441)) (node (lf 7181492323) (lf 6936696429023057936404) (lf 7181492323) (lf 7181492323)) (node (lf 141303956119745) (lf 130855037943876) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4630814725) (lf 3440955) (lf 8707908141265799938108) (lf 4630814725)) (node (lf 15235063971) (lf 8486276978811053899804) (lf 15235063971) (lf 15235063971)) (node (lf 106115691421873) (lf 8559982881516640485388) (lf 106115691421873) (lf 106115691421873)) (node (lf 13355992209000642732130) (lf 87971265249306) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 95668115988614) (lf 3539303) (lf 8781713149551467921500) (lf 95668115988614)) (node (lf 128104447402121) (lf 8486457129393218813992) (lf 128104447402121) (lf 128104447402121)) (node (lf 1827015) (lf 8707908114877520871436) (lf 1827015) (lf 1827015)) (node (lf 8389599349) (lf 8781650062872800903194) (lf 8389599349) (lf 8389599349))) (node (node (lf 101715631349909) (lf 105563719991326) (lf 101715631349909) (lf 101715631349909)) (node (lf 11215908654132681343016) (lf 9298276032309361573990) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123709890928797) (lf 7305757407988951777294) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104127525053) (lf 7305757420083579682852) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8117414157133615939732) (lf 117660629778496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 137451705688218) (lf 129751499767816) (lf 137451705688218) (lf 137451705688218)) (node (lf 128108474425541) (lf 8781388850795878055956) (lf 128108474425541) (lf 128108474425541)) (node (lf 3326217) (lf 140751448047696) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 8560289157077627813956) (lf 4765048839)) (node (lf 99517145063587) (lf 7822257242551085383708) (lf 99517145063587) (lf 99517145063587)) (node (lf 9445602264933595545760) (lf 8117306059743079727116) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1957999) (lf 96767358402586) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (node (lf 8560118009301034107016) (lf 1117002670294368300) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14295916691) (lf 9445399576558056931342) (lf 14295916691) (lf 14295916691)) (node (lf 16980549813) (lf 114359947362336) (lf 16980549813) (lf 16980549813))) (node (node (lf 837756402579759250) (lf 126455112319016) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363716797751741415444) (lf 8190993954647226564616) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 17114603743) (lf 120955809267726) (lf 17114603743) (lf 17114603743)) (node (lf 140203773386943) (lf 122056797306916) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88521357615247) (lf 125358553464916) (lf 88521357615247) (lf 88521357615247)) (node (lf 33538661785629) (lf 107761266884616) (lf 33538661785629) (lf 33538661785629)) (node (lf 9003074085041039229092) (lf 8117360107336654782484) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227925) (lf 140753058660456) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1188972293469052932) (lf 3375445) (lf 140750776959046) (lf 1188972293469052932)) (node (lf 8412526040113757855876) (lf 9298113862040845713436) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 8117360102938608271372) (lf 1630279) (lf 1630279)) (node (lf 8657952873) (lf 8707655920994969059354) (lf 8657952873) (lf 8657952873))) (node (node (lf 6641530511650192507012) (lf 3359103) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 130304812916909) (lf 8486457139288823463994) (lf 130304812916909) (lf 130304812916909)) (node (lf 990909030104334484) (lf 8707583856803861233678) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754200363192) (lf 8560172043696106668064) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 18143888187405) (lf 98967723868206) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564839) (lf 6051225685288554807304) (lf 1564839) (lf 1564839)) (node (lf 12987084341976316379168) (lf 9445804900524521013262) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 70927023611969) (lf 122057602613296) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1318945) (lf 139653412798566) (lf 1318945) (lf 1318945)) (node (lf 139100905971869) (lf 8191345235418162102280) (lf 139100905971869) (lf 139100905971869)) (node (lf 1071984270166769830) (lf 8707745989688981749780) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3211553) (lf 8707800048277673082928) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1335443) (lf 3178801) (lf 108864268189756) (lf 1335443)) (node (lf 123708011454617) (lf 8486258964412544385052) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325179) (lf 8117234002149041668108) (lf 17114325179) (lf 17114325179)) (node (lf 136904835899561) (lf 9445723839029763080212) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 94568470126724) (lf 3440993) (lf 130856782774366) (lf 94568470126724)) (node (lf 57727649128485) (lf 9298113863140357341214) (lf 57727649128485) (lf 57727649128485)) (node (lf 1044949476249747652) (lf 120955675049996) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1007715) (lf 8560226083593100328986) (lf 1007715) (lf 1007715))) (node (node (lf 1253401) (lf 105563585773596) (lf 1253401) (lf 1253401)) (node (lf 1071953480082833550) (lf 8412724220483030745172) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 53332555816989) (lf 127552879132686) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224768221) (lf 122056797306916) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 121508719730843) (lf 139650057355316) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711622825) (lf 8117306057544056471560) (lf 16711622825) (lf 16711622825)) (node (lf 126459139874978) (lf 8117288049742616723476) (lf 126459139874978) (lf 126459139874978)) (node (lf 1157564758855778496) (lf 120959567364166) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 13221568645) (lf 3309885) (lf 8560226106682844512324) (lf 13221568645)) (node (lf 24741763391523) (lf 6862972507520915324956) (lf 24741763391523) (lf 24741763391523)) (node (lf 141300197744817) (lf 6493974566855176880140) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315742765) (lf 8117288053041151606810) (lf 7315742765) (lf 7315742765))) (node (node (lf 10134659219) (lf 3309933) (lf 8781713150650979549278) (lf 10134659219)) (node (lf 101716168319113) (lf 9150611973642008690728) (lf 101716168319113) (lf 101716168319113)) (node (lf 1826959) (lf 6051198666989325418510) (lf 1826959) (lf 1826959)) (node (lf 8389566565) (lf 9445777885523826507802) (lf 8389566565) (lf 8389566565))) (node (node (lf 720660063086346376) (lf 123155906297886) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106114751766697) (lf 76974940848136) (lf 106114751766697) (lf 106114751766697)) (node (lf 123160135106716) (lf 8707709957593427836942) (lf 123160135106716) (lf 123160135106716)) (node (lf 9335178535360133824700) (lf 8707709969688055742500) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 18144022454287) (lf 136352327729216) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738222026781) (lf 96766150443016) (lf 35738222026781) (lf 35738222026781)) (node (lf 125909316706469) (lf 108861583835156) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260685) (lf 1933420) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 8707908145663846449220) (lf 13355786375)) (node (lf 125905692598437) (lf 9297996768450533867548) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 96766418878476) (lf 565315) (lf 565315)) (node (lf 7449927727) (lf 1261594) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980840616371656237074) (lf 3449251) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 59926672416805) (lf 9371900847131911159852) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132995625029) (lf 84671925010446) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 127554087092256) (lf 2039929) (lf 2039929))) (node (node (lf 102265185853586) (lf 95669054717996) (lf 102265185853586) (lf 102265185853586)) (node (lf 103915996881045) (lf 9445372551661757775880) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332690051153) (lf 130851414065166) (lf 53332690051153) (lf 53332690051153)) (node (lf 1153061708313116862) (lf 140748495257636) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 105014166282383) (lf 138552827412566) (lf 105014166282383) (lf 105014166282383)) (node (lf 95509714830349899919622172) (lf 8781532959386884407304) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9003074085041038983332) (lf 8781442893991406600212) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408153) (lf 7674728336952530599984) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110511187370117) (lf 3490133) (lf 122059750096976) (lf 110511187370117)) (node (lf 6912548903) (lf 8412724189696705167388) (lf 6912548903) (lf 6912548903)) (node (lf 15503794375) (lf 8781442889593360089100) (lf 15503794375) (lf 15503794375)) (node (lf 8657952817) (lf 103364428267546) (lf 8657952817) (lf 8657952817))) (node (node (lf 7822230220957683957892) (lf 3473791) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 130303739076749) (lf 9150611983537613340730) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 6936714440123032567822) (lf 1761367) (lf 1761367)) (node (lf 8523833403) (lf 122056528871456) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129505521677) (lf 116559910174766) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515577) (lf 84671522357256) (lf 1515577) (lf 1515577)) (node (lf 141302345490641) (lf 6493947549655459119124) (lf 141302345490641) (lf 141302345490641)) (node (lf 8658067521) (lf 107764756545596) (lf 8658067521) (lf 8658067521))) (node (node (lf 53328528793625) (lf 6641530511643681980440) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808193998979228) (lf 9445723832432693313544) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 66527500755045) (lf 8117459186528457113620) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195173) (lf 127555160834096) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155655) (lf 3424553) (lf 8560280138883256778800) (lf 155655)) (node (lf 10625756967207516225564) (lf 7822131141761518780444) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228341807) (lf 9445777875628221857800) (lf 4228341807) (lf 4228341807)) (node (lf 8121032805) (lf 9445669795834234535956) (lf 8121032805) (lf 8121032805))) (node (node (lf 7379454317793297612932) (lf 3473751) (lf 8560280156475442823248) (lf 7379454317793297612932)) (node (lf 15503532199) (lf 9150611967044938924060) (lf 15503532199) (lf 15503532199)) (node (lf 1035945575462789254) (lf 8707745985290935238668) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8657936465) (lf 107762474844186) (lf 8657936465) (lf 8657936465))) (node (node (lf 5838675991) (lf 98966247473176) (lf 5838675991) (lf 5838675991)) (node (lf 1433647) (lf 9150593972437638709312) (lf 1433647) (lf 1433647)) (node (lf 122060220711062) (lf 8560027918612425900046) (lf 122060220711062) (lf 122060220711062)) (node (lf 139654890217658) (lf 8707854082677108604960) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 51131384569869) (lf 138550143057966) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120705081) (lf 6936696422425988169736) (lf 8120705081) (lf 8120705081)) (node (lf 1153045214564942032) (lf 84672327663636) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304359002337) (lf 129754989428796) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 129754989428796) (lf 2483101701)) (node (lf 1008911880453079192) (lf 6641602571436743295004) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1581121) (lf 6493947545257412608012) (lf 1581121) (lf 1581121)) (node (lf 1049465172316979368) (lf 8707908119275567382548) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1171471) (lf 3424613) (lf 130857722298476) (lf 1171471)) (node (lf 89464347826477860678582308) (lf 9297942731852075089960) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1044949476249731208) (lf 140746884644876) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2007267) (lf 130852219371546) (lf 2007267) (lf 2007267))) (node (node (lf 31337759285257) (lf 126454307012636) (lf 31337759285257) (lf 31337759285257)) (node (lf 3288719405) (lf 9372081013107238862932) (lf 3288719405) (lf 3288719405)) (node (lf 68725718556701) (lf 96766553096206) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719069) (lf 7231916400593078714404) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506840682637) (lf 125356808634426) (lf 121506840682637) (lf 121506840682637)) (node (lf 1414197357230645274) (lf 103363220307976) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 59930430971941) (lf 6493992585651732906004) (lf 59930430971941) (lf 59930430971941)) (node (lf 3326211) (lf 140750776959046) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 129755526299716) (lf 13221666949)) (node (lf 55528894308389) (lf 9150368772665060474908) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197728417) (lf 8560009903114404757516) (lf 141300197728417) (lf 141300197728417)) (node (lf 13429788191944845590572) (lf 6936714446720102334490) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 945840594210685075) (lf 3482023) (lf 9445804952201567518828) (lf 945840594210685075)) (node (lf 128104984289417) (lf 6862999537914772619308) (lf 128104984289417) (lf 128104984289417)) (node (lf 15101206729) (lf 7674512145478718750734) (lf 15101206729) (lf 15101206729)) (node (lf 112434676557187076642734132) (lf 90170691190816) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1269787) (lf 95668786282536) (lf 1269787) (lf 1269787)) (node (lf 105564995961000) (lf 5460875831733246869512) (lf 105564995961000) (lf 105564995961000)) (node (lf 53332690034775) (lf 8560172033800502018062) (lf 53332690034775) (lf 53332690034775)) (node (lf 14093889002893577273406) (lf 8707745998485074772004) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 17044242358287) (lf 15034024032) (lf 17044242358287) (lf 17044242358287)) (node (lf 33539064438813) (lf 8781442887394336833544) (lf 33539064438813) (lf 33539064438813)) (node (lf 134705812644005) (lf 127553281785876) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244303) (lf 129757136912476) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122313) (lf 3293515) (lf 114362497499206) (lf 1122313)) (node (lf 125905692565637) (lf 1035937875927810076) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940565910645915652) (lf 120955675049996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 17114718439) (lf 130852219371546) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (node (lf 59926403915789) (lf 9298276001523035996206) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330785941) (lf 8781343811501069385742) (lf 121510330785941) (lf 121510330785941)) (node (lf 1693423836756508728) (lf 8707655924293503942688) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 51129505521691) (lf 116559775957036) (lf 51129505521691) (lf 51129505521691)) (node (lf 1098979476296204436) (lf 7674512142180183867400) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 70925010329633) (lf 8560289127390813863950) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841377) (lf 8707863092075386617892) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 122606218076303) (lf 139653010145376) (lf 122606218076303) (lf 122606218076303)) (node (lf 103916399665325) (lf 8707800026287440527368) (lf 103916399665325) (lf 103916399665325)) (node (lf 13208364209916567371814) (lf 8560136008302017871892) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3244315) (lf 8707746005082144538672) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548883) (lf 3391789) (lf 8781650074967428808752) (lf 548883)) (node (lf 123705863954589) (lf 9297870667660967264284) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341871) (lf 78074720927756) (lf 8523341871) (lf 8523341871)) (node (lf 136904835916005) (lf 129752305074196) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 122891) (lf 3195229) (lf 122060555403356) (lf 122891)) (node (lf 15503581351) (lf 9298194926834138529820) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035271) (lf 8560181039900245147660) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047094321) (lf 8707745992987516633114) (lf 7047094321) (lf 7047094321))) (node (node (lf 10671562903) (lf 139648178307096) (lf 10671562903) (lf 10671562903)) (node (lf 61026049777679) (lf 1035944475950366804) (lf 61026049777679) (lf 61026049777679)) (node (lf 8255152219) (lf 96766553096206) (lf 8255152219) (lf 8255152219)) (node (lf 70926889361469) (lf 96768029491236) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 103914654638235) (lf 13423247412) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416622761) (lf 8707583853505326350344) (lf 12416622761) (lf 12416622761)) (node (lf 1153045214430625952) (lf 8781343814799604269076) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141304224751841) (lf 122058944790596) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4630618117) (lf 3522871) (lf 8560280145480326545468) (lf 4630618117)) (node (lf 6644080675) (lf 7822194192156302082076) (lf 6644080675) (lf 6644080675)) (node (lf 96718788228421268288241712) (lf 84671790792716) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315742819) (lf 9445795896623801139220) (lf 7315742819) (lf 7315742819))) (node (node (lf 9961448981879698046982) (lf 3424615) (lf 8707863122861712195676) (lf 9961448981879698046982)) (node (lf 128104447402149) (lf 1026930677478359080) (lf 128104447402149) (lf 128104447402149)) (node (lf 1827025) (lf 8781641047976964751372) (lf 1827025) (lf 1827025)) (node (lf 1859795) (lf 8781641055673546145818) (lf 1859795) (lf 1859795))) (node (node (lf 84122774184073) (lf 92369580261406) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737416605737) (lf 9298194966416557129828) (lf 35737416605737) (lf 35737416605737)) (node (lf 12839492372788973043740) (lf 8707655914397899292686) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104664527069) (lf 8191147092427720228900) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121508719730837) (lf 139650460008506) (lf 121508719730837) (lf 121508719730837)) (node (lf 104466222637210) (lf 120955406614536) (lf 104466222637210) (lf 104466222637210)) (node (lf 64328208785445) (lf 8117306064141126238228) (lf 64328208785445) (lf 64328208785445)) (node (lf 3178761) (lf 127557308317776) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 8560280149878373056580) (lf 4764803079)) (node (lf 88255274414891845003001860) (lf 900818891990007836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197630113) (lf 6493992581253686394892) (lf 141300197630113) (lf 141300197630113)) (node (lf 16913375404) (lf 8191093043734633545754) (lf 16913375404) (lf 16913375404))) (node (node (lf 46730922074131) (lf 3473779) (lf 46730922074131) (lf 46730922074131)) (node (lf 8560081976655523119240) (lf 9297996777246626889772) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5704933395) (lf 8559955861018387841038) (lf 5704933395) (lf 5704933395)) (node (lf 16712114357) (lf 9445471644047699640352) (lf 16712114357) (lf 16712114357))) (node (node (lf 85231410240267290920763402) (lf 13423149096) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 64324987297813) (lf 7231763262812585050120) (lf 64324987297813) (lf 64324987297813)) (node (lf 69825498701855) (lf 108861181181966) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358887647) (lf 114360215797796) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 52231030431771) (lf 16913072252) (lf 52231030431771) (lf 52231030431771)) (node (lf 35738221977629) (lf 8707709954294892953608) (lf 35738221977629) (lf 35738221977629)) (node (lf 130307497435301) (lf 7231916391796985692180) (lf 130307497435301) (lf 130307497435301)) (node (lf 3358995) (lf 130856782774366) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1188972292462395396) (lf 3244369) (lf 127556637229126) (lf 1188972292462395396)) (node (lf 8412490009117514285188) (lf 8265096193911231774748) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125357748953220) (lf 140746884644876) (lf 125357748953220) (lf 125357748953220)) (node (lf 8657952877) (lf 8117360110635189665818) (lf 8657952877) (lf 8657952877))) (node (node (lf 99516071190661) (lf 3441021) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318390243469) (lf 1026930678283665460) (lf 97318390243469) (lf 97318390243469)) (node (lf 134705007206549) (lf 87970459942926) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153058410180968632) (lf 8707709967489032486944) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 33537051025421) (lf 136350985551916) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564857) (lf 8707529810309797806088) (lf 1564857) (lf 1564857)) (node (lf 70925010214945) (lf 8781695092272004923406) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023808577) (lf 107763951239216) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8191210140627843104910) (lf 139653278580836) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557138589) (lf 129751499767816) (lf 106115557138589) (lf 106115557138589)) (node (lf 1071984270166999238) (lf 8117450179329202356244) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3440927) (lf 114361021104176) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 107764756545596) (lf 1335429)) (node (lf 106113677893785) (lf 900812294920142876) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114341567) (lf 6493920523659648335884) (lf 17114341567) (lf 17114341567)) (node (lf 136904835915945) (lf 8560280123490093989908) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1206988890263601156) (lf 3162463) (lf 140752253354076) (lf 1206988890263601156)) (node (lf 22542605918217) (lf 7822176178857304195102) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 8560226075896518934540) (lf 114912455598217) (lf 114912455598217)) (node (lf 13577380159482652917808) (lf 8191246166121964421146) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 10671546503) (lf 95667980976156) (lf 10671546503) (lf 10671546503)) (node (lf 105015240155279) (lf 1035953272043389028) (lf 105015240155279) (lf 105015240155279)) (node (lf 1810525) (lf 1163278) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 114360215797796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230805) (lf 126455917625396) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526425) (lf 7231862342004387381256) (lf 12953526425) (lf 12953526425)) (node (lf 15504023779) (lf 7231844334202947633172) (lf 15504023779) (lf 15504023779)) (node (lf 1157564759124410592) (lf 140750642741316) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 8781695117560772362300) (lf 9463472261)) (node (lf 15235080355) (lf 9150359765465805717532) (lf 15235080355) (lf 15235080355)) (node (lf 106115691421857) (lf 8707556834106585333772) (lf 106115691421857) (lf 106115691421857)) (node (lf 1941613) (lf 6936696432321592819738) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3441003) (lf 9445804943405474496604) (lf 1204243)) (node (lf 101716705222821) (lf 9298113868637915480104) (lf 101716705222821) (lf 101716705222821)) (node (lf 1958087) (lf 8781695091172493295628) (lf 1958087) (lf 1958087)) (node (lf 8121131109) (lf 9445732849527552720922) (lf 8121131109) (lf 8121131109))) (node (node (lf 101715094446217) (lf 13423067166) (lf 101715094446217) (lf 101715094446217)) (node (lf 97318524526761) (lf 9372081023002843512934) (lf 97318524526761) (lf 97318524526761)) (node (lf 139103322218653) (lf 103363622961166) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345131196) (lf 103365099356196) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8117414155484147122316) (lf 123158187999296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 130851011411976) (lf 1548349) (lf 1548349)) (node (lf 128108474425509) (lf 96766955749396) (lf 128108474425509) (lf 128108474425509)) (node (lf 3178765) (lf 1802332) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 8707863109667572662340) (lf 9597689991)) (node (lf 99517413499043) (lf 8264979100320919928860) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602264933595480224) (lf 8560027917512914272268) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7449960551) (lf 103364428267546) (lf 7449960551) (lf 7449960551))) (node (node (lf 46732801187861) (lf 3375481) (lf 46732801187861) (lf 46732801187861)) (node (lf 1417261) (lf 8265096202707324796972) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 84671925010446) (lf 14430134419) (lf 14430134419)) (node (lf 16443547861) (lf 1310752) (lf 16443547861) (lf 16443547861))) (node (node (lf 86871888846994) (lf 136350717116456) (lf 86871888846994) (lf 86871888846994)) (node (lf 103916265447589) (lf 8559928836122088685576) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101321375) (lf 122055320911886) (lf 15101321375) (lf 15101321375)) (node (lf 1153061709118554334) (lf 127554355527716) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 105014166282395) (lf 138552693194836) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570810925) (lf 8191237149027105013768) (lf 68723570810925) (lf 68723570810925)) (node (lf 8707908163813707907236) (lf 8191147083631627206676) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277077) (lf 130857722298476) (lf 3277077) (lf 3277077)))) (node (node (node (lf 92919001325703) (lf 3391829) (lf 8191345269503022563398) (lf 92919001325703)) (node (lf 1368103) (lf 9371900838335818137628) (lf 1368103) (lf 1368103)) (node (lf 1468229559387742274) (lf 8191147079233580695564) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 7449944145) (lf 8781442897289941483546) (lf 7449944145) (lf 7449944145))) (node (node (lf 7822122132367603810436) (lf 3383707) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 130304007577741) (lf 9150539925943575281722) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098999269653364884) (lf 8781370833098833657870) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056315) (lf 108862389141536) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477269) (lf 102266258800686) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564823) (lf 84671522357256) (lf 1564823) (lf 1564823)) (node (lf 123710025212113) (lf 5903651739295679725588) (lf 123710025212113) (lf 123710025212113)) (node (lf 8658067577) (lf 127555160834096) (lf 8658067577) (lf 8658067577))) (node (node (lf 18144022470681) (lf 138555109113976) (lf 18144022470681) (lf 18144022470681)) (node (lf 7084401006900703232156) (lf 8560280116893024223240) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1071983720075411622) (lf 8781532965983954173972) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3277089) (lf 8781587024572645507120) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 89070240841860) (lf 3309873) (lf 114361826410556) (lf 89070240841860)) (node (lf 864779649745649816) (lf 9150341751067296202780) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819226783) (lf 8559955859918876213260) (lf 12819226783) (lf 12819226783)) (node (lf 128108474212521) (lf 8560289130689348747284) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10470137988) (lf 3473761) (lf 140752387571806) (lf 10470137988)) (node (lf 31338833158153) (lf 9298194927933650157598) (lf 31338833158153) (lf 31338833158153)) (node (lf 936859236700815496) (lf 122055186694156) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1007699) (lf 120956614574106) (lf 1007699) (lf 1007699))) (node (node (lf 13745439023113) (lf 13423050780) (lf 13745439023113) (lf 13745439023113)) (node (lf 1071961176731410574) (lf 9298185950421209350228) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 51133398294557) (lf 129751902421006) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180253) (lf 127554355527716) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88521223348365) (lf 105565599039546) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622809) (lf 8560027915313891016712) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 8560009907512451268628) (lf 1876069) (lf 1876069)) (node (lf 1157563659344150720) (lf 122059079008326) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 9445669822222513602628) (lf 10000375941)) (node (lf 55528088969251) (lf 900815593455075356) (lf 55528088969251) (lf 55528088969251)) (node (lf 141300197744801) (lf 6936696424625011425292) (lf 141300197744801) (lf 141300197744801)) (node (lf 8389501029) (lf 8560009910810986151962) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403094675) (lf 3285391) (lf 9445804944504986124382) (lf 10403094675)) (node (lf 128105521160357) (lf 9150620980841263448104) (lf 128105521160357) (lf 128105521160357)) (node (lf 1958031) (lf 81373390077966) (lf 1958031) (lf 1958031)) (node (lf 8389566549) (lf 8781713113267584204826) (lf 8389566549) (lf 8389566549))) (node (node (lf 828750302635278484) (lf 136350046027806) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 864788446912544936) (lf 8559919828922833928200) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 138553499295900) (lf 8781496933888400261134) (lf 138553499295900) (lf 138553499295900)) (node (lf 9445872510601273245884) (lf 8781496945983028166692) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 52229017165851) (lf 138551351017536) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311931) (lf 8117360100739585015816) (lf 68723839311931) (lf 68723839311931)) (node (lf 134706081112293) (lf 114359142055956) (lf 134706081112293) (lf 134706081112293)) (node (lf 3293453) (lf 1949806) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 8781695121958818873412) (lf 11208351879)) (node (lf 125906229469349) (lf 9371783744745506291740) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 103363488743436) (lf 581699) (lf 581699)) (node (lf 8523735087) (lf 120956614574106) (lf 8523735087) (lf 8523735087))) (node (node (lf 83418980840616371454885892) (lf 3473785) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33538393350157) (lf 9298167914032467279916) (lf 33538393350157) (lf 33538393350157)) (node (lf 64327672045637) (lf 8117261024846317568014) (lf 64327672045637) (lf 64327672045637)) (node (lf 1693423836756607080) (lf 129753110380576) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 1286173) (lf 98967589650476) (lf 1286173) (lf 1286173)) (node (lf 134702322458773) (lf 6051198663690790535176) (lf 134702322458773) (lf 134702322458773)) (node (lf 70925010329693) (lf 140747018862606) (lf 70925010329693) (lf 70925010329693)) (node (lf 1148555359906676926) (lf 8191345250811324891172) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 122606352326799) (lf 139652339056726) (lf 122606352326799) (lf 122606352326799)) (node (lf 95509714816837451367415836) (lf 108860778528776) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892455) (lf 7231970434992514236436) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 107763951239216) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261243017) (lf 3539285) (lf 127557308317776) (lf 110512261243017)) (node (lf 6912598055) (lf 9150593952646429409308) (lf 6912598055) (lf 6912598055)) (node (lf 127008023060679) (lf 8117414146134136815628) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449747505) (lf 8117414153830718210074) (lf 7449747505) (lf 7449747505))) (node (node (lf 7822230220957885309060) (lf 3539327) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 130304812884109) (lf 9298194943326812946490) (lf 130304812884109) (lf 130304812884109)) (node (lf 1540282755446358038) (lf 7231862345302922264590) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 8255135803) (lf 127554087092256) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384602653) (lf 123156980039726) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362543157) (lf 8117261021547782684680) (lf 4362543157) (lf 4362543157)) (node (lf 141302345474257) (lf 6936669407425293664276) (lf 141302345474257) (lf 141302345474257)) (node (lf 8658034785) (lf 108864268189756) (lf 8658034785) (lf 8658034785))) (node (node (lf 53328528777241) (lf 900805697581842456) (lf 53328528777241) (lf 53328528777241)) (node (lf 1564735) (lf 8560289124092278980616) (lf 1564735) (lf 1564735)) (node (lf 57731273498665) (lf 114359142055956) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227941) (lf 129754184122416) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p34969 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47da3dac83f0f6948961738f1081170b1c044c0890026022a911c7110a59488602791d884eb0afc1bd426d84ea005c136521f83c60dea164c2c906f520be1b68849105d1f9647387e4a43b007407d521b8c5618a42cb85f68dd31ba43cf5219893e189a90bc03b058209d261fd215187e30a40b38c7ea42b48540b1817d1cfd485677581711c6d484e1708c5e99531ec43dcc8e70f7122fe024846e885b10b48154893912622fc4284c33a42632a40b98c32a42705bc0c38eaaa423389c270905c988b015c01c8080986347e429f4c21984205ec0b2817f18613086622818702e63082622cc4502de38f2907c9c1136e1db44de48af91ba22ba906c79b0e7a1b243ce46eb8dd61e62466c8cd0d45482e01f8193017e03f2904c01b04dd1fc645187f0a40f00bc2d287a4a397043c8e55205911e21b23e9c7b100eb239c3e9407380ea00040395139821e44e2901c7bd0fee08223eac8d50fa91f8e3f188e51095221646e88848fe71f8c47287f28ff320fc3fc52018852081a43bc44d06f61bac3cf47dd8fba21da8ffc0b901b147f601d8139057a022a8fdc41b23f31c0c1d851f7806e027a41dc8e7107547d62af852ca3e704dc1bd51f18266020a8f7c13506f547b624b91ce8f8320fc3e047f7917e1fda8f5c56f1f4d223e473888e905320a41b651e98da61cda8f3c0430b9211ba8f2c0bf02ad478e0d3809ea3c3008c04b51df8b4a16a47b451dd8ade425a8edc1a904514766011806e8fd322fc3f451d785da0cfa226c43f089a0dea8ead08f0ad63bf28e9c5692095207e44c881ea32700bc8c940a5802a02928e8c2c9026e021a8e7c04709da11b28e6c08d005605d404a51cb810a020c1cd813e83b7076c0ee837aa39309f486448bd913222f28e3c04908e147161cd8142822b04542815161883a45821f3c3e706ca0d8c1d7804504ae02fc00f51c38df21d9432f8744a38303ac8dfc39106c946f603687c38f8623943d741f386e60dbc0f951bb8af614fa434c869095546e6426886ca36f00bc8dac097236713148d8c7c1107e21ca8d7c41708a545d604b87bb00de1ece46a87b291eb45d447a48b991ce22e28d6c84306a546ae1cf90faa35314847fc51a782960e928d2c37306de07a28d1c841234323dc47a519f873a1bba8cec515039a05428cdd191012d46663e2884d91ce21328c9d1930129465e31084faa32b134c282519388c646463e0883f10a9463e42d88d50f8d20c647b8830a31b05c46c0518b850e17ca1cac6d1072a0fc412f8362a31316cc358518783de0d4a8c2c39d22b5460e1418320a3031ab439c50ef854e0db48778802a2ff171c138517d830e379a412c18518611eae3d58824a2f71c043ab517991da21da71cc16d1c7145de1f8838d0daa0d928bac8f711ad45c61c59170a2e745bc1544809918e2022422c84511b7237446d516b879a45aa8b8c2a90dcb1b948b7c809118e237a8b6c38d06c935fe0b18d7e9aef35dc0b78d94a2d70e2c35d82430dca0d440f7c82111b107ae0f5837703dd1fd610287b911ce1fd28b4cd7f02e237928b3c6d50e71211e3d58846a2cb3ab465581631e091f7e46e87de9163221c46388b091971b3c1c986ee8fbb23b43ee47ad8f5a232c35151638b2e17ca421c843104323b441051618e0a1d6a413c7ad104e0db28afc845100f237440348ab91ee22aa8aec12b06da43bc3ed515b8d921bba462c8c7118945660be8d76a2af1b641b35155862a0dea3f0c17102c636723d4c7a90fc1454e7878f7905ce31727b6c2e91ed9454645588f71005220647b8880863f1c043ac431d863a0dd418f47d7834608a239fc8bf0fad1cee39f86a50e75453e38183b2a29b04442698502a2971b2c89251498da21cf435585d48bbb1b4c39e45d78516166c2f8445b8d4a1ab427b41458bae1a9c2ee413d828a0dcc09e445788b60dbc22b5147834613b429e5145834e450e021809e8ba71b5c2e95141882e1d6a169c39b05a544fe0a18141227b067c89d40ed81da44ee01f809ea2730e5c1088142a26f112c21e837aa26b0bf402080a0917722ec427c8d5109d44ce1ca82d322630dd4229512f807e06b404f46f587321bd2896c04308dd44ae02180a089f70e7437a44f589ea1aa427d51298d4a1ab4279512785de028240bc8c7102d0b5614385f4859f0b3c1b882d4a24b0e743795123873e1bd2890c39f0de5447e147911d8b2e17c288dc6cb0dd9446622e85a5005211923d2c0970f761e944278464a22f1ef488ac8bf1125444e22e85ad08c9444622e85ad006a1192887c027054201ba886c3950595442e01a845d08ca0944884c853100322644005107896212cc190510580a6440e18690f8812f023404b5101806a43fe14d90fd809e01ba87dc6c90de143e604780aaa1ef006c00b90f5858e0212879c4ff0d46220c47688cc90af239442b50f18036005c04250ef91ee209a876c413064143ae1838342a1d30ae404250e780a602aa872c2c10109438e3db90e191ca1f0a86fc13106f5437647287e2a1b71f9447387c48fff1eec46a87fe9143228c45040e9899613fa071c0e301d2007a86cc28706f5433e3618641219d435e1cb8217027d435614785f6a1a7197413f8310957f17ec3048abea1a30a1c2f850cf8bf616442d850cd8222140a865c2c505660dea217c37f077210ba864c5910bcd) (ReplayFast.packedGroup 6 0x13c01291ef24fa4c2a9acd11509554d5e949932326ab1f3444a5353804a013498587af21c24c9a8e5d1cb01054d460de88eca69f216c3f3534d8516166c11c42c9856a0b229a5d2ed01354d2602b91d0a68f00ec02b90e8a52715849495345832e4d0e05f815aa6831ec43dc9192a67f096400f533d84660dea99dc1bf267314540a852bf82ea4afc98541e583ca487a44bc0bf112e479299bc15b03ca47e298dc2f104d9225e0ad81e5263521ee265859109c616c444b887aa66b09f48a891c8a2f3132c27f84e322f2220a3f9c82f111613fc074850d0a5508163f982048fd314440de87e902a14cce09b922ca66304a4417888aa65f4c8c102932d8fee1f22995c12f06f54ca6031837aa64f06f405453258172036a991c1c501514c8620d83b0a63f014c0de8163263b02a48718094a63747e42a053198b9e4af298bc5cf21dd4c5615090fca6270e440a15311809a01b2987c02f0b4a4c369768094a617048c036530988f6463c054530785fa010404e530585ee028a981d19124694c0639f87bca5ff1f543f352fd85b6025a97dc72921f54b4e36792d2a5f3055c0ad853f03ae47e297bc5c123854bae97590e6a4ef00ec93b4243812e263c121894ea5eb073405652f381ea1b6c07b52f18b0614fa977c09725db464423252eb8f8a4ba63dc8096a5cf03d407b86db06c54b9636c8368a5c707640ab52e1817205a442452df84d609bc2e68364a5bb1ca432752db807a173c17882b908e609b413786db00360204099813906c94b662cf8464a5af0a54037406ba4b61f0c03545eb8bd61ac296ac2350bd717ac2ce52d387261bc2968c01d04dd4b3e2e788bea5730b6c14d9237a572488207fd23706c903e607f801501f14b368f08ca923b14b2e2c8827d0bce1b0c964c8ad10c616c2963c1d524a94b1617882bb25870114137801d01ed4b0620c91f8a57f32a404a52bd85e2193295dc2db22024ae665491e0a56f060c27088a6a56b21343d9928ba5164782959c1cd01514ac687190e6a4eb00f493a52af918e0202956c7290c954aae270846291d70bc447552a985ee44aa953c1bb084e089a952c7090c954a8e02485cf08e54a863cf879d253f1c043af529d883a1c143af51898b7e462294dd29908c9217e2d8889710bd4a662cf864ca52f0a94037924508c54a5628a88690fd60542475c03b05720d0c9188349062a437c47552938a1614aa86fc13921bd4a463e08094a51316a4944528f90ae212a946c5a908c94a2e0179221048a1192944c465250f1784425885708f54a162e1864ca5072164940c7b9012949fe3698738a4fb215c3d7527b8b82193293cc04105de027293bc2c1010149d6246805d010549ce05c816d02a149c687080a88fd31fa43e480a8a4df02e40a8526d83ae056c935c3b123f21ab435284f90a8108c62d08230a4d3212c28887cea4cf11b4932c6d70ba9498e018825301be167c26d8472a4c34914232525fa45a020292ec2bb0691496e02691028bd308d42f45259889e089a92bc60900dd49560c591e4a4a70b1c1a352518466007a927c4e90d6123fe41b88fea49b060c015809aa497011c2395239895214b246ac18b11a948d627084668c1f183c2cb85d4a40f04c44634135808a04d20a9c5110172054a8f7c5e108f5474601d82b90101467621d9238a327008c04a50ef808e13b423948f78916473a476c04d015123ae91c808091cf0b848f048e5825a47ba2f4c5b70bd2167246ec04d21f1235605f80f6846308c43d148d38e0a10741d848d1839a2124467c0070151233600e80f4918f0ac4161837a916f01343db90e121f122a601190ee914f02348c947a5805e1e92452c45d240d228e22e9234913300e48e84849812246723f0c1690fc1118e22e846288cf1174233446588ba11920a7c091029d054e048815288ef117c23b447b88be11ea0a8c09102a102b604780ac815f023c05740a9811e02a223cc45f08f110be200842e812b023404a4099811a026204dc08d013520de42488369037212440d480d90922032414c8dd105121e646e88a6907f237443c47a7907e1e9a3f5c83f0fd51f3641f87cc9057239c415401191ce00423fec8e70ff92226451888890fb228c43e4231918e08c244bc8c71151219e47688cc90cb23b4475486391da2292419c8ed1065203e476880e817723dc05d481391ee204a41ec8991079216e46a885a8f9f23943e747a191ca1e82430c8e5112d1b1e46986c68d472344351485f919e1a8a31ac8b70c6912ae43284aa905b218c255482b90c212aa3fdc86709551f3e42f84aa86db20b41b647a390560db2118c7fb046102ee3e780ba80231e8c00847a78f4e00423d0c7a1002149260c6809ea1cf023c87351c3807a11ba26bc40f2385045626b8114a29718748a5524789b614f209ac37b026a0d6c07a5245909a1ec2921c5eb0d61174602484eb0ba211ca920c1d502ae089400c80c30876112405a923f86260dea91ec5b50b8a1ac291dc4a508dd48ae099922aa47311249165237808a09ba055c053011e117c3d887c510b201b403780a9015611e4083840d04f643ba91ac02f05ce16b43d25233811e1ec43e2806d015204740dd8220a45b0164916523188760c641a3522f8bbe189a916c05b06f548ae91480f6a1df4764036838921dd48a600c8080a2a345441535227834e)) (q (ReplayFast.packedGroup 6 0x15842859222a96300a423154af805e118aa56c499238552ae027847aa9530b8404b524782be491aa53c8930a5152962e18652a947122423652918a5a4a4444a54a1823a08a2a4fc6d309ed52763958652a937110415b8348a74715e49d15499a85e0262a4bc10d01d14ca6011948480c301849945495833614f2a49c8d10f6d524602692bea91f12ec2fb548d809a1edc3dd90e10f6643e4054806f28b6522e082840d04f60e248ae548982de2342a43c04308e552160269483a78e01b2a40c1bd1d494876022921d04e551fe37282a6a8fb132c2714823854e208c1aa487190e213128d9d1b3012951ee1a689fca8f309147665477809a23b43e1945aa8eb058c9fc5473821a45e2a38c39708a951be0888504a8db0ddc1b78142a643056c9908156a8d7011407d9469803a09c2a33c565098951961dd898ca8c700f423949199206246406a89209a0f07344764b1b83020252575c2e301352b260d380a2956706bc07c4a2b8d721b8a513ca2719fe341c2d28d08944f289c2d485ad1ad9289e6a485a71a8d140e0d8809c87ab141425a850287a7012423943cf87a60f541e38aea87870f3c1de8a27077228aa1dec3cf077a0f0c5644ab196362acc3008ab095ab01349e0806e95a72b4c3038ad495973f44563c2e91f090f3e5148ac7079e2b2aa30c2df1eda3de2374c7270dd10fee0d483faa8bf00a4930945aa89703c4a25481b903622d2a2ec46523721312a2dc02900d951660178096a37b01348de90f8a8af18344a954558352514e396854291a3437487088d0a8a31694232544fa322026a986c02f261951364278464a8971b6c1b34c5798ae16b465a5449809a02ba1c2c6f927ca1c5c43288f88653100c194827b07094dae02980ae8e331aec9b543d98d820f641a98719288f1eac479544591b6230aa21c83111d12c6e306860316355106017919b08c550fe013943d809a01baa1dc16f013150e602280f4a52f00a494b5437a1c2439a97ad2f51093436c4245435914a41faa19d22d010d2abe55786090c1a2c62557cab30c0e2aba938c04d24e21eda1eec3df07ba0dfc1aa543183064ffca17d1170a5550b69d5886d2857213495554298a1620aaa13c7bb0f72213c4368463098a136c2ad8542a84b014c23d5423a8064782a10c02f2791507e88a8530a83b00dc9af47438e86154aa0dc1b128330bcc0515417802a027aa0ac4430689504e0c88156a823014c23c52afa1be4abaa07c15301be0f14297540d8e2214ba939c51124e5502e449852ea813224c2955407826600e421d844308924b9c91680bd255d501618990dea4db49b40ab54038046013446e80a923b201b42068105064a09ec4545401826e0d6407a53ff8056060c04a53fd809e11e29fdc17127f300bc04a515f8246058405c80db0fa31f448709350870b0e148af53f78c4244929fac6b70dbd4fce1bc85f2a7e3007c144837aa2bf0aa48af8430a7df103c3a253ed8026006c13953eb834e14f29f4c79d0f361b2489247a588ba1e929f3c6fd07494f9637c8744a7170fd48e053358e021d6a8fac50b23e9444e04781cd0a2a4e2c054480f8f761ee44279113266a1192402c2a705d6203c402539980924e629f1c02d05ce025a9bdc45f26f54e7e0be939f2755108e211875ea7c31c2432751278082449a9efc69311862216457888527bb179c35084fea66b013c3d8885900da01bc23d838926694de6027850b26f1208e4048822a6c34d848f24863854e218c2d853db809e4afc014845d0f622164436806d08f21314090856503fe025445387bb22f2213c3618464a7b3077c1135241832249029ebc1910a794f5618390e690c7218c40253d3807e06b404e524f804a4c2a278c4f1249d4f0e02182f70b824f0a9e8c19323c94f3e02185c9057611cc177826d01e602729e6d3cb23624eaa9e5c023279305f404a53c7a75213129e2c1a726094f0e04e84730a72194a9e0d2710f5d4efe0c581d923c94b162e192c4a77b170487753bb85760bc41a453b983be0892978c72925e14ede27286b0a76b113c1a453b38ad606f49d8d3ad09894ebe3e68872a75b21ac87088eca75715ac262537ba3de18b49bd53a98f6a21ca9d3c74f0ab14e4e9c9847aa74b013c95fc023257d4e8e394853aa637173c98d53998b9e48ea974c02325d24e629d0c85b10dd4e7e8d88094a733013c3d8885927314e769028530a737013c04a87b70f76215c3d9939988f6180c91053978a2220aa94ac0b925294e5601287b326154e4e2ff90fc903b438440e53918af214fa9c7c1c501594e361c8813ea7171f344345389805223b48ccd19908c9079e0f391e4a6ef1b649bb424d88ca214c42a88010f6a0934004806ea25b129489653878e121942884d10904994e1614a8342a51f4a3c2325383909a11923fdc8bd0ff54e0641788e2a6ff00d42d68466a6fb014c054537b90b620b29bcc50f0a1a00a423c806d020e118c232847908f6137c2c890f2a6ef09941b152f789324bda9bac4a5239d4dce18680aca6e3056c8fd8156a6df066c04f536d89c24aac44992928adb1c2c2b68530a6d70e0c370536990c222329b3c85110aa1cfc3da80db000e01b299dc0b926754d96382841d0eb11a8e45086a2a6c7491495553618836056a955c03325554d7e17b80a0a65f07142b0932ea6bb16e42e586b0a6b7) (q (ReplayFast.packedGroup 6 0x4aac3f19272ac27437c04456118886113c815560f85c63e22b06cdc303023e0ab05c449058a0d22b04c1331889581e17a96058e6a194aac5d58b2555580e5c8856917153c3678685631e1158066cd92ab1df5367e78281831b3d57fe02b80392bfb127404255fb9b36060477455f985ea53eaafbcbf10cf62fcaafac17d2525217e027885ea66f02fc99b91e4abe756fca33521d86ba4874136811d052a01caaf8c123249e001c06c55ef809e47ba1abc2b706ad3a6e288850b1d3543d602b803921e957b62b585651f85044e089810f287138ce76481711c6557ae022826d04e60a5400e943901fa047426d8073248a52c2af4c59f0c95579e15e8080abc702fc0ca95e2abcb02fcaf1c04506ba03f2af0c1d724a204d21abc35704d9577e36c8362abbb0fe40c783b4abb71a9435585d8abb3265c32d899cabaf21bcabc55d58f421eba995d32b24bd574e0978c44aba3558443555cf88ca46e68dc9578a2130d7413647e9806a44221e7c1670fd10ef61e783bca737008c9cd5289806a4a22ae6c49b21e907be1c181eeaa8f1ddcaa34b1b80662c6a8afc02522bd50ee174943aa8c30edca304f6d85c23db2a00c039280148961749224a51b00d494655cb804e4a3295bc45d256d48d60199234a1ef126c87b555f882a557aaa9c5fb2aa5531601d94c4aa4b102ca9243558d760d52a2ac58328a94f9e20593e682a705b40a951c98bfe4722aa1c3f12a8557263c791aaab8f010c236544b8722512a9c5c6d5271546560889194ab8b110c1a450e580764392ae1c7a10f5e01ba07fc0ff04d9570602e849121d156fe8dc8464ab7b170c95e55bb892617dc9698624ab73043c0f855b7832214faadad1ab0c55198e0e9821e8aa7198c2a955b38cb243e2ad8c55f0e8556be26d95acab2b00e404154d5807247c4099818b2b2a4674a6a55ad807204cc46a5535807654d2a98c49b01160b1ca9884c8a1a3075c21d82248c27165c30990d0ab5715ec29e54c9808a5322981c02f26064ffaad4c8e52871491ea57924727f1569e22e88a6ab4b010c04e55a382460362ad0c19723c9567e24691c2ab3b125c8e15301a6020362acdc04f28b556660ce8540a6db05e49b65597831e0eac0eb8154ab2b565404192070109565602d805921be231c044559383b2063c0ab559185fe0282ac7c50b286130c62bb8c30a3e300e48f8558d82664742a7bc05329ee4412874c03b21d1562e8c8924cab131bc435386cb0bee189aac3c39f0de1561601e849921e9560e180864cab0318e43e752f581720c3497a4303860644aaabfc30711b948ce0269232aafb103413d8105115155ee072801eaaf31574262557789b65102abac04d264555ce285852caae347e4327533b82c24cea500c0d714014e1e9c3852caadf0bf4328532582c24c92ab6c6cd0dd955ae24a88bea70b0c1c9c248bf8b9222faab0c45f2ac148ee023923aaad312542e0846e90e314ac88a8870aacf00f4246846ca75b4eb49d555659096215487087b521f20cac0375109a2121192ab1c03f0139558628587ceaabf0844a3852c187d64b02aaec4b5097617baaa2c40b0dfa0e8c47f874483df55140f78718aab702fc0aa555983a64952928c06324a1555e088813e8e2f1bec38b43538d8a0d4a61fcc21187d55562a69496a37f1b6c07891beaaa709fc32e90c8aaa31adc305954f87161b82aa6c38b0c1a1b9aa8dc40b2a354e060829380aa97468c3a446e391de236c37153f78d9a4fdaaa4c2e71f79551e35a860d0dc1551635d8350aa870e34aa0c6d506c554fe3c8839921f554f60878142aa7703ac09f553981d606caa9bc2e71e2d54d615c826eaa67197c3b986fd27dd54c610e8348aa5f10843ae552d8df21d1aa95d271232509463ff8250aa5305bc0c08d86aa4f1cb429f55258dfa1d1aa91c1c51d414d06011804d268201baa90c38f0db2097c1b3551f9ee20b7c7c0551d8b3e4c32a8dc6fd0a9e1d1aa8bc6cf2a2d54661c98364aa2f0e4c379551587261b3c1b15513905220541885511860e0d1aa86d50d2a1f38ec0b88efaaa1b058c0be8e9eaa1739f40b18ee8aa1305ec71d5507878e3e02a82c1691cb9540e395864e900f201c153550186ba3d4aa7fc831074553f6a7e8cef037e355aa7ec1cd037a3bf2a7dc7350c9d20b6427882ca35f0e643c591aea9f31b3489054f7a31e47baa7ad12309f6022244dc7cd113553ce01b94caa9e306c4a7354ef83360272a76c34d13254bf601692fc8e671ccc35854eb832644eaa73c04129cd53a602082f90141539e17c809c8bfb17f44ab54e587220d82a71c05d0109538602991eea40b481429654df8d5a1a9427c405180a2070405453c1a78201b2a6ec1bb023a088a904c01324114c560139314a9b7165c2f7407180e21f4c06c54d9823a156c113527d806e028287ec04f21fa49f48f754d780ae0b0c15881db0169476e22191daa9ab075c10f54d3834a0bcc04e54d1833647daa67c0c303a6055aa66c38f06c1532e0d2809ca9930d7413554c78342111c1fe54c5855a08cc13554c385720d22a60c5cd0b761ac2a5fc03d08e10d561c18354a97b129c25684a2a9770e440788140a973071456a5393838623b242fc02910da21ac437884d10ae1ecc9c984648c6718b4319885ea96f170c17e864ca96b0bfc05154b38a22059c0a8522382fe) (ReplayFast.packedGroup 6 0x1edc870868317660134abe56d187f61a0c68e56cfa0f613846ff56cd8e5a1e6a1fdc3fb2d8f228c78c56b58b0a13221fdc2bb089e0fec16b834887f75ad42c18d1707f65b1cb65c49b09915b1eb638fa92d9319c47df56c7889e494c18382bb0076538c7d4802f011a117404b91b70f4a1edc31c90e10f9e02b4873854909763e7a1fdc3fb17595b168fc88d30f355b0e24f8bdf0c4e177ca1256b587f6113cb5a82d729862eb2b5acd1707f65ad42c284c909362eb2b60c1bb04495ad615d844f2d6a00ec929830729c65b047d454e38926538ab60c02f011a117404b87a5288246dc3db863921c21f3c87385191f395ad65f1802f011a117404b91b70f4a51043db86390f9e14645f447d782661f5ab39c2ed06915606b5b86d10c550fee1fd9673089e5ad4b6196bf1146013422e91e10f4a51043db87b910da3d3c33884c52b025b0428c8f62ad875ad44518d00ad6b0fecb39844f2d6a345cb5f96c2ab030234ac056c3809a47843dc886d28821e943db845d1f525b06870808d098a02a431c87cf0a321524b5dc4bb211d5ad622796bb2d7e5aec026823b0bf20c8c01791e10f6e1eec87087b32afb01b4abe806e8b8f171c36a826c87f75ad422783fb2d7f013416b802f10ee0c1c1a0829500de5af6320926090ef00bc46e864123310feeb5a82e905ce0b5cb5d8cf90b06113c15d8d11068206a439683fb062a0c643cd8705076a533c43b56bbace63454b5cc6711a415ade31586290b2e176ab5acd17089e160cb59c02f012e1edc87087bb0f660134b58c06d023a01bc14a8227068e41a60dd83072891088e0dd8222915301343dd87b30f6e438483480a911ba0c3e082840d061e22a2abec0a92afa2372407c02f101d5abe2d68646ace7113c2c296731a2e5444923c7b9109a491aa88c04d0f621f148ec88dd052a5442b39c4b10b0a1324227967305ae0d141a486210f3a1e7c2108701095e1d7ab39c585089e00bc04b96730f6e1eec02690e10f6647640368295023a0d1c1138307015f06ec05756738b0a13242478d4f005e023422e8d5d1aaa562c66496730f6e212c04d84632222057c0b8818709b6340466e95e51a6d59ce31695612ce6355c28893bf19b95ab614693f0a32300bc29d853f09b6057c8c856ab833a14fab54cb7109c22feab12c35d2c49225e0cb8896ad4f065c2a056a583aa0892b51c8a317315a7625e853d2d3a1502ab9c5612ae55a8616d82e11eb15a7e85085a91eb15a76396858cad370a541a5826ca8a706bca295451805e5142b2fc19102b15036270850b281902f605e965ead3310441f291f8ad2f068c2a15659acb201b2b4ac5130f494b2e15290fc9ea308d400f45138b5a16947a8447791ea1d1202ac6830ce200bc046845d0f4a025ca2091b70b56168431c87b70f9e215c26685130a8e219c23c8477115a01542f352b590da21bc95a92caad2717ec3d78857295518ce71381691d7118c63188632ad230e341bd568f85ce3c3ab46c59f0f495a2e75f85e11d715a262b291b685f3010417c565dacba4922449d2ab1126584ab2ec01503aa06340ab56138a2213840b6852aa9971a24b3542f985f2532a164c2c92c25472602780292cba01ba43ed47d10fa4722b2ed3fd08f6566c083965cad0f1e2418f568583aa504ab41d1bf06ca1b542a156818d5a1d7aaf3c03b0272579a8ffc16502460d348ff567f88ca22ee45d8646acfb156ca4a567b87560deab3cc1231bfd59de22e885726f21f3ab3ac01d287159ce31687ceace32224a4b50f389be1374879566f911213fa9b3c02902464aac270817926cd59b620b875ca8d701b4037811d052a51aab35c671200159a6014886d109a119443787b310d6215c02794ab2b3601bc8a8d1c904fa04a48a85667860e19aab32c04f0246517ab31c56b1ff1507ea0f8850a597013c014886d10d621bc42f884d10ae1ecca58846529564b2c037566189c23beab2fc0bf03d9597607488b12391167611a859cac970104b25565b81fa00741395659819e1e82b2bc19326854b262c892c90bcd21f643e88b2acab58ec7d4435b826e0d6a94ac0912529594e2d685a51d9559463a785790f39593e8888f2aac9b06c479b564b85f2591ab24c67f214d591e0d5809cac8b00e409780bd01ed590e0ca815aac832224074563f821e0dea1adc35b287158f63448f70ac773dc4b1cc6891f7958de33f868f218158d634790a0ac5715948ea42bd80760af4b155633806657ca559c35d156549be0b0926eac5f1444b175631801a037ab17c1670a55030e08780c302ad0abe1a683e084eb0abc13a562d81860572b15c35b04d558a645e8646ac4f02fc0c980f6ac4b02fc0ca9438ac470d7409f5159882a1142103c42b040d36660bd81811b3138f63f0915902ea060c71e51598fc245646c4533f84d24cfab10c26d22ee0d22968c01525a1587e76a8fad1b7e4db47d5561d856e0d6c136561ba1aa123c2f84d7f82f605d46bf5215812630866109214ac3327a430089eaac2f0b8c78b5615805e05c4b0a9117a22e026ab0ac51102e214b2816c35d03423bae22183fc9bcb07540ac4d9d9b3a05bc0c38eae9b3b3a140b8903083cf057c0bd8175242a40b40f38de49b2b36740c381831b29367677581811b39502627094092555464604d919108c5583eb078f2283bb0c5c0ee80b48fc7)))) (q (q (ReplayFast.packedGroup 6 0x1464450854903fa15c28aac2d70eea4554b5fc2bb068545561748d1711464554b5f84451e215b86436886b10de1ee487087b3232623b40fb9310a41f17b4335878b0c4921de02a8ed48eeb2eb41838d170edf00bc43b88b7012d1d063a0920f0ede1dd44f156df889e494a7cecf9d24a502be0c7821e80ab02bc25f80af09665b9c05796df2dc212f4b718fcf00aa3e92b73c4b9015d3a660c3816f1d314fa695093e9224a1a943af56b38ce25acab70c0af09665b72b6fd6e705ae5b7c05796e11fb2113c92e96eb09663ecab75c6831fa55ba62278344adcf02bcb7384b30cda19c47d756e7815e12ccb6f82e92c220b5c92e82e70ce23c5a09ac18b02695b9614a833e86af0bb41ab547f871651fab71c4bf1f655b861738f22adbf02bc25f866f1f7d5b763388fa8acff16b4b3f56db80ae077486f83132db3494c10880b4adaf015c0ee9404a3af110c8eb56d38cda4292b68c50102355ace336866f211912ae25591150a5d4b9e02e8486884b075c2124f3b85ce3c62057c0af114a5b421efd58b1f8902be1ef80af05d25accb6892e7015e3cec68b96d1005e169423288550f6a212c870844305ae15cca61868117715b461ef8fbaa4d349a495556bd861e0252b59d02b0d022b1ab58d19d23a15a8e2c0853ea1cb43948155673830240ba8bed17d1c2d590680f81811c054f0681581811c554b9e0af930e8ae7013498891d9023a0a542b9821ea32f01349e04f3b815e0f7c79d87a50b5a4b9a79dc2e705d2465c79d86812055465eb20844305ce0b5c31b8461028a27244dc8349232e27ac3c08f24ac830b9c973c5a51e3d48a609980390452112419e922925cd33f617382e919f955de1ae9672aa230fa40ad5225803a005c07e51fd8f621f14a0147278ab61312386d64111650f7e0178d170e1a0b5c17383df2a621c9c912844306920a545c9804d2d7a4762393c2e905760fec7c0470d9a2e02bc393870d07bd43960c081871c391c368728323096247f4abb870d0886228c5cd91e10f725442386c6370e1955de19196a2a3fb12c4163849b099202242c081330cde372cac58fc8a2ff562c7a950e591463d72393c0af1f820aec1ef83fb015e0c8c31b84b121ca1c9c8bf870d8e7619bc81485f90e1a2fc48f089cf101e123c839517faaee56a2393c4b105760fec19186372d461cec3378726a1cb0aec24d90f70076570487291fd00b6486c969917f0de15a8e2fc8581099212b424d866f17e24784b4ac80f20e504d605f81348e4f17e4393969523c2203c3d2863f203a123c4e756959796562c5b247278bf21c34b4a91e1101e273c2478726ad2b2da4b3ad58b17d159ceb3a94c8ac2b068c915560d8266022aaf0ccc92b163552ad4c581034614f28edc11d23b54dae20c95a8a5df2354688525991463d3a8aac8a30d0e3d727cec34308860c121efc3df1f513d368f08ca92621144ea678512973f0c3c8f048d585da4422289c1a3008a495405f95e087f7110cb3943df815e1a1c7e043a18b3e4bba057c0af07f6113c01783a10b0a5ad42488d1707be0b5c17394c306920d1403f8307045249640af81bb0a261694232884b21c24dac78a4513805e2e7c04a43df889e1614b5a8491005e144c2d284651096215487087c10136057c8348229044a04cc09c807f03760d1c46a830707be4dac393cf9d2b1636f2289c5132d6a12442c2844f005e1c9c03f8347060e025c5cfc7b70f764384427911121ce3d3246ac44f22aa0d1a393c44f005e08a492c815f0376026c3db87bb21c2213c888937d1e99144eb5a84910b0a113c01782b929860d1c17683070a26562c7dd85a508ca212c42a90e10f82026c0af81870452089409981bb26d63782289c44f05720d1ca6182ed0b0a00bc2588fbb0b4a119442a87c10136057c11483df026658321efc5850452089420f83df095e1c9c38e875f22421e721d0c3fb0742144c1738f1705ce1a0c78f4513ad2a1a0c4518f56874302bc1fd844f005e0ae4a61834705ae0bb41d08513203e3ebc2d2846510aa1f0404d815f030e060446a8229026636fa289c307057200bc04b87b70d0619c48708fd321f248c418a804b21be47421d0d6d11a2902be1fd8b9f1a2e0e8422785130b0a2eb4b5982d706920d1414a8307015d144eb51802f0a26119442a87b50f82212c870844f009a478403782d729f30a54abf834091ab160c83d430f809a1edc3dd90e10f6602a487c830f00d90e861fd88d5074141a6b6b822891ab5ad423094bc87430fec5cf8d1707421694017846510aa1ed442590e1089e229416b8bab005e0134037829506821a8e18390f88ae741a41a043dfa9f2150a1d0c3a105ae113c7d7858506920d1414a8307176602be026934123b2057c3d7822521c202ba1d0d6b1089e1d841d085852d662fb21d0d58b03ea00bc5f28e0323c2013402287bf0f6e1eeca2087a5107a1ecc26d84df09ba167c2d0806d28d604741a5835d11aa407c74e81870e220f7cb0a88d107421a8c2b95155a4624552b58c4612da6113c0178be5210e478402685830f6e1eec87087b32d615b5e0878224ada752f4b5a54f9a9f21e7aabec2ed20592e7e1fd844f2da21a0cb69957d05ce5afc5cf557dada20fec19188a32af95b5687087b328055b4e1fd96d10d06113cb6996bf17655b4e11d83232afb00bc04b87bb0f66) (ReplayFast.packedGroup 6 0x1ee443687b710ae43843d285ab0ce2510422e808d25b2131431c87cf0a9234da96cd029096e407276dc4bd1db5152628c937d28221524a3950f7a2325b1c01d82c7025e0b5c17492d9203e43dcae6834306920af4209922ca5b30ba4097867125b212fc7c452d9a5b250d443687c505d204bc320930d280212dc6888f7f098a07e49be540185d204bca005435a5b24464b63803b058e0b5c174812f005e1ee4426809508ca118c0af81630b3e136cb0e826f25a259141198e5706f6056c20d8156a80319c481452c388ca118c2cf84db25854b66174812f00aa3b42182c305068536666cc901ea3f70c54a1c48a5835e5a72097c12f2232019c19196c700760ae417691fb114a1e942cf85ab04de09b4119823525b250d4ae089450be625b4a8b827d22e225ba96cd6c722320ae4176812f25b21e942cf826d005e025c3dc886d114a47eca338687275619c4a8b90912132429485184452ca14b668fd812f2d8547eeb6382ed22320ae401d812f241e1e942cf92092b9a3ea4097802f012e1ee443694670d0e4eac26286710ab63edc7dc8fbf1f821d3c22296cca1d706548f244ef89de1e922e9c445069104be2e984b3025d3c5625c95fe973f111492e45d385ae446402a8637005e11842e985f90b4a1194425885521c21f040978b9f0572570476b8d17261e47340af92d91b7a43ac8734b9f8ba617e417380551e2a2e7c7614f158ba617e431b8461028a4464097802f0b4a119442a87c11096438417391fb19f24c3ca1089c902c63c6c2488e431e2a3e86ad08f1f83764df22e9c2d72232015409785d31e3e3eec15c803b09365734a4d808900b204fa2e9c12f05ce0b5c88c80550c6e00bc23094011e3e0ae4ae094c911aa166487b85d31f423474af1931f1cc53c7e88c82e7025e118478f82d70c6e126c163834908821114a278643139d513e87d9580a8033b0c15c94c921ee3b72097c12f25df483ca9b81751b8104be79d92ef22320ae416b94c9005e23542cf846510aa1f0400e835d298a00ec986942102be058c07a9401025e513c7d58e5b06f60eac9a2544f85ae1a1c3388fc11f7e22a4a1cc31906f54bbe88c8f3b05720b5ca64801b003a0d7401d80551daa54dc343815f0ce23b8c07a94011dc222a4097831927e146c69d591b128412d960ba817b16c9487623284630b3e136c90e5259a1ce1974a12521d808a0bb41ae81af2cb544660f18bac8edf031435841e38ede078c2599118a3f701541738ec2a233446442a87b50f8217e431b8461261e22940af82d705d25b1c90791cd02c647ec02691d9052a4bbc6e051fb9a2232fc96c829500e60474b128cdca38b3654a2745edab424d148fd96a683c73eec3b784b303c513be31f89ce83c7483c0f18d17009a4afc6e041e3ad8e078c3b7802f012e228c19185ed09dd203e08391788bdb00bc04b87bb0f66510426d87a50b3e487415d880f0c4e483c45183230bda345c0178fbf1f0205ecb5e480f891e00bc04b88a3064613be68b802f1f360c3c40741e380aa18dc017846108ba0b5c90796c709de2b2ca1c81e3012a4c3445387bb0b3e136c3d987d5243a49646e341e382be058c0be81751cc63f146e396252b42078c8e292d8a87318dcb6384ef1596483c16b80551a3a013495f8dc72a7a50e414a9340aa7b013495f8dc702be058c0be88771cc63f1415b96252a7a5682277c76f2d8e12cc27755378c824c32277c2bb241e0ba416b802f09de025498687bb0b3e1ecc3ea92591b8250e6986859f05d223547c044ef85ae05d46e0817d02c6057c15d84ef25df3e0443bc02f11aa0d74a64859f003a1194a1c8855023a1ed498844ef8576344466b8d1925de4d1427795e48edf59a45d596e7223221543da87c12cd21dbc31b8461261e22940af82d705d2407c43b91cd02c654dc6df92d9052a01cc08e96251cb55b9eb34876f20fd4876176921ca4b3048c92c56e3914a3eeab61c8a500aa3b72b5fc0970f7221b43db90e11e9a5a6e476969583fa1312b34c76f22a94b66022835d11aa532400e82350ba603f292cc0732d3657c28aac6831f753e963388fd2973f228c78f8da502ea4c3a277c4e709de16dc1d686b08eeb213c96c476f9f522eb43b78775173e12fc0178097064617e433896948eeb1dbc2fc832305ae0ba43ba82bb173e49647d2867122aa3dfc1a084450d0e3e9a7d2c323063619c48aa8fa4a4b30aec17482d700aa49647688341088a1a1c771525980aa0c6c3388ee09f9f57cc7e7520f80aa3b5a841c6711e451dd62fc8323173e1dd4338908322ab228c0279669101e13148c9864103fe517a841c8a31e292e7e25c876e915311141a0477591460154761476f8ede2f8c3b787750bf20c8c0178d53114645548f08b9f1152203c83348a98f6e215c8708f4d0646195445494ab0cba23725cfc76f00aa1dd46a9915524b200bc02691e10f761ecc03782950f4a167c45185f90646483c5cf9082a41f17b41a183470cd61894176920f082e0e6422a515585ae5afca9b476f8eea00bc230876f11464554b7187a5012e167c3db885717360aec1a396c30f4a167c451867117360aec3438bf3241e2fc2b71c8a305ae5afc5c9515596961dbe2fc8323005e023422e88a31a2e01343b791550f4a3d348f094410d0e46dc8ba83890f6e1f0431c827b054e4384434880b0152)) (q (ReplayFast.packedGroup 6 0x194c436872b275613142b78bfc972305f4afc8bae8e870b5c01796e1279a15cc26284650fda167c04a93412c0a1ee41228742902b04bc5da84cf85ae04bc01796e1098a15cc23287ed012a4d043dc8245099d1fb60fc81ff232d042616b812f1a3e04249868da90b3e5812084c17d2bf2346205dc1091f0a042416b812f005e02ec11d82bb0fda33b47778b8723fa0d0c2b987b9060e118c04a91bd09b6057c08e92c48fdb34dc5e482bb008a0b5c3d685c304de08cc01788150fda057c04a8b898f6e1eec87087b3158d1fb616b823b005e1fb4961481591ca10ec1a447ed909a47f23d6c12f1f0d02ee08480bb1da115ce425885521c21ed456340bb8212407c68880bb174e0324017804d07f61194a2f884b10aa43843da88dd0152522ca1e4433812a4d043dc824523f90fee2cf814985ae193205dc2d7025e00bc1918f3d179e013405d846528be212c42a90e10f6a2374054943d060e09ec2068105052a0a7c4148341102a584433d831081770324017845d011a09041229341287a052405d87b31d0621bc9df95792065042616b802f021208ec1ae83fb086633cc5c691fd0f72213404a846502be167caf5443386ba0b5c097802f034240b422183f708661cac39a85730e062d5caf594c106920d1406082ab26d515ce2b98be5210e21dc3f682950f624d04426817108c63a7426d95e48ae706841ae802f0ae6167c2328855109e1ed443784c50f5a1fb60178877052a50f22b9d5eb17d910ce11d82d7005e30146b695eb0b3e4e0c8fe43fb86ba08ec16b812f005e0aec136859f0b861194425885521c21ed421983fb28062e3a1fdc2bb07f510ce15d812f07f633d2084c2d7005e04245c48d1d08661194986884b10aa43843da8573158e2e322b9c8550f6a212c870815f05ae00bc22187ed0ae62f92219c4331db92e2608481888fdb110cafc87ec84474c4426280a9023a156c11144339f5e06242cf844305ae00bcb038433012a1ee443684c50ca61cac5cc824526821eb65fb8569180d10ce0d0859f0312581c5d980c9005e3d5c12082450f5a2b540dd91e4831304bc7e84109821206242198b89005e1194427886f10aa1ed442590e105ae3b5401784c50ab657e45639603088a1cac3cf83490c3a194a5c5d38511b92e2616b8443068a0c1c01781a108ca21543da884b21c215cc427886f17561314056855b2d8110ce017846510aa1ed442590e105ae04bc2198b8f158f0134a1e938521f110ce017846510aa1ed442590e105ae04bc0d084430ae610cc5f34189805e1194427886f17464c3467595f9031234523f6c84f10de21543da884b05ae00bc22e808d098a1fb41838341052a50f45d795790a3a1f3c32c8845976212ec5db47ed9096438446e8bac8867110c0d0884f10de21543da884b21c204bc01784c50ab62ed498894dd0fd9062668c81712af2335c9df8d1a82130b5c2cf8e470212062432996050e562b1c12285af268200bc04a87b910da10cc5c88b8b19fa2e22219c3230342110c48f8913123a188449483870f021b844228432958f00bc04a87b910da2b1c7628ecf19fa3b22563c44317310626097802f012a1ee456384ce8213391c2cf82d70c9a04bc76f8109048a0904064812f005e02340c48bb50a2e02ea723c59f05ae04bc7238ba32c0a36a2723c59f174633ac16b960502be110c1a48d1902e2335c05f94cf2b2e432a267d1fd174102ee22e804d017601bc3d8884d0022133c2314ba3825e347a5ccc02f012a1ee44368e4717462e6467e8b9c9c8f00bc04a87b721c253e49a04da9805e02543dc886d0b3e0b5c68f86530e56346468a8d2319fb15a42624ac7848a21fe9a08bb48f5b1eb4017845d011a013403787b10f662134008886f08c6133c05d81710a46131472d47ed809a512403783072dc9062679082451f8e3ec45da8171009a399403793bf0f66575c7e64109825e3d6205dc04d00de1ec40088ad5029204240c480bb0fd921d63d792208f5b2ddc0b88bae8e8747f45ce44cd8a2a07343a14149809a2b5403781492ba904be09787ac87bb07149be412f87ba04bc31b82e9099a12fc565866d1f111336174812f00aa00bc76888750b4a119442a87c1099a47346dc44cda232133409783dd00aa0ba4768887510fe57046888f7f005e169423288550f82212c87082e9261e50840b18f831f42395a43fc02f0b4a119442a87c11096438417482e70c6e11840a28cfd261e50848e689c902c63ce46d484911c8e568478f8f3490eb04bc1ee8ac6899b13343d6c3dd2dc51eae01c808526660222266c12f05d2407c1ee812f0c6e1a0c56543dd825e446402a82c72d8e00ec1ee84cd09365734044805b00b216ac16b86ff2d1a18aa37fc39f027d16ae1a18349082644dca3844cd899a3ea42d0c4bf2d9113367d484cd2d92345c3d2802f012e1edc3dc886d0bf21954a2090e110ae131427784b71f3515262ef966689df5094a08937d21ce09fc86488b12aa9133697783dd899a12c41ee44cda1ee4464b63803b058e538c1ee849b09925734044805b2436572427743dd9f5243dcb63812f005e483c04b86710f7221b4a3383dd097e12f484e43dd81921524064823b005e1e9404b87b910da05ec9d587b70f7e20f42d085ab2882117404686390c7e1f3c26684e310ea21fc3d583dd0dfe1eb22a4c02f012e) (q (ReplayFast.packedGroup 6 0x56a6d4cbf30ad22fa2610c49b2b9a538c258960d0112132400c805b243612bc09b95c90b26192c327858b0b3e0bd43ca8465068e215488387c10832107c04d815d184135b601c86532a7e1894147932a9a7b0b1c279c2f52b89133e0d1803902660b1c27995bd2c0e133c91485330c95346ea5e84c89a2b0bd43264cfd834656aa67ac17d030e33b2679c02f030e445c605c70f23e93016a5591c90cae59da5c8d3452b42106c5c6d60723f2192a5c2c2f52939239609996b1280d21fe2cf922e8fbb00bc04b87bb109e11943dc886d0f6e215c870944117ca13123d6c411068d164e264857f0962562490d44f380725852219c2790b26218a1fdd1e1005e5afca4643e5820a10348ae4359825e2fba0c4c4e30fba04aa043cfbb179e021c0c495bd05c60b5c67c835905ae0b8c76182c7172106260c495bd179d0d660bd814c8313021c1718bcf1a2e00bc0c480950f7247f45c9418985c60edc16b816f030e390c78d93452b42106cab84087810e3e02061c15f2a39021e5e7808705ae030c0a6d2992619030eafc817d1f6d02b62bb853c810f021c16b80ad0186053477682c709360d0c1a484130f55053616b95311f09042605f818b01e9030e05681091da2021c812829505ae00bc15d84b1095a34dcb078ba7009a030c03787af203a438442b942521ce1984017845d011a01349a0806f15aa15cc0af87b10376118c41591e5029a147c73f4109815a03e616b8343060e00bc3d68d110c9a167c232884b21c223745e440c3805e56a426d857308c502b604380ad02120ac407c81a105ae04cc221821f01860d12084c2d72b8a03e676e803905ae0b1cae68349086a110491640ad810e02b407c815f03422e346799341261a0a542cf824511aa3b2a07cc087021202b416b81891dba11842218345050603e41ae902d056e0fdc390841906420ed4aac91fa81f3110c1a2828305a20e6c1ac822901f23bac2c086d309e61abc2ec864c83130b5cae28edc8213021c0c480ad821202b40af80ba815b042405680bb87f64c32056c1092bf202b416b802f08660aec1f282b3057602ea219c1092bf202b416b802f102a57141f2d50f1d862e1402691e503762b54054824523310426056812f0212057c0d08b8f26824c3414a859f048a23547664109815a04bc08483e5052a21fa084c109025e10cc60280bf1dbe110cacb82b3219623943314c05825e39940b88fc690ef3c1c0b88e4087cb0b5c09795c5171e21dc9a0947926190426097843305660b5c76f84430b020d1411280c3883e441a056c0ad034233aa056c0ad025e347c16b82bb056633ac05dc443095a12c41a2832106ee107c20c8065043e0fdc07780e50c9a16cc11c801e815b0b5c0614087817604241f28087015a40925cfc67b205502b60c480ad20fd0fd60de94b2815b57e48d89090810f0b5c097802f010e407c8d89027015a057c98680950b3e1ee4329886d098a15bc8158729204102b68d89021005e11740568e5702c6229c04a84db0f7221b407dc7270a7902b616b95a1268a106c056859f08ca213c43784c50ab615bc5cf853e815b47e43294087858e00e416b802f08ba2f3c602815f032a06bc453930d012a136c2cf87b70f72194c870885710da1cac1f983f506820c1c87380ad181603ec00c80870926419a056d3ab098a02b42b781bd1d6130166028fa8981746ac31586250926177ca129066980b0b5c01795f9180a4c3404a859f0f72194c436872b275647742624c05805e0b5cafc82c70072058c0be8e5f180a212c42790e110de13142b781f9015a0c1c4549096980b02fc23284630b3e136c329815b17cf0fa407e4bcf825e3ef21f2c10901760f945e78f8497cb49642774bcf9f5e3bfc16b81a10266110c10f82290376156c262886b21c202b4183834487cb0b5c16383e51dd22e4601c802f02660d0c0408307009643e43e287b9109a0254231815f09b648aa1f2c2c705ae0f94ae28ed487cb0b1c16b802f172257141f2930d012a167c3dc96050ca621b439584c517473b642b48ee287cb0b1c16b8b912b8a00bc0af95f91db205c45d183e510da13142b48bcf060e22a477143e582be0b1c16b95c5109a11942cf8653179e0c1c1a08e3507ca4d0a5e7c0ad0376479471d4ba38f8a4384426886b08c62e6629184c497230b1c219c2d7025e571478041098866042469b48158b862352219c0bb1a3a00e416b82c7086633b409984cf810246741a4443385ae0b1c061d5c519d502ee01780bb0186133c80f8bcd1a762e44219930c899f030c05d84cf1f5e0b5c40a8b99005e4c3404a859f0f6e1eec3dc90e10f6621b49d59607158e2fda5cccb9117652056097802f180a20545c8823b1745133e68e80c3817604bc061901f099e08ec5cc95bd005e2f3c5c88ba3a50247f25ccd5bd1a79133e05d80c3203e0b5c0178d11099e2e6498680950b3e1edc3dd87b90ca643843d9886d158e4eac2628bcb0ade2e7e394902a97332e9c5c8c02f2dc21fb426244cfa03e04bc2678bce81870b5c097802f17220aec5cf88d50b3e170c232884f10de030c986815f10ee2f9c605856f0989030e01782bb11aa167c23288550f82170c022835d04d6006c00e812f16b2464c0af816329360d241a180f519ca10d406193f0972304247d482d7005e20543a18b91261a02542cf87b92c0a) (ReplayFast.packedGroup 6 0x3882678c72d2d551cce2b28ec48e471c8c3994c21873e16346104ced8a7a47a429f4c21a3561bc4366853a97e7015c05a8347021e0e5c09f43f783420d741fb4a6794ce18045344b9199ea33c40bd8d3881ef139c06080f687fb0d741fe491d923a1dcc4964b878f8a1f1c42687b324ae11921fec04507f92d96026924e8a27068c28948cf89c2424a402c053251120060978f008fc709b496895108f4f0dc40a042b7856e0aac1bd474383ae0eacb2f45b3837a233ca5943fd88ca118c2cf84db2cb5036e9558851222a1cfc27087e30172584c0dd94d901b500260048fba87432e7c81b40cb88ca167c32940878352110c17a873507fa581ca9095c4801300bc5e78009058e021c24d84ad0962132404480cb05ae0e840a6424386f20dc409f414d8c96572431540cb8686193432785b32b9243543144087810e032c0a682430d474adc7db42439bfe366c8d88dc2829b032c5e78087029a090c7d4802f012e1eec42784650b3e192c394802f012e1ee443684c51dae15bc7e04433ac2e407a13cc2e31e49092676882e31d85090eafc81490b3e4c340ba95fa844719ec7e0414d979e56f40658087029a36fc01780970f76213c232859f0f7221b4262864b0e52366c2b78e12829b57e406840cb80122f3c04380cb1b8234f407c814d2b163eda0a6d2b720420b8c7a940f985e23b3a065cbcf0012345c04380f9029a3ea401780970f76213c232859f0f7221b43df883d2b7a34f43ee84c50c961c2439480cb092640747a59075030209220a6d5bd1a7a0b1c01782d72c160d0c3268361060e167c232884b10aa43843e0802f1636439c79b82430926407207ccbcf0012345c04380f91b7e00bc04b87bb109e11942cf87dd0c961ca406584931bf503e6ade8d3d058e00bc16b81492c160d0c2cf8361060e1194425885521c21f048738dad005e0b8c12184931bc1032e16395b5011501a606284f88013345c0048eb100d24adc5f44069a56e2f3c097802f08ba0234191804d257e01a416b86a3044606042cf85c308ca21543da943d26220a5406587a7047a3ce4ae28ec880d300bc22e809728821eec219944c8013345c097802f08ba0c8c7588009012e51043dd884f08ca10cc5d640099d62345c5e78009010e0b5c07c81490b3e4c34a7d818100d21d0a07cc2d7025e00bc22e808d0646013435181810c9a167c23288550f6a50f4988812701961e9c11e8279100903466dc82e31b4901a607c85810c3e1322004c00917c601a4004802f01a2025c3dd884f08ca5104043812f08ba0c8c2198dfe80d3354c004c0d1179e021c0978323029a002403488012cea01a45b44801805e025c3dc886d098a1eec42784650b3e1efc41e864b0e121ca45b4864d05e22f240c08b9b069a0f843c18bf284931e0c1574069805e025c3dd884f08ca510422e843307f5002606880872bc22d440688bcf16ca2e440a6800919da00bc04b87bb0faa1ecc69b8249069a57c46754009979e510401780970f761ecc4278465029a2e445c387d50f7e20043db845d011a34dc124834d00d2002411f917484932f3c1788d0080d35964124800700d203625c3c15f0302034c9788ed32b3612dc69a4b65805e025c3dd884f2535053601780970f76213c232859f0f7221b4a208bcf010e04bc22e832305ea58145c295e1098a05346d484338d86025c3dd87b30f6e0234219414d87f62dac2b48b7281a32f3c7588ecd025e0c8c068814d203e06043518baa829b03445e78eb105ae53ec95b8faa81a33ac45e78ecd01a2053244ccba705c62e4a3a1cb6503022e1a351c02f08ba1a8a0a6c2d7179e1d0c0a68181174d1d0e097802f08ba0c8c351802f0446167c44c8464844705245e740d19d624adc0438bcf1d9a57e45d782d71d9e0344afc92b70e863b62068d5f9256e110c5f492b705ae00bc22e808d009a30840af822308ca118c06980d1262246f43d8830700220d0412082bb1e353b3e15d85c32c425292676c175030233b2766cecd05ae3b3c0a64ed3973e34fa767c1811a213b3695b82d729f63552765c3411c8f0dc47234eb1810e3702610d34123260a543db834121c255fa061c653018614fa5c8c0871991229e262802f011a21b4435886f0f7221343d9928b256a119423196770d86137431844339e9a0134a1e83892cb208fc21946a3a61a229c04a87bb0f661edc361808d009a4d049889659048a1a8a44cc04d005e11740468855109a1ed48fe9311287a08f406587a68d47049c2194223809a212c42a884f21c21ed44378222899f034c231436d80ba12448f840879f762f3c043802f01260db401c82c718420db468b8087099e1a8c44c8fa9005e025c3dc886d0fba41ac9d58ef691330b1c01c94e28d470b1c01c81330102012c01780970f6e43848ce86a324a5133e043802f07422f3c1b680871132133c5c88d170c961ca47588ed31f3200bc04b87b910da47ac2624eb18fba3ac2762c56f213d3ac60178ed5263e396a44cc2c709260174315889925f6192a1b6c36d17593a0e0c38bc89c8346aca9f822886db390468b8087019212b40178f4d288247843db90e110ae1eec3d98f9b005e50f41c4804d282252ac9be90e7020e09f420683e506da4c8cb384e4786de0c82720ce411f510f961c4804d11ba02a413d83e49c83345c04380c907f62eb271ac0bf0316))))) (q (q (q (ReplayFast.packedGroup 6 0xd2433d844f04f2584209bc0bb2db604dc6e041e5889e160c11441dda2d205bc0c38d88826f079416380570102005425f80bb097a035c2498d3d03ba082c22480b3043e089c09b819102720abc2c3871b253a1baa105c313058e015c04080151a7a077425e80b3026e04e435696d106f504de0178093026e026c3dd884f08ca167c326864b0672087c1138537036d07961638057017634f407c80b5068e0754224820d06c2370409b944109b6246209bd52902d239f205dcbcf07be02ea08dc02f109a032a05dc4bd04920b5c0f2811b062e035c01784610176082c25c849d058e31141a481372bf235b42cf8465109e21bc7d4962b0989082e105961f0416162412481e501ae1184b158305005e0b1c4a884c510da1ee44269421239a11941228dae841702ec12482d701ae11841828735058e14042c680c2817709240f2811b062e0c4c06b846100ae02ec06884b900721274163820b010102ee0ba80ba87bf0ae408d85bf01ae0bc476783de849312f40f286111f521ccc8db87290ab646420f2c24903ca118408d80d705ae0ae42e9424981ae118431982490a8a3b6a124c1e504920b5c1a484411daa140408d8317062616343928ba30eea574c1bd477588c213d41ec89d28e4b57e412441e581ae11840f286338972076a2f7d5df2a82194a2e9c5bf1d9e0c122dfd349062e0c4c105d5d323e507960f284bd0415140617a85d28417035c10583df88c20c1625c849c8417046c10595d3188a04dc18b923e855f02cc0ae420b84160bd41a484450b1a0abc18243d9acc2366a182ced92b163642157c7352321082e25f811b07b20c5c18980d700ae02cc10583490c9e0c14394801528e20202105c3d9092600bc2308339055e082c00a80b70b1a02048c88501023a308439786250bee1abc27c853d02be026c3dd87d51b220364763834d1dd10f660178d9501361eec4279600860b00bc326864f0b3e47e4232815d07bd0abe01780930672082c2c69191258205740d9853d09b60f7c231420b88c2082c394864b0a8216fc30d84f92d021e6208dc4b901ae11840ed811a83cf05f40f3411b82360b5c1a1411b823612f40978f01210246dc2b2909a8237046c0f2c4b901ae1184ade849c823712e423080d703b6046c25e812f01260abc0f28305210200bc2f78733035e1cb4a13809683cb311409b8057097a12e4ae98507007202d40178343068e0bd420a845503da02fc00f919b03c90abe0978f010236311409b8057097a12e42308f152ba6141c01c80b501ae04bc01784bf00ce0c8c1a1834705ea105422a81ed017e007c0f288550f820abc04d41e588ca118c2cf84db0c961364392871b03ca08dc35842af845602fc3b085f90192057c99b815b243e192c94e82770516167c30d87970b12145c76187e922160e0415483d9101a238c46487190d262cd432d8b38823712e406b84610236076e163849c823712e406b8461093a035c02b84bd023602d4017809317e60d0c1a3808105ea109c00a801703b63b5c319844b0e66366480f809b0f7e1eec41e884f08ca167c7a7864b0e120abc6ff47338e6646da319c415097a00bc22a921f1afe026c3dd884f08ca167c32587290c233ea42f7d62b236d1406017859f0c9211948c891c487bf21543e0809b1aee05a40c08e36841700bc049815f0372026c39487bb0eea192a0edc41506f20dc414981ed08aa184432591f90e5206e40ad411b825e33d4097802f100205d404d87b910da4204a33909a81af04bc0498057097e4d1c4e28dbf097a07748f880d705ae0f7c16182b10bde0cec86f8083002a082c08d81db043e089c7ac864f0a6e161c39581b6823712fc02b89c51b7e12f40ee934701ae11841ef82c3056218cc86f8083002a12e42d481db0a02046c463450185aa140435486af224a1764586cb170c022c62577c6770d163daa319c461138a36fc06b83df05620b0c16b84b900ae077425e9347025e437c0418015118e076c08d85010d521abc2ec864d1fa117be6df80d729ae0f7e16b805703ba0224a028057016a084419f40d7938a36fc06b94d706760cdc02b81dd268e04bc01792070166087c0af809b0f76213c232859f0c9a5a7a105d68503aa089c2c3813902ba1a94381929d224a1e6206bcdbf01125b5c06b413982ba055c0c783b081af36fc4e284b90112015c0428017027247c40ee9347097e02d40ea82110426082c19f83df01ae0a4c86f40d788c2536c2f786af0d4e0d9c27c853d01ae18cc2d48dac8c672c545328b0d0a46382206bd58b01ae16a478d40d795de299406b8b0c87bf437c097846100ce0c8c13b829329b617bc35786a7224213e469a853d0c660bd41ef917c9b7f27149a384bf097a3ea46df8fbb1c0a19dc7ad4e05805e19dc2d48fce9b7f3b846d4c6771dfd34de39a96aa938b015c1638089138a0774a0289c5058e022402b96d89a6b285c5348a650d6e45c24e2c057058e021400a808921ea04bc25f8d3506263ef425c84bd0166486c1cf813f022236a416b8d371c0a36fc8db8937138a15347054e05805e562c0ba809b0f761ee4427886d08ca167c7d4864b25f6519c8474da9869254fc3274d379b36562c189802f097202cc90d839f1a6e026c0af81690302055c71b95f91c7934de3dd884f1db2119497d95e89a6b0b1c04490f517e533d67028da12d12) (ReplayFast.packedGroup 6 0x40ac34583a09b3f40746cf8c46a03b407465581751c2d40760bc817d183d3f3e37e83a29f6305c404a4b8980462e2416b96be865b2534196894682a31f940a84fa18f0207ba4c8c4e1069a26427ccc2f10576170c1364f7f834a52d24c9c0bb2ca90f164d28993078a27927a7c18d23ed3cf64d0898f077226c24aac6010c1a255278fcf1f1dfd3cd62e0848b08dd3c9617a94149e3f1cac1804f158aba563a783c02f261a025c0af94269dff1704325481d903a0cd2777c2fb0b86485a771c0372b213b7e4c6899f078a26fa297c4a90a5d3b6e87193f89dab008cb5f4b8980465b845c484c50fda464a769c2f303693b46447808f0ad6059c288882b0c7614b25c4c02317113b3e3dc884d0f6a4a2a766c48b17e53b263dc886d28cd3b1e01f935e9d8b00ac8d94ec38b12271a744c3b9235a10ba719c9a513260ee44db4d6d85fe0272039c2a100e50eb605f83ad2c8522960bf88a4917f122c45f4b1983c63b5a268c023011a013c22f9175012e1edc3dd87b910ae1ecc43694ab27fa01b42628657020e0e243e7812b09a2151c3ed888109fd225e94793fc83c702ec0f18bac8dd702ec5da449385aa536c2eb826e83c7078c58c803f26be1ccc7d441e396323ea40f18c65279a19dc24988972121124e7d48c65279a2c640f184930b8243bc7db44939f5231949e684931f52319458c81e321de172437580231ada38cc43687b92326025c0bd82e7204d38ce33894671c4b12f484d4d6d8ce23d62610cd151f01078e0f18f8a919b058c744489788ea02ec9ba48118b9e48ea406c02306ba0114027922100da0a5408e88cd299116c615d85c911a9138e8e790ef0b9212920f1c04f163211d405d84610052078c897803f26be203433b8493275621b4435886f109a215c3d98465295601bc2cf85df052a19c490c8fd0892719c47e342eb88ca52ac2cf8c2083c700a458c80c90646225c1db880d0cee078c31b8c65236235b467a93db05d6213440894b108ca21e441f86c30b621a8427141e39c4a02ec2498d6d03c63c82712c67705da38cc40a8c6923623892719ce33279a124a44bc0291632203444b8c65236235b49ed87b9012a05ec78848978cee00a42308475017601147618ec523624f6c3dc884d012a52c40bd816309b63e0c44b8e569d8b0bc432a8c690576170c1378235046617dc90c4ec3805202ec24991b103c64f6c3dc809502f63e1a220c03f088138ce1768e251c663b0a712c04f27b621347124ec38ce232b2719c0290a2e487442693db0925205615d88149c4b0d74014846508c60ff42cf84db02be51ac65493f899eb00a404b87b927b530862ef92188837066c9b7801502ae056c20d926a96333b5c7198fa919ea02ec61096dd1632389271bce372255389633b80bb17652c667128b3916323b0c71392a91be53b0e59c8027009e19549278ec50f621ebca0d807510ae52ac7c891432256066c17b968b23fe40d258ccb391b8e11840918b189c4b19dc7ab4c219f5233d461096dd1d863b1c05d8e25017638da763cdc11d8b013c92787b310de4eac7e392a91f193b0e05d8ec316c23b0c05d8ec526da12f45d84ec598423b0c05d8bae9d873ea46108ec50052013c2308475017638249d5886d10d621bc42688570f661194a55806f0b3e177c7614ec5809e4d9c92787b310de519c25e8fc29c4b44ac5ea4c21817638945b48e2519ea5b7461080bb17de4f0c5d44e3785ee2fba610ccf51c4a38cca0d84750caa02ec6108b9b1792118423a834d0176127c4c74e2599ea3ea471b86711c4a36ec9e18e0e9c4b33d47d48e370ce200a4712886d109a372423282f7253138967d48cf51c6e19c433d94671b920bdc25e92dd1c493b0e14a92189d6321348888da49c6f3ea40278cf5283638cc92787b10f6601d4437867128ce3ac48a193c3033612f471b4eb1824602ec58c4e3d85ee4b7271bc0251ece3acc8ff90329c67449c67a4e0587225a0a6dfc5c32431365639a811a9b1321b443787b9109a1ecc8c994b101a6566a6bfc475273135de3388bee9adb46c4046803508be013c9d293db0f72213404b928b296211943d787b30b5e090442b886f0f424ff4a33810b821645e267acc4519ea3b5a69ac7290ca533d663293a51b8133b62bc853b0f3613943a686b098430da436c8c20988b02ec5d64c21aa2a0da41b0838f0c4a1a9c1b885f697e717042354ba385ea1704b024b39804e2baa58cc475027a127c4844b17817e590a58ac12f18c92bae15090fc938b02ec5ea491985e6066405148c987160a9a452c7110a6120362598fa8900319dc83747e98cee3f423ccc193228502ee05d83de8eeb19c47d147338ce23ef2392c02d15d51bae27688a48c6714dc32746118cda411a05dc4b3017619dc7d440bb81763eea2e9c03102ee0d3406c41118222141a2dfc2e71e2514067be82e31e2502ee02b958501763e2a128c181069a094404d44938ce2328a220c2f32c8d10ce0cf91f6817702ec1efc4bf1f7d02ee25980ba860b19b47dd40bbadba02ec7de42af9902059462340bb817609e6a0e8c64849305a473f41db82fa38ca05dc4b3017504de33d90a881af33b4a6f853c81772f3c05d80d708c204dc25c81db2c1102be0ea80ae841b1aa48c0413788c2035c09b830484170b8c78c4137817612fc16380f91a7a04dc16b960f0866)) (q (ReplayFast.packedGroup 6 0x24d44dd951b0c06196c1594101a25e110401f935f0e761d84a75914f0142449c89e878906721e4caa18791089612bc25884b303d6040449f89f9130a278c32f854f1ad23ad40de8f08820312bca75913d096607ac0808977126625fc4ba89892a3623d41e141018646130c08089af1316197c306929f0785040625794eb227a12cc0f583230986101c13d860d02021bf41bcc65f058b1d14159c69703f7231447e41018c1a250c4ce83c311ae237c413880902020414154890f00ce050a071c03f014244bc89e839d13ee07ec22a80e283f70e1c1c589bf067a2562071c0e3095a17e41ce89f7007e027ca7580a108820c8c89e84c30766235c46f88c50d2e19540fd89bf06720cf44c3895901ce06fc32f827b135a27cc4fd8407082e209c0809343128212bc086875f0a1227720fdc3230986038c2fc803f013e0e744fb83b311be231434b88e3108e202446b80a1088207ec4f9865d0cb6261c4fd833711a625644d6827d085e100441382a9133610c4090934883f70c8c26180e30bf200fc04f839d13ee0ecc46f88c50d2e238c42384ad29d6028422091270566261c19b80e7135a10bc200899b086203ac48681fb06f10ace213865506460c1c32f834713f60acc16288d30bee26b4353842f2581038e1ce89f7007e027c050935f224e0c8c4e780e312b20cdc19e8987137e0e1c3c0860f0c0e18044f689f3028a165c14384890be5183e26181bf13e60a1c1d988df118a1a5c32a84ad0be90ece37087190d72266c07989d6837f09fc32e83b281c7273c1ce89f7007e027ca7580a1225e11048938323227a130c1c5860d01c627cc13e81bf0672261c32e83b308ab1d843bf89e5083312bc2c543b38d2e230c45788db0bce1a6c37041bfa9d644f41ce89f70c1a26fc3c08fd50f3e15f476e8fcb1cc606fc1bcd3471281039e1d784190f59038e307934d07160a5419184c3095a0ecc1bc837106ea0a4414783af01c6007c4c38347096626b448680e7080e11540f4899b0ec225049c083c2876717cc3068f570d4e165c4f682471336039c1b1801f071a12044df87810765183e19184c304ee09ec4c38339137e18343c08f57052e0ecc2488bb2876718348b185f513da195494f9550873b273c89384412a2a266c19180c9073a186c41186c513d90e7689384412a2a266c01f94eb01424d7c191913d098603241d98959066e0cf49fb8987137e0dfc1ce89f30cba452c4f694870bf6554c45688ab104223041a986970d2a10acb298ef4873b0e7414382d10922462c353912487670ecc307860913d9183e365860f0c0627ca1d9d51513363d5c12389ed028a1b2c8cd85d50de61aac22583b3137e26b41dc9024904717e4310861b0c2a25644f689f30702091c13e8822a69303ac4865347a9d644f425984af03d54d0e25781eca5830d8c4cd41ab83564b02165c37506de0b2a99dc1cd15a916ce2d993aaa66700bc7d891f1ab4e4c343dc91f126654cde9be93af09894cce43684c4a6570f94036528380464a0ca12530f808e3cd297dc16311a21edca3a52ef80a648fa86dd2e121b6341a973c1831d894b660279482a58b01b492387b0940353344c740d581aa034c50040d593fe035452751f18f6e215c87091f117c94b0e26a815aa5830bfcab152bf9f6205c4a4952b5a87a1ec442695caa53f511434b529b8df61c54947d4430749142635586ad0a120de42fb5281871e550293ac60727e949ae1c7837aa4af108494f51878f0a45ea8a6c6bb230e1c62246c05d091a00f493a8085229a184c973523fa8ce4ebc991523b88be013cae150ff804e43fa91cc2a51ead08160df82049f0f51847c341e383ea078a917c2e12d1d48ae3449636a4530a3cb0d521f8af64faa90ec0bf26c13f3e2058fcea4330bc4a5252178716551a038c02500e1483e8d893daa40f438452844efa1c2215c27751fd817e064c0dd8156a3f706eca0951f3811e43843e7800b2645081699d856502c2048c1024f879eda3e1a73cd3bf1cf147c63db87bb10ae213c8f5d4250bf611928f4c49923cd477689a89928b6721b42d9886aa393010c79a4cf5a79a33d28e2c29b287d067e0cf9278a36704bcb2a51ada3ee125c01e808304321322323c0432ad114be8e1803d0b3e11b432384db0a5d1bfe02d805901121bfc90d51ab8d5e1a9c27b519ba23655b4925519989da011ca515181892a473a8bcc49b2d69036e01980daa2eb13840c1942f249945c64b8863f12d545a600a80190109457616d82e11ec14466209841f044d16fe64185bf208d315e7ef8ff909c2374a2d2cc570b4a16a462c489587ca4c42000d5f502fa4d5c44a80010f824f223fac1750fea47320d7c1af2b31445e0cd9142a217066c17b95a4a1ef167ca4350f5830a5032877d4872b4a19242a0509f804a5962842c2ff0a0516ce3f290e10b6541f68709102a06b1f1442c9258861f1edc870925b061d40ce0ec9412a05b0694a0c4c7f85fe540a614c17123252f9e0cc94e68b370a2c2cd85f294a306f49be4a4da472191a0d7c1af017e2f9c9a24a4b817600221e1c60d0e310e5e10e83972aad0ef62e7959c87770f0c1de8a5114960eec5264a51879a0f045284273808a0d741394c1998fe30640b68c28a043408484b855d21091d063a089e6a043157c2b1907aa03b427c83e8569211d1e9e1bc87a68743) (q (ReplayFast.packedGroup 6 0x238cb489137082e243c47e890d07b617f457d8a85165a2cbc59883c70ec640aa2fec8b913d50f6e1ed902b129217fc2fe494993e2182c5608763158523f61c894e52a2a577c2fc82d111fa01fc4a3cb0d126b17ec4e5490f87225454aef85f9121e0cf4168807f15a523f61c882d100ee23f2487d4e507220d8c35395152bbe17e4071890d8be62abc24088fda69a1aea471c39129ca039407795152bbe0e0c1d780e29183295c52d876d14bd0f6e46083c907b628543058a5a918323041e38a210c162a42460caff0bfe2aaa45cc60512a51eb65448a59079228ca1d7c28b108504061c88411075e1eb41b140e381c62afc0808b2c915b20845e78d4690870a4435d482180463d321d7c411072220841d78843245a44e244ac5270a4a274a420c8c90d6a2102423ccab179e413a332c6bd0c7e19949644843872210441d886a506ca4cf435d4841a2de1b7a1c0c38b0701208e14686ba90431eb48e043af904210448f283ae86270c4c4118a790aa22a0a411c54f0a9a29ea189ca0b1412152c508405f80be0c4c05a4821872210441b287ad8d4a0ec23cec7871246148449047879256275c29189e488ff11fc28247498cba4b2238cc711030a138453a46e1946228e42908a2e8d970e441b2813b0db254d2362d33f2bbd0a161c8837b118e1e9c140c28505021aee077957a87070a141c146ab90623f3a34dc041013d1a663dd87b30f6e438401188948d2f060c9cd469582e24cca30cc50b0aba1384955884b10a2558488a863b0a51123625a848c8c2f1c2c8fa460f838a465a2d3d0e3264515f632b94aa8a1300a497691e0890b1bb488d86c90c9511569e5817d240511060cd82f7014a4dc43274431837a0f3c054800f1da21f12217c1c526e51086425884f21c2215c4378403a6fa1006a08854d09890f0e87087b307ca47621d9c49d01110e7612d9280870f552c21843838502007a1c0c65f0ed6103c37088f50e910de639493a30a7e136c0af95a686ab1384a18435389122f7a06dc16d01b50cde3948efe84a715ac9ce93aa849753f471d952319b90016129800504950a7614e8f2d24722e7214ec29d200e0a6c5fb429d853a0a845df42c58b5a169c82740b1858a02c419b8711225e3eda19bc03f26be3ef2076c0ed2b8d0b162208f808567166411c41bf911e22e45264119806a59fa08aca990cbe2a82080c6031579038e30680bd8c02181c55d40b1a9d600fc050912f08824d7c89380c901c6453c05880bd06461cec3b081150e7a046419b8100822b1b443648381135627ac1bf835282031cec35587010202045425681be822b1c0437b86ab056612c42568114856710042018976822b1d8426182b3022a27e44c489af0f1e19741dc84c90c4240da159c2c506f226141598982858b27e44fa82b38c2e462a0dfc73b0ec217e48a4918b056617ec4d48983037e27d2159c9a7130227bc0dfc42f234654ca080c7010dee4a0439d8761098625d4080899d08064fbc16288fb096212b42fc88af05aa45244cb955313290466213873b0ec20c8c1a3835507021cf435582b3080204643c79515099225240df84b12452180c4cb4119823226621c0c6c90daa26621aac73b0ec20dfc1aa873d0da21b244d589eb06a710bc1dc884306a50d5639d87610dee0acc200842f077253fc42042b38e021bdc35587610986252c4d589af0f1e101426484b1245226a430181158cb60b1205ec0b1084e44bc220803f26be1cec3b094eb229e449c19184c301921b7405e8347056604544a5860d0786237c46c88c510421a5c1aa8655048e269c8a486d1095a1cf435585db21aa125431442b3a29e0e1c1598401080a262c4d786d50e021cf2159c73b0ec2130c08c89490c1a06fc39e86b30d4e1b8446f88c50d2e195425784ad24ae4354aec41bf89861aac37b8701133a12c425682c521aa196c4cb4119aa820dc41b79106822b0e1c08a40bda24e110494080b1070e44bc01f935f0e761d84a75914f0646032405e85f90c0e45244d38995022b1aec74440bda24e1104940803f01420cdc0588387225e4d7c39d876129d6453c19184c301923eec05e87870e02132439e86190d661b844718847022a10bc4ba81bf132d04564bb81bf135102f61c380bd020245341dc89af0cbe25da080c9750cbe267205ec6971186230446d91a10dc21c6434c897527de2672058d12f088200fc9af873b0ec253ac8a780a1224e0c8c26180b1066e0cf49408979133e263405e89bd0706040438c81bf11be26ec46286970caa197c4e08787099212b430c82d4820317e43039149137102f6203873b0ec2130c3c2878f1382132437e865f096212b431082c522920b544dc85fb137502c68978441007e4d7c39d94eb229e028489384c3017a02c41be838b070255044cc8791131902f639d8761064625344a5878906721e444ad894712ae102c37e865f058a17e4303914912a502c68978441007e4d7c39d876129d6453c04f9127064644f42618101133e0d1c15989bd0c1a0e7446b88df2342231405886970f0e108432a84af254102c63b084c313821e7420586fd0afa0b1432d89bb269a549408a89b50aa224d40f5841f016202f400f4115822a007c24281190a0d0e7630683c30dc2263435c80f313650ace39d876109861e143c789c1095e26dc90684b1096612b435581eb21aa) (ReplayFast.packedGroup 6 0x394142c3912d220a14b56834288ab115450ecc35190205cc655445588aa3e12505c15f1c0a07724fac3911c0a087409f49bbaab6055496894e4929b49e404e80ef29c92096119826e81ff0e4441280ff0db20d94aef82591299260e0b38cd8929b09241a1841310465a42412c24902be04048df839105764a0416394e50d0203bc2a1809d129a432a07fc2490722209431286cf2a2a03fc9698233226d20964fa824982be46fc4c1821d13b214f41c8937702020f6c4c1843b0422113c4dd833d03ba4b4c1248a0b104a05cc4ee8caa904b0e4461a882506f5282e1ed8c8113bb5a44412c3af0c4909264c18101087608444dd81dd02660b5c08e8249030e05c45bc96910046017c7a68cd88493260c080843b042226ec0ee813305ae0e4408e824902de2dfcb48802300be3d3466f424986f62f2c02f80231e9a34e20eec82513ba07740c1824893bb209460c49bb82be05624c1c15f237e260c4dd89d90a8230fa4ecd279227653924ddc391027e26ce0af810101ca056a4c1c15f020245dc072815b02be0e44aa0927904ae260c8df853d187d260e8bb82ab072217fc35d48c992de0f1c4d5484784f651fa372c9131242245c494827b11920e2c35c86e488ab05bc0c38eac862b379c6408183205d0aae1ed8101237e0e4415586d50d9e1b6418a94e501d611549a2912f108e247a4c0ca2f14aa0f2453a48478a860874157862b058e050a2d2c5a51909115615586d9062a539407586cf07b6040422a843b0422556c4638847123d231e865862a908f4244751817320491c6680f908702e63a7222ac719062a539407580e501de0aac36c86cf0daa0f6c080839108aa10f4365c33b02851156a388847067a18ac89d9471082e109c08e894d0eca1b2c22a471985561b6418a94e501de03ac36781010e3218ac19e90cb108f02744d94719843a0c54a7283910e3202c40a1821d067610f42c74719862a0f6c10e94e501d60394080839102861b2e05d81e92ab6277219dc8c70f550c5615586cf07b60d7c19d89bb21ae49e418a821d13050c5615586cf06be0e444dd833b07b6282c21d82b7062a45a40a04315a37e04041ed82ab0daa1b3c36c835f067626ec505821108765a4402f82b7089e132486b9279238e1a9408e81550d9643a44238a1d06720c5432989810eca1c647c84981930200244ec4a1d84660d0c508c263003d211e3ac831506860bc442346cb82020aac36c835f0daa1b3c86b91bf07b60cec4dd8a0b0422055421d9691056e113c26486a7023a016c14686cb24120bc44238a109417435c93c89839b3e247a38cce2b2056430c38c90b286770f6c08083911376435c7029279043a04ec05d82b922d207a40ab89dc85570e444c1836508760394077833b06c60bc4b488233055609bc362828d06850cee1c8836313060d9421d80e501de282c50e833906765a44119828d267e09ba50ec983089e1cec1c8836306ca4b4c4dd810123820844aad821d099204cc21d83db237e04744238a11115b0ebcb484847a4f216ac15b805f06860b5c13291c7115a211c61a8c8102e62632508c9bb0cd649e44ec8acb056e5a441a1805f04ca471c456c009115a2f62505c98323820874504d1bf0a79276665a96b3196d260e1c88983028526ee15d862b0c5209944fa455193ce27642a8893c93070e441b2898302024d148e0836307b646fc93c89bb13bb0abc48f49bb8722277415c89bb0c5227d6147834293bb1bc4a9f87950a8526ee15c82650f5618ac21e86f0855f26ec1578c34937726ec740817b1c7d26ee0b781631dd926d6746901902de32124c1c983136926e62e1862a936b04048e0947107220d941b192791367253448f484193660f2452d8a3d108228524d9ca13144a28dc420c27b10812666548876b15291d964cb877b0eca2a0a4cbca910efe2a024cac2e91f2526365308a6b0a42298a22acf0b2166301c65c84550ab615ac264908c931329a4536876b1fa9260e1c8836313060ae40a149858176050a4c1c391087a0d943d5931293033a34827817320310f6e2fc951707b525565358a53079228b24a4c9490c1a180450e4949943e180c54641e9882a07a2365c2912d2217cc21d805d28d917fe03c86808b57105cb484481aabe084489b82330d950f6e4a483db0bfe0d0c2d5826528ae12024a4c4810bfe2554147c413051e5a42487c60313e1120608089ab121e12044a4896e83d3056c0f4494d882a10ecaad8c3e9293243ca8389288d0308740a144818bfe16ac1ed85f904ae09941788a87155e038c34083af0d7601e424085f5097e0192340c5ab02022bf41c8917716660f2c81386812056113c09f490f8b56470436c89ea8bff0f6c15c931307b6097c2d5839108764364b0c45ab87b616ac15585ff087649aa471c3d3094517fe2d583db05724c4a2d5c59f07b646fc1e988e30b3e0f6c2fc85ab04ae038c2ff86bb075e01e42408065096612822ffc5ff271916ae2ff83db0b56005c02286ca8b570f6c2cf826f046617fc2d5490d81d6435a412c90d104a30540b98c1c904b05ac412490d8302077247ec3910282437c119953491c72734305894e917309bc11996908bff085c108843b0b3e0f6c080839101c65a44147823305220d0c13183af003e05642fec3650d52031a1edc39106c61a9ca7280eb2a865454aef85f90202)))) (q (q (ReplayFast.packedGroup 6 0x297454a8a4915122a4437e865f0e8a23ec46d93f483671b1407586f700ca0ce42d580c7020206cc2cf83c9100e1eb412c821d08ae194c3b081fb147219047bc41fb83f619147c38c7a83f728ec32f84d70c7e07ec3494259a37e26042cf854304b246a451c8c5d0ca63e1a3d6c1010672019436280eb0dee031c0d983c9100e0c9c3d646dd8eda1b723d6c0650d8a03ac37b89148d5724ac4968763125111de192891287933f6c2cf89152426194c81341b38d8a03ac37b8065067216ac063810103663f6c1e495150d56097c23b88f514491aae522832714650f267ed91bf07222494aef825f079211de90990270b863e121e4ca39145e28ec5148a3714261afc3b186ab11ae553a0d9c6c501d61bdc03296910b5604048df83910f5a260436c836508ee087421f969704b24b4c1e4891103663f0223bc1010722577c12f91bf00ca1b1407586f71302031c22b84770f2a09648df8543125614847db461b8c36545a23bc0c708ae08ec8df810100ca1b1407586f713020ce43a384768793296c54883c9146d11de40388411522288423b8a3890831d84420884711eb0cac509484787920c9450a4807947a29241e48a248e8f1ae435f8a908e7723d436f46f7842e54e2075c90d01d511de192884681d703ac23b821d225e381223bc0eb225e4e321cec38b145503ae0329691082a0ffc19c85ab020246fc1c880eb0daa4e2caa0823b260e1cec39e87610f261e4437b839d08ee1d1c49e8a07148229dc5398a192a3609ec1c5832b0c1a201c47d44779506290c5378a7f14361ae432f847712850e761c8954100824e2c1ce809c92871834aa7493d81d64e2c1c89541260e1cec3c887932d22019420a83390b5624f23a3ca0514be296c2a7874711f6236c93a954d14b2097c50a493d872255049c58041013a4ddc1ce89290d720e0648b892d11fa244c4928607070103ae03285ab018e03ac22b8217237e248422b8217043a24ac96989231223148484b87678ef21d9c54940eb8d8a1134075913b122124ee5408a0f0a9e2a5212cca5704b22a0249cc9251252182c48949118722113409f40eb81d606d2362c3910d8a085ca9d48fd924624442a7892c8dbb1b7c47a95248d8b0404b48841502b10196b48841502020e440af8065043a1b14aad813e8d8b019410e88fd2d22057c8fb946c80cb057cb48841502020194362955b0dba23f647e893902ca05bc61d4939aa12309247ed50b18bd238eaf68efa912b22542918525163d225658e852716511d6e11a86b08dbb1b140af913a8d8b4e34032c15f2d221054080806502b2057c70294e50d360772354c15f112a1e1a2a8cfdb030237522a5cfdb1baa060463a447f82de31d21edcfdb030e05cc6134065820216acb488415087e0f6c969813302be556c8df847f097a1564032854b0aa21aa48b386ad096a1412354c15f135a1e1c310c14b1d3d15462928551079626ac2fec779212d1546292902b1cfe1de40a589aa80cb03948df8391096a12bc03286c52496127c4e3447f82be556c2a8913d08fd15461af90cd0d521ab439c8551134a274c49e89e50296149c1e58e7e8aa3152c2a789af13f6052c1e58e7c8a9724e449f89430a461db484b435f8aa20d7c4a1854b127511fe619902287b7057c5044363993e05bc750435f8a9a153c4ef433988265a4215bc39129ca0d8c35d86a7047107b6108841503d90a36209828d2d210aae1c880e50bf90a2e810901c83d308440f44259879228c20d9c76d152903fe3b18a82818f0e4412c80c7237e577c92595150366276415583db01fe113c89b814300fe01e415b862505161aea15bcf91149631a207fd55f072209641b186a9018e46fcaef924b2a86545407781b313b203fc15583db056e0ce4053862106be11fc21d946d00fe1d6c24d94e328de1b742a0858e8eb741845258cb888ff03fc0d982592a2a550c15b82ab0c420d7c19c80a72abe0e441b186a9018e46fcaef924b01ca03bc4ec83db28e25a4410e81330dba11fc37283830c491b9668d84a68dbb0c4c2ac8cb30012416a310c39104b20d8c35284170eb212ec3ad435f8eee266219cc2b705560e4412c83630d4e031c8df95df2496550ca8a81b313b203fc1ed835f0b565a4421d946d017601fc2408339093656ec3b284bb0b190d7eaaf837500be51c410e83390eee265a19ccd4d0012304a15bc2592a2a23f2149c0e501de0ce4209828484b3031c07280ef05560e44149825926ee007c03c81430876287a149c2930dba08ec06380ef036603fc15583db064646fc1c8835f056e188445c84130dc9188612a86ba856f01e4904814308760ada1afc6dd01ca03bc1c8833d04ae007c03c814306be10ecb48435f81ca03bc92883af0c4a238a149c0c706be03bc155839111fa545c30d86210de218542279137028608cc412807906720a4a47ec1b301fe24a2124c8af0bcd031e1c8814104920e441b286a9018e1b6415594e500fa01e409f843b11fa095c00f41b38492085c07581b3224e5392124c1010722092407280eb2ab608444c281e884930e44124813e890302ec6088a4b1a8d09260808211042e056207fc3db02020e440af824901fe282c4a689b329ca0d9424089f51b3e1b6421d82b7137526ce4d98a0a929b09240af894c941709240af894d01fe09241ed82af043a10ec5058a1f81de) (ReplayFast.packedGroup 6 0x3ae4fb895713d603ac32282451ca10a0603083f107de0a0410e82630a810ab6b509152846f5a449168237003d0aae10e9312850301841f783f10a8652ec03083ef07e2150ca2583ed00760a04148c2ad10490a06030823300c20fbc1f882630a8508e61ae82390d75031e0d980c684c70e44078813e84ab00ec9048084846710dc86f41fb919a3bca0d9d1651d46059c0b88c4682971aa43ce410189c2361a075c9291356052c49f40c792262494122891480ef0a2c1af89230d52423a032c06107e20fb43294063951229c42908a7c80c30e44032806105025394156814080c30e44063806506ea114410b8211043a114c08091bf00ee03ac36a954122ee1e2411980ef01ca556c0308fdb036607ec12a8063003d07ee738817302de40148978c7683673f6caad913b19fa0f6c23f81b280c30dd422881330422085caad823308a61e443c4821d03f6007c03082910cd6095413185590a0a44ec67e86ad0e7a4a8c257849f13722ac438c8a1d0cfe3672131d55b22760d8c81142558a8a04441af41fb86ea5ab2075c0770722031c032837508a2085c108821d020246fc2a180eb0d9e54541b2955b03f6095415586a904c50aae119882284c7098c1e58e7f029624cc195892e84c7252c195897684ab031c7b841fb8722031c032837508a204041088217043a46fc2a18077135a07ec3c3825483f70e4403280eb0d9e0d94a8a823303f6256212ac1b3029625020fdc0e501de007c195828d130d03ae1c880c700ca0dd42288217043a46fc2a1810101d607ec4d68101135601dc080894b0722031c032837508a2087408089a5018e0e44032837508a611440fa85270d7e1d841ce88d711b223844558865114215d47fc8391018e01941ba84530ec209dc080860d0d120cac33f871312ee1a7414785e7135107ee0758391018e01941ba845100ee114c3b0821103f6149c35f83cb0df603fc47788e911b620c412c8255018e0e44032837508a2084449f42598812469a12ac39d14560dac1d2814b125d07ee1c880c700ca0dd4228821d13ca0e44063806506ea1144108894100ee03ac0a58101018e0e44032837508a2084410b821d237e150c29181591cbd06ce737955b02aa505c2a540eba37e275c1c880c700ca0dd42288217043a46fc2a189d300ee0e44063806506ea114c3b08451042e084408091bf0a4a03ac54d8af70812052c1e586fb074a39fc41b955b11e60d9435980fe81d701dc2928391018e01941ba84530ec211441088101237e1ad4075838b0366182c30281fb0dc603fa0fdd1bf07222bcc57a86d9075e0d920d9c7610a4a1ad4aa788d910ca268c07fc3cb0e2d03ae54b8aa90812052c1e586fb251e1c5a03bc391018e01941ba8451042e46fc4908391018e01941ba8451042e08748df80ff0e12150c075807708a61d840fa81010e8e248c49485210dbe23644708865114215d448d86fb0e261a247fc40ff81d601dc063806502020e441ba84510422114c10b821d237e24ac3c4892304c60d2a075c0770722031c032837508a6114410b827702021b3ca8a91af0f220d9411d82332a2e03fc35d828d01d6186c4958917125a2494332892681d7189c9bb80ea81ff08cc42140778bf2545c03b8391018e01941ba8451042e24e203bc391018e01941ba8451042e1b641b285f92a2e0ebc4a4406581fe17e4a8b80ff0d8a0aac063807700c903ae50b8955147e28b41928fda80ef17e41c882cd05a601ec03b8255003d019607f86c501d61bdc032839103f606ccaef41fb81fe07ec2fc85ab018e46fc1c88aaf0626539492582590bfe0ada189c0650d8a03ac37b80ff155e25242fc91bf07220f4c18983650d4e17c425b85f2862707ec07f85f90b56031c1c882590bfe1aec23e859a84b31e5c22b81330dc907ee06380ff072255048bb81fb0bf2095416980770d7507ee19c969100ca1b1407586f701fe0e44aa080c703f606cc18984150b560e0449441b38bf2097c4a491630b2e12dc2f840ff872203fc36a825903660c4e36280eb0dee01948df826392421ae449442598f221bc205ac057016906ce06380ff03f606cc36280eb0dee0194b4884150b56040449188fd0626246a0fdc21d0f26115a0d9c0650d8a03ac37b892881ff46fc08085ab2d22105403286c501d61bdc1c881b326ee07ec12c80ff14b228345458a71150e29f42a787470db903fe12c81fb0d8a03ac37b80652d2210542d58101237e0f2413188c107521d9c07f8a7e87931adc3618a728697246c47e892906271b74496426384b216ac0fd80c70626098c1a543a987922a521a5c6c501d61bdc8df81fb0a8606cc16b80652d220e4408e834b027e10fc1d443c992762a0436e8a9087533aa46538e13212e02e4015930124990c4e36280eb0dee46fc2a180652d220e440a1843f0f3a425a131c1330f2e115a12cc1fb072206cc9bb86c501d61bdc0329691082a16ac8df86cf2a2a0d94131825704b61bc422695170286538c1d48111062609621d4c4150ab21aeca3780790d5e523c31342598a86423c35d8079131907ee0d986c501d61bdc0329691067216ac0638101043a115c3b08795122e0e448df83ff26ee07ec12c8a8b14e22a1c26b87470e75072637d827b0716553c46b88312342209ca9681c9075109661c883ff26ee07ec49684d711f6236c9fa892883f7)) (q (ReplayFast.packedGroup 6 0x196c1478a8e851b1bec32187150e8e1ad45394281872201841db83f107c60fbc1f6807d043a098c3b0878d050a23bc47488f111b620c44628281052a0a3414986fb242e0964523828f12920a42149c0610ec20874131807d07de0fc4548839d14e90a4619892170c862a34549865b0d250a3651b921714710a0647491a1072201841db83f107c60fbc1f6807d043a098c3b084390f1a0a141408a21152a436420586fd0e8a196c547428191d220c41c88061076e0fc41f183ef07da01f410e82630ec21e34142828111d246841c88061076e0fc41f183ef07da01f410e82630ec210e43c6828521b207241468a8d1526102c32d93e4851b23bc46d86b5050f299c36f42859452297452f8a5514b6190c37c87470e2a23bc46d9217142a072452942819f9e288a12cc40707450846456813e83f70cc4306838b073a235c46f8813101207ec571828f15fe09f415480670d0107ee198865f04f6103c188411580c20fc41db840b0dfa09649f395250e8a051c2a281ed022a0a3c32d8a9e83b71bf441891a104b24f9ca9281db1539072603f868082ab05540308445043a0fb41f78391027e050c1ae81c9027603fa0edc1470a8a07b20aac21d072204fc030843900ae1b641f683ef072203bc072835d02aa03c411b868082ab05540e4c21d04c601841f882b682ab01841f683ef07c6087464e8b172a1a245207fcc671ee60b6c78d40f1835656942ed40e388260a349f840c785c23dca03ec0570c36031a02bc057297601841f68057289603c41c88065046604fa032c03b0521018e0318e391b2d018e0b381791b01015e07f80ef00c20fb41f7809d02aa01f4238835d01c601941f8805700c6072410e814a8393312462085ad1871018e03280e300c203fc1ae807d01de11c41f683ef013a015c0aa83f1072207d40a5806308721e541899691028616943d58287128d018e1c8806107e20f8c1f783ed00ca01f407180ff06ba03bc2388155013a015c0fa8b1700c610d4365406380c631446158c87191631c40b382dd0e1628e2031c91f02ce30dc2d68c2280af01841f883ef02aa018c10e80ff01de0fb404e807d06ba0394071828107c60e44063814300ae07a4aad8c43185e059c50681bd181d055607f80ef00c2038c10840ff872204fc03083ef07e208740a580610886055407182810392319c17c80fe8393018403e83ed12c90556140806500c24e3410e83ef07e2052c7e3413b806e027207fcf7305ba3c6a071c39101fe08740a1806107e20fbc1f6813b039203fc10e807d00ca0554071891f02fa060c6c982e11b41038e03e806107e20fbc1f6813b039203fc10e80e3050201941f1839101de03941ae805703d2556c48f817d03b60b9c43b41c992e22454293896682ab0874030843506764e3202bc0bb00ae02140aa843906260e0c16641558966163a09dc0ff043a038c03e828100c20fb41f783e307e20edc4b28155124a27ac4ea89a713da1ad437d813b05ce07241cb87e113b60e9c41a883f28fa05d476c41c985025404030415580c20fb403e896500c20fc44e78645027503fe03e806107da259403083ef07e2052c071807d00c20fbc1f183f1076e271c48f89cf027619144f589d5134e1de435a86fb01fe23bc47488db106228ac1b583a282770a040328fc681c701f4063c6cf00c20e44a8b86f1088e10e409f81432d220ad43d5407d8502019403083ed07de0f8c1f883b70722031c36786f12a2e1d8422384450f2a1e2c30a813f00fa0d7404e813b055a038c4b5897112c225cc4b686bd0816196c1c2413b813a052c63340eb896a128203ec39101de01f409d40c7850201841f683ef07e20e44063815501d61a041af40eb82aa031c03083ed07de0f8c1f8839100fe03ac071821d027e0724149834283930e4422c83ff082a105c20981c881d70554075828100ca01841f683f103f645c480441fb818e055403e82850502019403083ed07de0f8c1f88391088604fc072835d02b607ec2c7835e83f72f3cace849b03f63d0c82882c514650a16030821187da0fbc04e828119390556075828100c20fb41f7821102aa0a1403e809d193a0a04032806107223dcc221813f06ba3c6c1738fc6850b0a04032806107da0fbc1c88141028603bc1ae8443013a3cb480482e718e907ee5e781fa8423019403083ed07220874340813f00fa49f4072835d22a610d4142415580c20fbc1f8814a80c7225403140eb818e0a04032806107da0fbc1f8839101d60874108814101de0d7404e815481c71b841a580e315bd0d2e293852515ad084603080eb086e0fb403f807d117201841f680eb29e6084410e828100ca0fbc1f183f1069505560aa835f92e225bc0a585fd12d10d2e0aa81590296258448a8621126105560a5833881d70c8c063828100ca01841f683ef07c60fc41c8813f0286116407780e506ba01fc1ff8415082e104c04e8155039203ac19c814b0b1e0d2c24d835f08ee245a1afc5270366181c4ea434b92b20c944c34339a2ba0ce20e4c96f128a18340e441f99df625a448a81f91261031e0308391088e050c03f80c6867332b416e8c5481c7148c56d40c780c2111c21c806107da0e4409f89dd06ba22b40718f5707de03bc04e828107c62c5c06343138c56436431142b787de15020e4c95d12e225844b7893112e6251435a87630391) (q (ReplayFast.packedGroup 6 0x1e14333840e83df29a41dd81ef149d103e558823b23f2263c4d089cd12ca0f040f743758e02102c8b0914106ea0dbc2f9915b1562263c4d089cd136225941e08fa088174cd425d87588813175c88e8270880f0dd43a885f087e3169c8e641fb873607ea1f7c53924fd0d6e213833306590af61b7837106e64aba00ec2bd003a0d6a1f6cfff0dd6356a1f1c27f0e910f6e8d5926487ab14e42ee43cb89aa4dc21e4c6cd04210ebe29f845a825b04b400f43a9a34a45621d3c5cf0c990e96179927c874700b41718096873b1c6c3254399861a3e521cbc03d08d90e4e395835d05f6531a0fdc28303f50e2e17d960484e70d749128272870b1c8439892a30b9e13a43ad82728707160c3cf43818b06549a1bcc49900b10dae33d900286cf52a4871910286cb21b416b811a86c75374054435f86360d120b4c16903063a7a1a8c37306de07c20d7c04709da06ba139c2fb04e50936014824c86970a6c0138262867702e428884e12556212c42890dd0e7e4454a07431383320bccad242f981520b769d793aa859b21bc26242c989c214ac448884f253248d2162c88f27c214b215bc2f701390ad601482b3809e0ab6037860329550aae2ae850b10e10166163923100b10aa605f937085271ee4148c55b24650a3e02680292ac90a36abc885718090a1e4248d0682a3341c0e68515017205443e242858af20de2140c02924c250f213bc67f259252aa131c04d287a1f0c8814259a2563b4c8a14239858e1bfcac2423785ce4782119c08f0f9d08461cc86ee83f7107cb1f41f98d820f441a841ed8d9a561a0f4c6cf2a31076e367839306cd072689191210d921e6a042d3070b9e4a8c29c956e810706c439a853e80b3020c02d80590591020e0418085056a437a0d9c2f70c99059e30389cc82ab18b4434414b857609b20a1c84d25190456285855d252103fe45b91e081e3008c96540ef80a641f205ec0bd12ad038e0d2914280fb266c1dc89ac80f3013404b8ed50d324b32030c04d28bd007e00f83910286015e02b806107da0fbc1c8807905f20274077915680f30184223844301e2007c071807d07da0fbc1f88391297605041ae807906bd03c600f80e300c20fbc1f894bb0a85007e071806107de0fc429f80570722007c099915704d2548403080ff046603c402d808481ff018407183ef07e2052c7db40f188d213d200fc0610722588c00f40e58662401a05aca690c1a285a03dcf6f05c2318200fc06100ee10e41c8922d00ae0e448ab806107c62c5c1c8805722ae0394077801f0b32512c071806100ee514c03d844507da0fbc1f183f104720a2407880b5097a07b2078c1e9029603fc0fc407b80c20fb41f7813a80ef01841c8962300ed01e60a580fe80ef0e4402b915701de512c03b807d0db201841f683f100f211b4327815480f303c403083e307220fc41f783ed00ae1b6403e80e300ee455ca2580ef01ca01e424c807b022903c603083e307de0e4402b915701ca0fc41f686d900fa038c03b944b01de01e41f686d907e201ec32785d480f710d411b40798a8611641ba8415082e556c03d80f102ce01e402e9163156206cc3b2814b2165059e1ba81fa80f70dd403d807903f501ee31485970c9e059a03bc0570db201841f683f10722097c03d807f0392512c23681db058e116408a841500c20fbc1f880e32896150c2d584c90d5e0f542ac807683b7193c0a240e380c20fbc1f8821d04c6038c0ed41fb8566007a0edc5410832163a0e4c375056211620b3c46d0bb50556b5b8144827f1d8c4ad41158c9e176a078d5a503560512071c11502aa072407185270f1a018421c84450ec20874131807d07da0f8c1db969104ee0aac033813f0c86076c0b380f115522bdc90b838b0c1a45ca078c1fb0d6a2c9407893e7164220cc14788f909ae2b920fdc6fb0e2a4a6c477840b11b62c9490b8ab882cf059c0b8816d187a3b9c0d58d9283b70cc41938ab915522a9414795450cb62ad209fcaa315ba2b6456692170716183437c86b50816235c46f88d9234220244328745055219cc38a40f18816196c9f388ff27c9038e0308439043a098c02b83f101c604fc0788ab6827f01841db83f1043a098c3b081c901c60f8c57c878d164e076c401807d16460fb456d843907220cc41c5860d0286019c15482772d21038e3c680610ec201f41f683e307e20e440718acf16022c0c08a81fb15550456030843900ae03c6a9080ef01ca0e0cb4840e38f1a018421c8445043a03c4b488391027e01841f883ed15c20e4407780e5075e0e0c0718b37158a19ac574865d06623dea078c1c902aa1e3403084390ec20edc20586fd022a235c12c874511f220cc9f3816702e2084410e8391027e050c030835d01ca03bc3c68439043a015c36c83ed07de0e4411b80f101c619ac625421180c210e410e83910421096603e806107e2197c32d8259073a2b9c1478b3484b301841f8839113e60a3c86c8aa6822b20c48d0811483930e4403083b707e20f8c1f783ed00fa0874131876108721e341428259146e28e451d86b50df6102c0e488d723421d1426b865b144a0a3c51a41c9946e250c0e48a1284b30a041c88061076e0fc41f183ef07da01f410e82630ec210e43c68285051a2a4453a8a950e8e096446b82931442072686c81c9050d096637e840b1062468412c87451492) (ReplayFast.packedGroup 6 0x544a1bac2a12569027601c81930139095e12b8a1086e7060439240c5818a4c82187c053038a02a4996920084c3170c65042118052573a0f7c2c510d9031606294c083a7074cb1640d5809a4a5a009c03b0b9e170c0098d1b01a9072634781698d16400a009c0130076173c2e181c9094d04560b481148393131c0094115a31a37ba06ac0130076173c2e184a68027098400980d5022a1e3c05a41158b86004c130894f0c1a12144e6401381aa156c0098045008200842e785c30e12167c0e481ef022a517482741ef8026011402080150b9e170c2cf81ee8393035402280410b9e170c384859f0392084418784af192d0c3e2ad84af1c0640f40c184e1283e48d2108c0130b8642420e4c0d50026011402080210b9e170c384859f2122156c0e4821120aa37cc2858183252108469818e0c839332ac60f8c851962142c27094a72469035600980450082173c2e1859f01aa072410884c9192d0846264821084d3325c108d0871c064c0c81e41c981aa004c0228041004200542e785c30b3e07240f7cca103de4114981930d1b3e05c48be95931b1507be8278cab1c2e4c340af8d9f25c605a20e4c709022a413c6558e17215a1194986884f030221bc81784c50e56158c8594115822a307c6428cb1237248d208ac1c920aa04546f941c9a60611948dc8e1e822b060c08a41398bc24a0a07dd40b246903ae3c8821081ab004c13480450b9e170c32486d109ea03ec37984852a7e0dcc395871b29820354075901f02725b3c81d413995a22bb41e68b0481d7005425784ad0a0e136206ac5c301f612143b086d10de60df4075953f008a173c00984f50076010401087090b3e04e4232884f10de0c3c70480410076011413480eb0b9e004c27a80fb2a7e1b442e186f306fa12143b087090042072409c859f08ca21543e0884f10de0c3c0f780d502be32748c98be883df004c2e7804509ea0984556860303dd0c3e20384e116162c4c58286770d1e15ac2ae8405070d04e68208ded17aa320c0c18697022a40e425a904281f701142e7801309ea09842e18ab10bbe0dd409c80fb061e37b48208041004216ec2e785c30e12320c0c181152aba410a187c013008a00842cf8465109e21bc1878e09080f19dc1f7d5791c220eee25d8e0a861f13840f7c03b0b3e0084232884b10ae004c5f486772956425425b906a827313d481d907b1bfe138407dcaad0c1a2c4205ac419129d004e2dd826103de04e40098ab10b86167c2e7803b06ea557407d871f0e521cd40228021002a105426d83ef016a0c3c1dd846710964384203901f1b3205bc0c08cc716ce361402691fb0151101e345902b0302384a1ddc3bb0d16407c0c08dea877740ac0c08df886eb12b425894da861f0104632401382720eec0f7871f0e521cd407580450076010401080150b9e170c2cf8013095e12ec25a94c120fe0c3c1f7840b06ea321480c81811be50c3e29e84d902be13f4203930d20c219ec82f4013861e004c09c83bb03de1c7c394873501d6011402080150b9e170c2cf8483298213641f7937108160dd44da430f802604e41dd81ef0e521cd407580450082173c2e1859f29b612c4187837586ea3282009c139077603ec0f787290e6a03ac2e785c30b3e004c022804100421324260866b060e0c3c232884b21c20dd460890e7191d0dd698693c1138e27443b689cc861f321482a903d20320dd48304013877603ec0f7871f0076010401080130b9e170c11d859f090e12dca6084d30a7a057c2078c851a8e2f6482f830f2325103e9868ca087771ca42e184850b8616ec130872903de0eec20785330e3e105455844198c1a273220ac0150b76170c20a84d92981105624193f30a0d103eaae911b15610eee29b81ef0e521cd40758041002a170c1dd85570af6446c0ab8414877714cc29b80fb03de1ca439a80eb04d2011401d80410b861924368840f229e10641dd841f0422105220fc419077608746348dc72a0a03545304419a0463a0469d8c81179a436c6f3440f802a103a20ac2af1311103e29b873526e103ee25987290b86446c0f7871f0e6a03ac02282610082005425f84bd0972536c55880fb0a660fbc2058ca11c1a54140c081752d0a3bb2205ca6914c629b43b690a4837340ac16f900281f7170c2e7803b008a010401080150b3e530426c84fd080e03ec8159061037238aa203cc8f167e225c64240fb81f6415481e901906eb37cc2b181811d8903ee232884f10de4c340af80fb2c8107be2e185cf007652f20dcc181261904e639485c3090903ae09c8269007609842dd85cf0b8619242cf80eb037212dc25884a083731c040228041002a0dd48bd84230ebe4a7439587290f12057420381b703ba0eec4a4901903723202075c4af01d506e6394872b0e020114020801508464a740ae81dd261904e609c826904c216ec2e1864903dd04e638081390eaa1d3c205413984d209842dd85c30c9255741ba8ab102720c7c20b81b886eb1e148ad836f063d04e63a987890e521cac2aa8701008a01042e785c30b3e0dd4b6281388373253c4b2898f139a45ac4d8413984d2011402080150c920eec0db81b903b204e21bad019205e32049818de683df1c040228041002a08ec1ba918722f6108c3af929d0ec21cac394878902ba101c0db81dd156207ba1bac23b096e0dd43b0872b0ea2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b965a48b5f0b6653ac5ba42478ad6130c58c935f004200fc1238bdd0d9a37da123d42d1b950916436886b109a215c232887f08f5080601a943d2b36091c122820103fe0f82365c029009e21b4435886f109a215c3d994b108ca4ff4acd924f0b5e203a2c7c41f0f5d0e4658c8fc8861f3b5c1c8858f1f6e0c3c365870719050c3e76b86e50dd63ff41878ee320490c3e0bf856b097e356418784bb21311bae97b856b1fbe1bac25f90171a8205fc18787018976410a375cc7f0d22412a372ced70ad6130c37284a50dd51b9676b86e50086170493d8eff08e60bfc38484db1f0205fc12946e597aa3d043628fde8b1f0e4476b8fb70b1e1b943808707a5ee31a2380c3911f6e163c63046e59f6e1b2e6298c730d8a2cf22c7c58f1f16191697b8fba8b1f3b5c2c786cb1ff9163e76b856b275621b4437888f0f66163c3228fdf177a010c2e0804f249e11cc6e984db2c5e53ac73646459dae1b145d6458f9eb619fc79543919dae1b643728391275621b4426865518e6314c01a846508c6191425f8c0e87233b5c2b5942d08c2130c1c88c7f03563b8c2c784f51b5a127c5858c570d8a2da237dc4bf1ab10e4676b84bf275621b4426888f0ad650b432a86fb006a1194231859f09b6192c1c88053247e191437ec4bb1ff51bee6808053247e1bde25d8f548dd712ec76146e58db23b5c25f8d5500a648fcb5d46e38d22425a370cf630cfe3cb236fcca50dbb19fc63946d99ee21b5e33f8fbe85d721bc3d98461009e00a496b82ea885b10a421646d58cfe4252367c70904a51b3609192d88d973d5c5d986c5a7564ea487f437f86fe352a1c8c70908d212ec1c88ccd198605fcab9446988d214b428884bb2ae63382234c17f13050a76167829d129d0e46234920b07225502322d3ab10d6215c8708053247e0be487394250c8a5042360c04f25b252ac03781290b2209f4964867f10c51af604893968217042c3d046bb973a36bc091959a8d7300f415c82f12546173c27286510e3e16ea35bc499058e00f42e4826f297e09c417691be870b0bec1c286508d6b532424e90f08d671cd4061c0c305ae57a478340c3823621b4262855b01851aa687093d48d4f216434ec84d08ed1a6617885c324324b449b84681857202ec17885c327760d0c03290ec890716a417184828a5f450c0af912b05ae0b1c24c95c70112136c08e80030fb21f5445e88910a5d03b6163849901da0222334c0b90ccf2124959466589d61714a43465f8e52400a322d497061222c4864463f91a619aa315c70f0ad24814262462980ea1ff4931450385e6140a311c8591d9e217220bc027009e194c20f87af00de0a541a18349060e105c87c87c710b652ac32d8973048a27ba310d3c31e01186e013886d10d621bc42687b308ca118c037823f213d05460b581508c2b15349fe4605883e21aa2ffc08f08be21b4435886f109a438442b87b321ce52ac9bc86610f9d17f60478027009e117c436886b10de438442b87b321ce4df4a5593fd00de09fc206810d053e20a441787ef116a179c2ca882b285214440e845f3809e21ac43785490f6612ec334870100de0a542f945fb85ee49ea2f9c3410f124502159c86b10de215c3d982b28be31294ae345dd8aba4b9a2a4c04f21c2215c87c85492955175e2fd94aa85d700a403384c310da21ac426885705d50a66abc855d03dd09de14c82768bab119420f884a8aeb04142ba45bb84de09b411a86db0d6116e623883008b6f2f5405d8d4084a3156c12887290b9614ec2e084e526ba3b5c2db844f0de61e7a2dbc44b0f361d2c7dd83e98cee3efa128c55b0e52159412893a30dae3e2c2dc85c109ca33b4358844b0e9a1bcc3cb42518b3e1ca482185cf1eaa00b429d853f09b613b40af8e0b2bf2025481187bb069a09443ea963087cf1ca406182d723210d4693391c281eb07340b8931c81c306b49e980bf007e595c0ab921d03e20d44087811725e60f9c07a40dd82b60fa4b55400381c2000c06e438f80a60f3c001931e84bf0e3c12f95de8b571e1418f45a79562447c55745a5955e458c55843dbab3a0f6c1cb459baa0a37722ccc05126fa439c0e195128b2f180ca124575881a544a0fcc3d103f10dfe1bf90e6884f05f421345579e02426c0e28d5a8aab13149d0847a8a9f424c7fc868920f5152e4678e0e8a872fbc293cf010246383a292cd9b1b0e05946f1452197022fe45c785b316b10e762e1839c83f31b040fc94470e29141e1868505805e4baa274c54d1ff5135ea748fda89a73fac7fe85e12001121e4c98d00890700bc9a5447f86763a92128c03104a1079e0fa81e6870306a41c0447d85ea540a03bc05700ed0d4e24b835288b3130c22c4477805e1192238c5b725a911a601f962681d71b240754397892e0e5a20bc4172d0d02ae01180aa84a30b8c12844598c6e46ca228c0252b45113601391fe888b073471d443f8fe2206221cc7a9025510de63089951ef901ee03d904687331c1c8c4437f9a260e647b7437186e244c20fcc37f03f110d601191e10f7202aa213c1c52639108e31d9560883f438442b92588833008c8de4415805e118ca20884b064e50da207c02f23e24fe2205c68f080f19fc8624405854a098a19dc16b00660cea1c3c04f00524aac425885521c2215c3da837da1ce4df4a12806f00da1034082827d024e) (ReplayFast.packedGroup 6 0x3a42b790aa83fb0bfc76b8053247e145c2d1867f05d60bdc0fe86cb0b1a13142cf841f0ca6581c3d788390e1208047c041fd8a2e1c6c1628d350b3e07f2175ced70a2e3cac36584c505d61c5a2d1cf5b01d215bc0fe90ab0b3e0bac17b8d348b1b00d42ea40e980a648fc01a9337098a15540e0886d10d62134870885708c6119487394110b4609fc07488b10bcd153e0298f27220a44bc3e393951b550bfe17f8fbc890f2c64b2a442d932617ccb2a42ff8e4a0bfc216848705ee1ca42a78f8b0cfe3bfc7fe454fa0920cdc851442d890e0bdc76b80351f7e345c25e858d10da213439d42eb8e52145c21681ad2722153c2c6867f05d63ff22c6d4670cfe3fea2a7c7070aca4272243d27d0986153c2a287290a9e194c2cf93d31dae130c2c68487163235049e18d588b1b013c261945f024616267088b191991153e5d68ed70e524f4c21684870a6319fc7b84487a092428c22bc5c11a6910b6013842d0f622134af48464885b013c87f924f1ba50bfe17f84868857350497b8d5885ff0bdc17f84571dae130c2c4858d085a400c7ed856f085626da216c42d136e15947dc4487890e14c22a2cbf116322d42298d27d1759121e76b84c300ce121c2a282f705fe115c2a784a50e1e473c09e8d1d097a1634298454f85ee0bfc22b8067098616242c6854f277a04f4298cf810a6219fc8018dd30ade10ac0918a028a6314c48004589897a345a2a2ced7090e130c2a2858922561c3e83086911fc916263878d588a8b130c2a293c31a822c648244545a256153a243c517090e0bdc38a85450d9613142b787172155121e28b93d3090e1c4c38a44878a2e151436584c50ade1624243473b88ca167c95647318cfe2e6ca0e8f2a8e4b130c6808f5b0cfe2c6479547218cf63d7238dcf5d0ade0b12389c4c30e262c6438d856f0aca35aa38dc03525b21c660918cbe8e2b145c38987150e2f15bc33f90028e2b131443787b321fe0daa389c7070e1b15bc2b290be8e0f009c02792d90aaa1314091886d10d621bc365884d10ae1eccaf994b127fa01bc2d7887c8b13145c26186cb098a15bc7ec8b191a45153e29890030cf63fa2298c691090f400c33f8fd881971cd417f90850042032a162c04f005213142aa92d910da21ac091884d10ae52c423284790d8621ea0dfcf49163233fa076c2e50e2205fc0df405180a231947dd8ed70a9e3edc7de82c5090e3c64298868901da0c4c7b840eda95a1264ae3868909b61714029856b09861c1c076914306d2057c9ab86710e1a12ec8118dc50b1253b2386c0ed1f121c4c6e547079fb619c43838ffb0d8b12ec7bd45318a621a242d98e6c890f0b147de8fb70a9e121c36286891a3a02ec7bb46c59dae15ac26186c50e1a1a24687831301da344465f87138e220d34297470d8d1214c468744879dae15ac2618f570d8a33e2162cfbd1dae3edc2a782c51dae3c643868f8a858b1a2424382c50e260b14689471381763dba162c5ad0589121e26184868a6303b412c420990da21cc44780750ff214c400183d1041104ee179819902751b962d982f903761b92386c0530ad60b1401a93ab266e155491f886d10d6070442690e110ae118c87394110e1a554a375c56b20c650b499b85b31c5a06ec9e88ebe8d8b12644e384bd0b11153e76b854f0d8a1bac5d6470b8332450a383c3dd26aa488a375cf1903ef4eac43590e121ce215ca55827f27fa21bc3d9886d111e4eb40e081c300a648fc2b58027287a4c4414f81f70fe51b966fa93d11d1d1b1676b854f175a130c78c86c507be2c6468b43df87be345a362c6c51ee1198625f8d128a9f3b5c2a78053212648fc2ffc6712d7642522a7c54f1aaa0e4626184bf0721153e261854e8a432dbc9e885208bf72d642f9cb19181111a658c8fd6861f013c01492d9295601bc8a8846483fb4e240fe8060848f12fc6aa42458ce23f22094c02925b252c49989496824352c423290ff09de1eba028c30f1f6e0484a0e8ca11dae014497b941d1905014605d941d00a2303c029923f0976327a028d3ab10d6215c870886d109a02eca0e845f189a0b1401a85a308c6303c0288ca482430c3c7db812118c901460478053247e439c0289425282243cc330850f1055048676b8121097e04a42348b570976014c91f8bfe82530bdc326859f097e3b5c26185fb093e09140948bd4848b50b49d582c5048a1b92090ced7048e3d5c2f9812117d917ce9d584c3285a1c2c6ac90a30bfe2fb2123c2f71dae17cc12380430b82569423986530d9f057c26d86ce848f091c17b870717a9091e17b912b048d17ce76b84c308c24eac24f8bad048b21bc3d9804f00524b5c122446985ee19342cf8f57058a193c38484bf275604a401385f310da5694447815f097655cc6b342c5a75600d4adf412985ee193c38484bf0ad6013c9d5886d10de223c3d9924f0dd6009c2f98cc5035653ac234412189860bdc387856b009e4eac01392d910da21ac43781230252048444790e110ae1ecc9fe806f052e1c4cad2815f058a4e4c91f87f2858b057c17b8ccf29d6338c28882c48e27351c6f993b329d63a32387cb192256417a385cb191d8e38a2383c56b009e4eac436886b10de438442b87b327fa493c375802725b201bc0948121052e344c17c923f272607dc41782c51116143427f46eb99fe36ac2d994eb1c91)) (q (ReplayFast.packedGroup 6 0x1cf63418fc6838300fc9af81c08e77009c0de873185422b520e0c4d70dd6064e26b81c100a644f476b82f90b661a0c0dd873103263992398d1e51cc91c6e3478ffe8e2f1a3c26b41c189ae070489a871688674c6425d8e8a8383014c26b8677283a10cc76b923f05f216cc0dd868f0dfa070238bc03f26be1a3c795868f0cee2e947bd802709760accabc8f7489af024c23a84d68e2b1c547e9834b17651c5632a8bb30bfa12ecabc8fca8dbb19dc85a8f61251a108436e470b9e361b9694684210dc91bae3478ff88dcb19dc34790050976402a36fc6831a3d1b7625d90ae8d9f0c4440b888689bf1a3c3419008824300a41478120853b11d42618461094244d414e43e3805221b443585fd109a438442b94b108ca439ca1284df07c51b0632a86c12af21c02360c5fd1e251aa62fe95788adb34bc5ac90ff1a1115562ae8d56826b533c09a452d89762d52290d5d12af1135e89e809c88630d2c6894211809e00940918211249d0c3e89383d281f32f6c6fa8e8f040a415a04ec6cb013a03e463242dd85f64422130c68918e503e68938fb71dae098407c852d061e47a402984310d120b749be81bb1ede3954a1693d11b6d0c3e0298431061e17248a1948702be136c129871109ad03e68938ed71f6e098407c85210a5b1a247bb4521a75621b4447856b0b92521c26d962f114a135e3448e5517ce3f6a07cc26109ae130c8ee80f889af3edc76b8261061f1a249d5856b0caa08ec43787b310d6215c436884d174a0c3c7b7441381763552130ced704c2148420984d72141104e2908ed7082609842b5913520ba50b499b85b31c4e06ec9e88eb88a433b5c2098261296e14848f493ab10de1ecc2d980531cca1e6436045219dae104c13094b700a60be42d981bb1cca4f446e4942d1f250986130873c89af4c1c2e792a30d9e55ba209c4bf1a3a52dc6ad43d3a26a58ea130d4b7212508463e99324813b1b2c108809d04c219c4652426184c219c434491272025098676b82610b920f4c26d841300a609142b58431275621b4435886f111e43843d988a521ce0c1c290867f09ae0bbc15d92791f02057c18988a90ada39a2290d1e90e62493c2908d8f0e1637a2290d64b29d63a12209c5c907a6136c76b8d550ad64eac436888f114a53a47c042618ce25ae41229049285a372c9d5886b21c2439c183856b266e06ec029843102520b04344826103834f4473b412980a604a45ee8e9127564eb443781bb0f66493c9e88df6825315ac029942d2756155499b923f10da21ac0dd81c103862134870885721ce504413f812917064f445b8426185de0d0a07cc6891a1d027610886cb013a03e465193190dbd03e63658211013a31ac63486cb0422027476b8261193a303c07c82c118da1b7417892191f3254d403282350bee1894969879127560d04354886a81f315ac130823b0a4219fc29682f1057603e49dd8343008a104c41283208a5b2cec38a8c708a43322438a8b42813b3b5c04e84870a4214b4860867f224e4042296c4c30b9e3f4c33f8f77283a44b2290c56b0b9247a489a948709b64eac436886f111e1eccb1785210a5a014c33f8f79279e1b065da924f1b9114b68f48b5919ca013c927879919a114869d5886f0f6630246b98ebf009e493c17c91fd1c59027629684871dae44d435f8521208e50b436082ef1ab616cc732809d1b911b06a16856b1a3e19fc99b85b31cea47f46ed45218ad62d645ed9337285a06ec29046bf8dd635ca296c23b1dae013c243856b27561c5443787b3249e44d43728d48890f44d484942118d9612f41088c6485fb0beca4e4211ad923edc10882fd0e3647a45f785c907a6136c8f4930702be0aac5f542fd8422130c03382fd085b4e647e842fd8e763ef2108cfb71dae084417e84c308590bf676b856b0476130c02793ab10da21bc3d9924f090e0bf435f852d0b3e3e4401495f28a5b4c1c2968dc70326398a35fc71520a90bf676b93ab009e21bc3d9924f10da223c2b5823b05fa4c1c2e1815f0a5a1afc38b95728d7f1c5474581931be108462618211085b44d421642118ad608ec9d5886d10d621bc42688570f661cfc1088323061e44d48314211a75621ac42b886f0f6621b4447856b0476130cb2a930702be4a4cab987450d7e417c01486c104211d1602793ab10de1ecc92785c31c224eac436856b260e14b40c98ea68e7f1c5482c473da26a42c239dc2fd0b921932398cb8317ce2f42392c67117e11c6e89a90a08e2f1c24a52452d911e4c1c0af85110a5a1c24ab74715898a21bc3d9886b10ae21b44268029058a52c423284df0d811b2e63281fd8d9607f2389c19b13f91c3e25f8d5a8d973b5c2f984bb00a648fc7dc45f3897e345a2eac4bf1a4d168e25f8d008b1b1f4c226454f9a8a081466d41fdad9207f217fcd4116323f7a074c0e9203507f60288fbc81d301d42e9405180a20bfc0748fbf03fa153ca0e8bd527862fb22a7c201175a4bdc175c67f1ff9080633f8fde83fb3b5c0fe82f727a608049e1910b1c1a4d4c751420180a637b42c7924e83fb3b5c89781fd06963f7c021936f1b6e4d4c72a41fd9dae3d5c2a785c12286521c29c8efe81d3014417f81fd01d21cc42c6859f0a620bdca0e8d352bed03a676b80511eb600d4029923f01d21ca484e93a32722136c0cd84631d4e481c42540e99dae) (q (ReplayFast.packedGroup 6 0x4eaa0a9c4c3283a11d42fc84a105ee064c9af8f7f12ca00840e784c308ea17e42508ba90396054c78982a11efa253c1e08a00853305b40378193012611d404e8dbb260a057c7bf82f7283a2ea42888f131f223df4b05834d053217bc4c78f8f097a344c315822d1f2e195420b861f276905b61e9816c855b44d4b1c416d82da3dc214ec0250ad61b320e5c04f0fce1ecc42d82ac82db1a3c0b68f70834b06946b6416d9cba024c23a809d00de05b40e58f8a82db1de40498475013a01bc7c586451e32010c07180a105ae05b405c8bad1f020a6c87f834d0c521ec2117d0e110ae439ca1283090b2a179c4578634845b1c047ca41cf832636ea0e5c0e30605049e6bd92b31b8901be0939127039e049c893809308ea01bc04e84c30326049c76b942d2756217c0e5868f16c6477466041cba85a064c2d98d7a824f024c23a806f013a3b5c0c98127039608b411786830cee137c14e941d0176358a14ec193045e0cec14e44df809e493c09187af28be215c2eb433b897e2fea14ecd0316a616a4b32422f999619dc25f8e1a823f00dc08f422d824e073e049847500de02742fc819309be1a3c345900318fe06d48fb829c8397049c049847500de027476b8053247e19dc38581cb1d5612ec75741cb832629443e287c70d0621343d986dd251a507435d4127812611d4037809d1dae064c26193ab285a21b442f884d251a35e45af85b3006e32f44c9811fab2206d404f406f80de449c3ac40fb8cfe3dca037c0fb067601bc726867122223abc25f8cdf084212ec755406f81f60cec0e58671032658f431c822d023e1a1c037411f9a0612fc7b1406f809e00cc34180b9012207d422f85ad2222212c42a884f21ba215c3da886f098a156ca2f94ab00de1e8408e8127023e09f411785e7116622d4450882f0ae2073c99c815f02d65844114447b9ac202ec5fb422d88262fec25f8b5283970cec338833b032603ecb1e8639006602e41918f5300a61a0c048845f2222212c87088570f424df48739425045e08b40e5847a8c7336bc33891111c3612fc6658421090f12ec70a40fb867618dc0fa845f090e1de495586831096213c870885710de1a1c33880fb2af258ec13f82ef1d52113c66e925d097e3aea243c63703ea117c243804f0d0618e4955884b10aa213c87088570f6a21bc343867101f6516c2629579023a156cb1d827f1d52113c66e84bf27b23ad231cc48700521a0c02781f5032619c475887b110b221b4a2d806f27fa52acabc838904fa18be083812b0fb622ac44093dc890f18dc0fa845f090e4aac341884b109e438442b886f0ce255e407d963b04fe337405d84bf170509fe9be90e7284a5044206827f021a074444287ee81f71384048851124d205b431d863901f5121e0c9963d1b0e121c0c98cc901762d82243c6710a220c8c0c98da50122117c88886831096438442b87cf26fa439ca12862f039609fc23dd0d31036179a19dc33b08f6121a23fd2092bf911ee19d804108f644d4a69902708fe44d43c2c1931b911db64258857295600a402788550f6a01bc13e945b27fa041c15a828f083e4f7a23dc3d306770cec7db42498e7a186c2628029009e440414d867f0d221ebc91d857110ae08bc116889d049211ea3b0c029009e117ca5884650ec2004411f8f7304c6048239ec0b90052199c21081cd2962034c8cb433b8e7a00a4027833b0ef24aac42a884f0f6a21bc03784c5052a15a406d8ea9276a0bdc73242998a220a623b0c7c510b22f9219dc73d00ce11840c984c308ea1db427a849f0ec213840b6833b14c206947c0476180ce11840c98dd30ec2383a3b6c06708c2130c3b692ab1096215442b87b5056a0fbcb2a476d80ce11840c98d7d0ec2363239ec19308ea1d6439e8be9283a424a39ec46109ea130c39e8037283a534c8138ea50676383a39ec461093e1cf44e1466780a6199a3b2ce19283a2daa06dc33b2c22036a3acc7591cda1db47b947598eb2064c3b28e9f1b0e4aac42795d71d411d660c9846109ea1e147db875902da0cec2708921034a19fc25d90288eb319fc0c987588f0b3edc261877911260cec06d855d0516111c8114779832637023b6c76711260cec06d85691fb6111c8014767832636da3b2c67f0976399a3b0c68f07dd1d6e0c98dc28eb312ec6e547558d222ff20c9d12f03251d4e014804f08be1084889863908c91d463448bb48e97014c91f86771e5e12ec7994749a5e2348a3a3c69118191c5e5d292f10d222ee21f7c09308ea02740c9838707de080425f8f9487df024c23a809d1efe59740c9871707de19fc3a343ef812611d404e81931efe59741f787479fb636dc19d8e5487df3dfcb2e83ef255621543da9101097e3cfc19d8e5287df0fbc8808da487df1ecc43783ee8e7b13845b04717acba3dfc5b08b7706762e9a1c3c3871a822d44693873d0f62213438b473da202340238bd2ab197d1b0625d842117810e1e0fa83871e262ea47b7834b0d823e521c3c38716c22e94955867f0842211236fc4bb17610e1e36f92ab10960a3c20f83868dbf36dc6d2867f0bfa135e09084c48327064c38b84d70dbe00fc9af873c8dbf1d1ca0e80bb0dbd1d1e89e8ed71d8e449c9d5886f0f661a0c790931517691d163418d488e2f1c5c7b8473f8d1e3dba0e0c68f1e4e4c545dd419389ae1a0c0c981c11f8d) (ReplayFast.packedGroup 6 0x24436c4205a1c2215c13f40918122081434784bb1e1e014c013910f05422b543d782b310ae13142749410840b02440318f4f034b1a3c5d240cfa51a3e4a048c0cf012208447ff80430caa018c0c681f5032612ec0d282051f8a3d5c354900c8423033c1088fbc819f024432a824d012219540fa8193019e3f9c6ed900907c64aac26295790ad21db2067c0910caa014c047819308be12ec12490051fc23cb46ea80290c36108426294b108ca033c3b0424d832609341248dc9059f3e4c0e78f20849b3e343ad8f1b039f014c047845f039d092603383ee8123018c0c681930122010c7a78249178a2f0c0d282048493018c0488f4f176a0846031818d1e9e010c0fa8193034a08147e287151ead081602185c11dfe11cc36983cb09ed059670c957901d312ec710409180c63d3c0538193070e2eba031c06301d20244124816480c70814074868300c507f68a28ed680c703a4048806302cb19c4733406388ea024c3658063228a03a404884bb1c963a1c88884211cc103a6167912703fa0b3c074809100c6064c0b28e65278a0bdc1248ed722560842124c4bf19ad0596167809100c6024c23a81650d95084610884df26b63a42108c6771b1d07f60fe8205a24e0b3a0fec475040a3b5c16780e9009e019c04880630326024c26181fd0bf208441248025249e048c26f935b0f623a4472980750ffa010c89682a10a06167c742834d0ba6003412742499af22ce46c74211840a11d404981fd1dae03a40488193042239446c68031054252e425d8eb28423081423a809303fa3b5c16780e90122018c0c982f709764b746bd80250246183c3458eb6840b0b3c048806302cb4f1473240cf89de033c3d7959a81d30b3c074941d01223a92074cb7701230b3c04880e9224e05920dfc0bb1a2d05960fa80f988ea024c34181fc81d303a4167806308ea3b5ca0d9145034e130c9138f8102d60932074ced701d2018c04886370326130cb2a9145197e12fc6dd8193244e069c93c8b611d621ec4acd8671023a1a1c0f28e3081d3018c76b81a7244e02440c991e3228a00845b080e91b8a15ec90f84bb2466136c4268671296237da074c7531b7502460488249060603a40b280b902c203e403383ed14a2199c3e3885b29c23f5c0a1c4bb1f9903e60b280e902860c0c12481f5098606fc07c85fb040a4d6c85e84bd1ae503e6124830301d205942fc8193098611d45da821109be136c2f884bb01f106fe0b080b914a24d4c33387c71802216ca7084bb181105963c280e982864aa40b280b902860bdca0e8303049207d403184c307a610c426991271632506c5db804f249e137c09187b101d206fa269d41d05ee0f4c26984df09af4d6c6a544d3a83a0bdc1e98b5088630bdca0e84bf097619342cf843109be153a218cb4f2c662d521e9c161017229449a986670f8e216ca70868b08620f4c5ee443189764b7460142ad8cee334a0b2c30302860bdc03181930d164b746e6414381223ffc0a18043060617e4124809100c642147ed8165055a10c469384bf07d110c605c847514a2199c3e3885b284a1bf426944178bf211d4a6d84c3172a2f1c1a685e1094a2bc20a1c4c3028659521e9c03307a5050e89a814287a729443e287c7109a216c8f5414384920244181819306fa3dbc0488303049200cc0a183d30cee3dea1e9c4bf097633ec69585a92be5050e528874b02861f121becdcf1b4e00d433b85a91bba57cc1bcc4bb1bad0cee5dd8b95006619dc2d48bc72be612ec5e0430384920b3c23a81f50126449c36542cf81223dc2124c0631dae451412442ad81221d9a14cc02906e9092676b809100c6130c12482991fb63dfcb2a4299a8364f1481342499dae09240b58063034e489c2618475049b127c48f42498326018c0488ed71b6e4f146e441ef8bf20b3c4a741cba26a3ef2048c091055a036623a80930d1e07f2048c68901224514031409181223a94347809101b219fc25f8e6681b3072c03181a7260e024406c81ef25e21a4467441ef811e013c22f8e591c8619fc0e7c61b09ad072e0318091244e2dda048c68f00c6451403181a7012205b69838fbc812358e4031809102da12fc33f8f9482db2b2416b9227097e3c645d6829b049a19fc2cf869102a74ab47ec409180c6069c0a980911a4219ec3a4409182a605b403181a7244e024433f8f22812302447ca84311751054e0b68063034e489c0a986910e91054e25d815317263c4c39e86f682a700c40488f8f02a62ea2048c053017202440fa83230a2e117c124871682db018c0d3819302da4c1c6e4416d81b2064c25f812681b3018c0d3819301b23344978869119a9054e14d933a81b3064c06c81278cfe372a06cc063244e064c25d80531b762d846d281270f864402037c06f2011018e0318fb680df44d47964063832605b4037825900de05b40318e5d01b23ef433880430326054c34191270086534c7c08f190e220d342978fba82a7372c34183791b8d03667de8683224e3c6433883df0ef2010ca698bad004a117c338914302be44ac16b81f50bfa13142ad81530d7a18ec7c0834d01b1054e012804f06461ec43e2885906f9036605c80750fca20ec06c927307c20474953406f80de3e2a031c16d00de018c9548e5880c705b417b912b02da449c288816d05ee01bc0c9829902a63b5c031856b03de)))) (q (q (ReplayFast.packedGroup 6 0x364a7881930d123dd47bb91e90d0e400c2bc939100d214f207cc4bb1ecd036607c8fff0006024491380d882431a3c36540f98006024491380f881db1a0c36540918006018c0cd869b012203b4074868f049a3f9c14c8bc481db1a0c048c00300c6066c34d809080d31b4c0349370812303a40c980ed02423ffc094867f181212ec0488c00825304a409d867f039e3da209dd06306963d1a094c655059d04866d98df516de376c87f834b02424f1a076c0e90d1259ac25d8ffb0842593c7ef40e98006445c031409197de3d6487f802505361ebc3d98ad510ae21bc200400d8d1e376a001c00d0396000a006c003224e1a0cb1e800300c6024c23a809d031a05b2001c003001a03b420980ed01d20244006800300c604a4b2e839082532d4c34193151ac61ec417b884d22564a346a140ed801a1bac074c00300c6024c23a809d2cba003468c40919ea600360018063001a024407481c10bf204a476b856b275621b4437884d0f664a3498a89c5169e507409d8a271a9203b46994129838217e40748091001a000c03181932cba06340949305027605145138683124a0f2c66841c181d20244006800300c6024c23a809d031a47dc094c063031a4c14b2e8193025235245ac8cd12556215442787b510de566c2629579023a156c2b481c08253018c0c6965d025244443388855109e1a1c3da886f098a55e42ad81c1023a566c2968b5a8383088411481d9089e35aa094c0632cba344a074c091001a000c0318193012611d40748ed7013a4eac436884d053a02ec12740e9acba063414e9305109e342443786712af2342c25d8d04812300340018063012203a40948f4f1dae4eac436884d251a1cfa094c0e900c604a4b2e8ed7275621b4437884d0f664a340e0412983ee03a6031819301d23d3c76b93ab10da213478992ab02510a7667f92ab197903a6031819301d2597476b93ab049f093c14e942d172d093e5af885f1b5509363478f308123018c0498475013a3d3c0484125897634aa048c063012611d404e965d001a000c0c9963d07de35242b6936319a101c631b9654801b000c0318071012204941268323001a3b5c9d5886f0f664c54127941d07d9093e031800d1dae4eac43787b3262a38da126c07104231a3c7b842098d1e349a0fbcb4b0cee07dc34786c483ef4c543d9868f10de55e46954125812201c4021800300c6049476b81f70412507405d8d088413064c9af8db3053a2e820fbc00300e2168c34786771e6504a63478da6824b597468492a901d31a3c67d40918d0601c6031809308ea0274006c18d2285000e0c9809308ea024476b809d0422000c006812900e203a4a0e8125086219dc82984df17f503a637086e51fc253dc8294071812611d4048809d0422000c76b800d0252014c0c9807101d212eca0e923f209a385426f8bf482531b7482840e98dca1a3c7f0407188ea024476b8093013a0844001800d041212ec7af400d814e018c0a3867700e20034094941d0d7d003603893ab10da21340298677247e00340fb928d208e12eca0e8bd680e34eac43590e110da213433b80a7032601c4074928d06fd03a67a4942d1b6901c69d5886d109a014c33b923f001a4a34380400da75621b44268053247e064c25d824d25563d12001c211012611d4048809d1dae018c0c9804301d20c0c1e98fc707c60c4ca0e82b702be10c4001867717f5000e018805326b62d9409182a120621ec41a680750ffa01c4001800d09b643dc12744319c362ce43b243e388ea0244049809d01d20f4c33b868f20150f4e07496bb01224bbc76b430381d2084404984750122027476b81931ec236bc1048f5f09763d8ca7b935b1e5a50745ce4209832636bc1088f61012611d4048809d1dae014c1ee868f0f8e3cb43d9941d249e2e72092c053247e19dc7af84bb1ec503a6108809308ea024404e8ed700a6018c0c982f9275648fc33b886b10ae5094a0885e3060607dc1048323062603a41e98125204e50745e843d39c5a50745b840e986260c8c23a8ed70126027418181f70cee064c0748125038712ec811412590d6438487381c3024a1b3ca4b4311902e0c42074c0e9283a12ec5b6420988ea024c04e867704120e1e3479000841311d4049809d0d1e1bf2092c86b02f243842b58209024a1662181c6770dee3c8a126cdb5097636c2108c09308ea0244341809c8123018c0c9818d01224c148a182110bf219dc0a286830606093436e83871c5a477c60483d312490e1e031818d01224c1410886830326450c181824d0dba17e40a284c308ea0e1c94685a9109e2724492886f094205941e9c13b07970614813438780c63d3c5d043038bf20514261847500ce12844e483031ec236cc7a3885f25561a2cabc876c8607014cb49910e8423018c0c68091260a08447e38063031a450c98281f5028e064c7c98e0f2556212c210841f040909360c69143260a411a108c21100c607d40a38303049a19c4031818d22864122181c21121050936338824c8423084432a81f500c6051c1268063056706348a18f8a849b44444258421040908467a980630caa07d40478147056609340c691431e810246048868304210ace0c98da4849b4aac30c8205109509263e2885904fd084604894cb049208447fc865503ea3cac2fe95790df9092634480908423018c7a78bac8123) (ReplayFast.packedGroup 6 0x4840b682df05ae000c20a840f0d220c9c87387c521c221344358477098a167c2918145067105b601a867f00f204ec2d18f5a828b3d94a4e8f38824300d433f8079024104ee16d81218fba46dc04984bf236e03d66aa84bb0aa9024e6ae84bd212a157484e40798cfe00d4049807901861cd439486911ed606e425f87dd1a19024e01a82db0f4a58ec00180350b3e030c39a9582806b000c0498c73012600d480080931e56048409d80f5012600b40b68ed7028a3ff20b6d663098a21b43dc93c91ff1051633881f51ffe17047fc814501922ef40a484d0828b17040fa81450cf6400c5de816d09a20b5c171949d1fb505b69ff87b71ff6107c25e8d26828b15749738dd28277024c33880f51ffe3ff42e081298cf64ab4801412181ea024c7fe92f70ce23ffa07ac0931fbd03b63e788570af9024e33f8fbf006b12fc01a40798d123d6201ac0351a2d01460ef93a6806b3eec01a8f8b25ee58ea01ac051006a01e47ef80ed005a03d40498bbc81eb0b5c93d8f788127024c8f040ed972a3cc421a82d724f501e603c802d27c60b9c5de80938f6e43849be885727fa46d42a686fc80f32e549178434806b014401a868900f23d0495c8bd480f3000c04992b900f22ed2049c6911eb20cdc7ae4051800601446394079a4f63bfc39a830080a3000c6418003006a1a24049807916821704956805080f31a240018053053643fc3d790e121f20c1c25d8ca30b823bfc2a492ad0e3e4cd48a082cb065900d67db80791ffa01e437e807900c600d47ef855d0a16014c04792f71e563ffc01693e301da03d43db87bd1ba639b48709561222a18ec1ee85292b5e3b5a076c55d0a1600ac0c193ff2522108c3db40799f7600d47c592f72c71018e0018c64806b00d45de8035175e018c01a80792af21b7a03cc86d0f724bf45c94063806a01e2028c691168900d6029865500c6008c01a815f23264d04941931d0f6e1eec13e90e110ae1ecc87c93fd00da1034195810d0712544a01ac063004600d432a80ed024240247f0900724f60b5c028412180a64ae47b08f431eae49ec16b92cd23c203e619592b081db008c02993cd1dae03a40769579098a156c2b4923320061ee47d88095040a061c3d78fdb00da111ca5040eda79a21b4435886f0bfa1ee487087b3284503a69e68ed70046014c04e80d9098a156c91987b91f624784102833110e90366436886f0f721ecc8f0833123b10276abc855d10d646d4870832721f1018e32a800308ea1b2c0fa8063189e31d42fe9579097631da031c0350006327423a86cb03ea195404e8f570006195423a86cb03ea0274628869100c50276029845f238a009c14d85fd0f621ebc56a957921c2215c10290f929564ff40e386bd0612165411785e70d3e59bc45940638006316462d8f1f24f500d601a80630d122ef203cc0031679018e0af805300c6008c8c98689263a1edc3dc868710ae15244369003282213143a784e880a3478476a91b50f720a4476b4035975a11d401a81f5013a4f3476a868905ce3cb201aced7006a018c011868900a23cb47228079185100d676b8655006a4efc76b80d900461a240288f2a81b3000c049868918ea1aa463b40938006314a01aced7006a0094031868901260146173805127c5024e79693ff00f31ee405540638006098201ac03500461a246d382e700f1014614991b4806b000c3448c16800701448938051098604848fb80d901da000c01a8063260a17ea031c035000604a423a8093024203643658ed70326137c33b885f055a519c25e8e22806b000c09484750126048406c86cb23ee3b5c0c9867717e219dc26f802906ea36d2001c12908ea024c09080d90d963b5c0768051000647dc0c984bf006a018c17994fb16b2137c6684063806a000c028812100c612fc07684411a3d00d6094800308ea024c09080d90d963b5c076805123ee014c91f803505e6140ca7d802101f20dd425d8c00806b11d4049812101b21b2c76b812900a648fc03184c300a2000c8fb80e90bf2128407681930882409c0a280f9006a0dd42d48b6f02ee2992094c12101da03640748051098604ec0948b1901460bdc83141298276064c001805101d20484076847501b23b5c04986cb23ee018c0948b4f09ae0ab209dc19300060144074812101da11d406c8ed701261b2c0318129097e1d1422082f729f504a602991f702520bcc28180150042055c0dd937d0f8e1ecca7d8bdb261637d2094c441208d0486001819b00c503b6049847501da0366028800301d2064c0318069a3c60054a0d926c80a3000c03194d10242036400180630336064c049847500a258ec98380692cba3b5c365837d0676137c9ad8fe880d303640348d0e80a3048406c800300c6066c0c98093098611d402191451dae04a431b930721de421402884eb1fb617e409e84a506d244b409d8177082e048c4ff413b9bba2d8c59c8da682530c3c00191450252048406c809308ea1b2c09d8bc5202a3cc40128aea827711d40018093228a03b2094c12101b2064c6ed86711bb9048606c80690ba90366001806303361a6c0348063012611d4090965d1a2d02463488d5e80d33dc434780690006018c0cd930708ea024c36592f10d223f02034c0691ffe01a4b24809100d212ec00192271dae4bbc7e640698d06000c04892271dae014c91f80630336)) (q (ReplayFast.packedGroup 6 0x434c40b889e819f3ef47df81bf048d025e0088097031200b49cf8ed70a2e130c067810305ae0b8c7c083e9031e3ec43dc886d0976131423e828a831f110c5d68e5d2b8a063c1a282c305620c641bd90df0cc5040e33b802d236a15740814125887e074204bcfb7012e049400881892bf200b47c082e3236a1a2c7e08461047b0944956421197e202ec6ae41f797a202ec69f418984220042092c011019f1a0c7de4097805a0044067868b024a06240fb928d10aa1f0404b81bf048e1084b5d41f7a08200b40fb81bf85ae0b8c0e341898cee3e549468855109e1f0443783a3098a156c7e485f90d660f9c1d04125802219dc067868f1fbe4a3442a87c107463f6c3598124819f58ec5e7802d00221a0c06781bf012d04960c4812483ef07dc2db40cf8f76213c067422d82fa094a110c4210b3e11da0efd3150f6621bc34587b10f723f2461486972af211f471890bf277e3b020e3d2dd2bf240aa0e0c55d236906263728fe0824b0494008416da01646c47f441258d1e05b425f868f1a523494946884f10de55e4092416d9a62402c7f484bd251a46e4807410b897a3f8a06fc0b902d6037a02cd0e110ae18549be40358ed62742008c063006a0c8c2618011025e00240858059009e04ac9fc945902da50840f1920f058a21342b781ff295e11dc349945b11861ebc43c8857219e52aa0b6c0350022002476b8323025e042c02c812b28b24fe40af816d03123d4c79b88a727f6110c2ad96a51c9506260c38f1a82db057c0978f59097e1acc97887212c1d04ae3db87bb10ae1ecc42794ab2442566ca57847704fa0e242c886c310c5042e01a8011001200bc04684c308be04ac8d881e302da013c67a8623241e1c1c9d284790f7221342b294af08ee4a2c2d7824102161eba0b6c12b006a130c0088009149607d405384bf0a8904ae0088ed700b204ac1d1801127f2057c01a8009025e05b47c084431f6e229c9fd855b2d4a39720b6c12f1f021acc7de414582be013c0178d892a0a13140ea855b04420474962412b8c46013c23c808d08be1edc3dd87b90f66213c43692212b3652bc23b829f047e041c14684cb0b5e427c0c44059806a00445258bac80233c647dd814502da3e2c008803517122eb401a8053002200b402c817d263a071409592f71f7904ae33881039f7e12ec7dc4059805a2e241268b89012e2fa43db92f721c2424c1ee85fe8023014c016808d006a0c8c22f8ed71f6e016416b82e705c607040e39579098a3e042b481db08861a4c11688c3052a0a7c11e87df06820c1c87384190f8a1ee400893ff020604aa0e0c2d705ce0b8c5d692f7058e1264b06902708860cfc18390e70f8a1ee49ff8e0e80b33b5c19181c1005a025c3db90e121ce0c1c12781df17de126402c96df026d093e01680970f6e438487383070ce21a1c5d6849900b25b7c855424d85ce2ebc97b8fc6845b4d049108171040a1eba0edc08d08be40d43dc80950a3a20ac32c865721ce463ca5541c78c0a17f20dfc0030b7d05b60a280351f1605b468b8fb7279a3b5c2d081bf05ae0b8c7c081c708860d7a0e3cf811f7a3efc2e0949d044506fe9e6804f005a023401a8323012e4b348da87b70f761f0414a829f052e15a42ae88570f6652ac9fe806d0bbe041c9ef865509a203b42f2865b0192143c286851b0a3213fc441888b1112219c41788e1069e0ffc37386c70b3e18940ed899b0b5626720b6cc451a2d05167dd81451dae00d40b682e7037e2e247c58fbd17464bdc44c41bf82da0b9c16b81bf0cc249ec7de41bf806a05140b682e7037e130c234822e82db051476b803502da06fc5c481df1f1506fe76b81bf097e350421593bd16a24e9466441bf9dae0c8c26181bf277a4bdc2a293a50b1106fe17f904882db00b476b80970f6e43840df816d09760f747dc416d805a025c3db90e126fa06ec1ee8b8902da11d40e38d7717e1071e11681c7039e04de09b90a6839f1a1c33890aa838f12648e1803d08da139491e85b50b8a0b1c2bc871d0e9a33b42ac844b087a4654a1941bf805a3b5c04b87b710ae073c0df81c7175a52ac8da85df0ade093418d866b1f821d3c7dc424d8976355a0e3c02d038d073e01680970f7221b40e7822d097a08beb5c8d5a845b426c338909c839f519c76b416d805a071c380816c838f3b2404b41939ae219ec6b741459f7600d4191802d028a064c0e78ba3038e07041718f80838f4bdc5d18899012e071c8da41cf832600d40a28323039e070416b94fb0a01073e01681cf03ef46d404b87b721c24df442b94110a9a107c11641dfa5ee2eb20e7c2e3175234f47c04193828a552401a8323005a025c8da81930382071e3db841f21c2215c9be94110a9a21120e0c053005a025c41092cd0f6e107c14f829721c2439c2ba937c832700d4163802d0006025c3db90e121ce0c1c7ce4059807a01620a2c035028a345c25f8f8b1746064c16b82e32c1e115c5cf4193897e00b48da8337097a3f0433d85632139051601a8d17028a12fc027808d2d92429c33d90a90b064904752819301da14547124193805a1edc3d783a300da476c813416da08e19c48244145897e0c8c1f680bb0e4903b622f80ec806b00d47b8413ba3623fe2090c0b90ccd00d601a806280f351643dd87b30f6e215ca2087a50d861a2413b9220806b19fc01a80790276) (q (ReplayFast.packedGroup 6 0x4b0ca6792db057a59ea05ec011057202f470641c388ea004400d865501f6058c178805900c608fc0ba81831dae070c33b904e847f11d4008801b0caa03ec0b180630cee292c6f942358cee006a07dc05900c637040c180fb0035016600d865500c6004423a867700b202ec0b18e0d005602543db841f1ab1088623a801102c6018c0018481081e3e420b1c2f101760ae401d85c31f32486413780650b8e45dc11a83410bee0c84312836f03d22e14378405980b2043e97b801b0cee0baa02cc01b00b2040e7b780778cfe006a02cc0632b4e19fc62b402d8b86527200dc02d1f7a004498c80110572018c261847500ee057c02c810f2b7a006c11f8ed702f6058c08182512035040e03186b301860aa4742401b8022043cade807700b20bc4031801b1bee040c0ba8ed680370044ade82f1057200ec03184c308ea1acc061872f2bfa006c135916d2985043e03b805902be004415c8063021e088440a86991b39088603b805900220bc4031822120a605f40818ed68443043c0af80110572018c2618475048e088411f8ed6848f018c5258011098611d4123410f80220bc4031810f1dae070c0e3d053030637da0e1c0110572018c525868b2b8a4ed4872410f82fa05d470d405980220bc415c80630006130c23a80592b7a53ec0e1823f1dae043c0bd82af0d16071a0e1c01105e253ecade806311d63b5c0bd8175038e1a2c6f340598022057c15c8063098611d44758ed702fa05ec0ba824d049e016440a8699242901660298475002223ac76b806309860164525923f0386091e178801d057223541ae8246849f11d4261801100c623ac76b817d02ea0934029923f090d09360af82f101760ae40338b911996205446a835d003a11ec123c5cd298a127437985a480ef004405d806300ee091cade824d049d0946ade82f105721ad2127c0631a9635bc061868b0e5235d2123c07700220bc40318247049b103c82442478176018c0088d4b1aca46c4525868b1dae35d422794c2847f04cc1d9407780c6004403b95bd05e24b7495e859f047e103c4758ed71f22014c031923f081e1a2c25d905a847f02ec031930d1a2501de0318077081e08fc02cc053002223ac76b923f048e018c1c7805300224eac91f82f910d606ec87088570866439ca1280bf060e016211fc077002223ac031840f00a63b5c11f8def07e2091e25d904c847f3b5c2b58063081e014c91f8ec5097637c203bc01111d63b5c05d8d190176018c8d88d12805b01dc0168fbc83df0eb427895e2805b07bc0168fbe83e33e240c38fc8805b004497b85cf005a4ab40f890030d163ff20f8c0110b9e4ab40f841178d2240aa016c11700c600b47ed823f0483061c7fc423f805a3fe400892a309b60aac37e402d822e4bdc016868f2122018c0c39024805b4bdc01641f18d1e1a447ea4099a2fa060cb39402d8022018c25d83a705ae026434787b9005a3f2a0f7c1f103dd08262e7838483e34bdc0f88208844305f40bd903084131a3c85141f1897e1184347842a822f0044048c2fb074d01de7c58fbd00ee045c2fc80630022170c0b6809103df17547bd409180c6030c39480910d2242aa048c06301861ca425f809083a305f40c181711dae37d49df8e8e80ef01dc7c54197830e060c0b890231cf2377a03bc4c32caa018c00881170bf2170c03b816d82921f7203bc011022e0b0403185f300ee402c698816d1dae4adcb048ddc80ef018c03b819705be3e220cbc093236d01de00885c30582018c17d8eef293a0b7490481971dae01dc6b292b719a501de16084c324ee12f409880770516161c8db8951065e26da0cbc06323621a4485b413b8276018a0b4c2df1f05045e7c58117032e05a47e88117032e1c6c0b4c0630d66030c39481690fba06e43488f76832f045cb1d8169032e34b425f9012832f018c0618729032e1a4425f8d70832f1a44862410f8976043a0b4c06301861ca40e44117822e1cfc7c84117822e3b5c0cb806302d2074420a868f09b642c434a92112b5a3ae20e8c063081e00448048695256e061c73a81df1bb505a6031840f002207440b4868f20161a5495b81871cee077c6ee41d180c6103c00881d1200e1a5495b81871ce637640efcfdb026658920e8c0630fba0b5c207841505be1a4419390e70f8a4384426886b08ee13142cf85230ca640bc39590b282d31a3c7b981690022018c20781871fb60bec95b84bb072652741108dd6837f108423b411780c606fc08b8f94837f065c0df8f9100a648fc34784bb1fc506fe03191b11f8a018c029923f23621a3c25d9004832f065c1c38fd2832f1bec25f8208822f46c47e4410f832e568405f84bf243a07c408b810f0226589412b933f26e219420c7c5d1009211cc2ce93b68313561424c801b0d6e022a092c6b92731040e00884c308ea00ec15c95fd233a530a05ec5e1017a27a430589f0819f0054a344097a8562162008c01100c501662ef90eb0c7e0572016c7c510b221b420140119e320044016868f012e4e6c98a82a10f5e1ecc870885710de52ac9fe80590a2e4f340b895791dae06240678ad521ce0434206812521a5033e3418fbd0be64ba41718f810cee077a02cc011012e0a8498a87af0f6621bc262868b25d211d426185f900ce129433b868f0d0607bc42b94ab21c200b40678b8900b22b548738571081a) (ReplayFast.packedGroup 6 0xc8c03b80fb0306057c05e93cd1dae008c02780510022000c097886f02161ecc26891d900da0b5c14a811d086e110cabb80af022904be0b8815f098a55e42ad819708864ee411281d51d15042e016807700c64f3476b832301f6061c05e804f00a20044001886d10de1ee43d991e123b20b5c14a810b0636475c21b40fb80c6008c027808d002208ec9cd91930f6e1eec3dc88570f6621b49fe94ab23b201b4abc827d0712041c15388031156220427f86a10a1a03b42f340bd80a23504008802d00ee018c9e68ed700a256f425f80fb02be061c05e8677038e05d480d40bd80c600b4028807700224f3476b95bd01f6060c0af80bd02ea37ca085c15f00ee01440318011038e203480d40fb80c64e6c822407780a216dc0164051805a018c0288bce80bf19dc25f90b480a300b402f80511a320044178832300c604bc038815f00ee3b5cade84bf01f613142ad8fc50cee1a2c85b844f276a089411481fb068903ee42f8fc480ef0c8c031812f00e2057c00893a5241e2134a57847709b6167c03b84c528ce15bc0f38273170a387203bc011047621bc42f87b3058a07fcacd407180c6004411d93f9273604aa02fc1df00a300b4031812f064601440d0805980c603ec046851d0a4615a42ae94af1096215442b80ed0f6a4ff4a5592212b360ad4083827d27bd014603192b7005a04bc00c8051030e017c02c8b6f0312409a02fc063030e4adc00c8b4703122d3202cc063005a014400c817116fa11d48d88ed70022130cade81d5097e12f4250805f0bea272c02c957900c60234008823b08be21b4435884d295e11dc361851f09ba1f3c03885e10c6101c60318187003207dc0c496a880b3018c0c392b70032408c0c48b6c80a3018c046845f27f21edcad387b910da131428c87cf261a1374361801900a22d4425f821080a3004411d86770c6100b602c904100b2018c0168077098601c402c904100c6058c8c987b910da13142ad804f0f761ecc8ec82950f6e215ca5585df27fa13f49cd8059279a55e42b48ed70216014482b84bb20c5042e33f810b1a49014600c8011098611d46a08dbf20aa4184028905e82c7016409dc01917a90166031845902760164016806302c605a47ed8d29030205ec0b78dd51dae4b1c737416980c6004411d868f02d201e20b1c063030e043c0d08fdb0662148c9109245295d04ee02c802d00c600647418be880b358f403193f90032004411d813b00b22fa209dc0fb00f700645d64059a73604ec0e1402dac7a016401681251f1a057c00c8063000605f40b88ed702c6008c0ba81d120ae01ec0e0417580c6004417d8393101a1ecc43791d30989058e5a792c716f504967c68063030636ea016c05902be00640318011098600bc0ba81892caa0bec1fe88550f6a2034092802d02c50626031802f02be006400891b102e2043c76b82d707fa215442787b510de2034abc8b7d277e2faa0bac05902be018c00884c30312595417d81df01ca194c39582010dc6375469481752a0a3b5c3f194cf1bca0eac13a42018402400c345900684031a3c34890b281cb013c03180110b3e170c23b884b10aa215c3e087b5056a478407291d883bf00645d7418989865954008806300324adc0878b61009e0b5c0d085230ad252bc42a81890f6a170ca4e91d90662400a0d0c063098a217c4534189809e018c425885510ae1ed415a91d906623762087d4410a4646da02cc01900b22f5403180112736411c7ef904505f61a442e1949d2095016600c84c308ea127c031801127f24c343dc859f10da131402c8ed7021e068448f410f8022018c00c93f9261a167c11d84c30312043cb2a82fb0ca61cac0b192e9038701e4095410f8032018c00892b701f6043c17d8b6e8313018c00c930d0b3e130c16b810f2caa194c395813b02c71d545df413b80c64fe43dd87b3002208ec027939b23b20cc40954125977e1a3c5fb410f80c64fe43dc886d098a4c342cf8019256e15a407d8b6f293a2dca07dc06327f21edc3dc886d0f76213c3d9930d2b4e02341464059898646c4907856f2caa0bf45fe401981f6004402c818900c6006402c812f1f15040e24c85c904a903ee7dd8683003101de0c3901680b33dc4344801980323ef200dccd10306358a00cc01900b2006c00895bd262e01da00dc01100b2006c32a86810022016415c8019003603ec98d85cf25460d7426d92db1dae018c33b8fc5254a08b207dc05900ef006c0e18076817b413c0c3901880ef02f400d405980ee004400c8059262e006c0328f6e80b3043c00c801b00b203ec00885c305820b74031867f04823f6a07dc20100220b04031840f0cfe04ec76b96091a4d016602c80190022018c03b8235200e05f40b881871dae077c7394059803619dc7c8867700c6103c9fc867f0f72401c696886d2af212f480640198036195400884c308ea016407d81630442049423a80110caa058c05d82b90076018c261810302ea541476b95fd003240cc260422188ea004400d865501f6058c02c84c30386049433b8df28387018c33b8a4a8207195433b822081f7016400d80fb00ee00442e7812881f7016400d8065020502f633b904480cb018c061867f0cf6197a02cc01b0caa004401d806308ea01640af80fb05720bc40b1849303864c6c2e792a30db6545c904806509ee02f40ba95051dae))))) (q (q (q (ReplayFast.packedGroup 6 0x36031807b0046000c046801108be4f3476b800d00f2014402c91e1005a4ffc7d88187098a55e40ed80650ad2147404986830c7a03d2049c09301d202f42e78c20817b42f49df8ebe812738b46ee8de91c62173c5c24079801a01ec03185170006004403c868901f6024c05e94cb0b6219c40f840bd801a01e403d80630d1203ec0498171279a3b5c34186711ade4b1c75d409380c601ec03c868901f6060c006808d197e372c25e862d0a42371203cc00300c60044049818700f202f406185b11f01030e061800300f200440318093030e3f6c1048ffe81870034b24800300f200440318093030e003433f8209205102f603c80630126061c0b8800d08ea01ec9e68ed70006006400884c31022409c9158d5b01ca0bb4221957d07ee02f438192c7076901e603180930306000c00880c301f201e46e440f980c6024c0c1800d08ea000c00c801109864e6406cce2d0cee389a061c0630126061c0c1800d000600440618ddd1bb63f6c2e782fb293a0daa061c0630126060c00681268127003403d80630a2e013c07d80d90cfe024c262400d80f6018c9e6808d08be1954006868901f605c4061805123c200b434184c52af218f428e80f590560922061c06300f6003434480fb030e05c40c193cd1dae030c07c8011001a01ec031868901f605c40c393cd1dae060c06180f505da110c1af8d1681f334449638e5681eb000c34480111fb61a0c7bb85e903de3952061c4bf197d003603d8063279a3b5c0018011001a014402c91e1005a061c262957900ca15a406180e92632050a074cfdb20060e4c7ff40c380c601ec0068051005a55e49ff851700060044061931902c9030e031807b00a247840328378801b01ec03193cd1dae000c008800d06464c6407d8187204e0bb4221835f1ab5003600680c90caa01ec031804f0006004406185f90bd203a40b8818700ee409c07a80d92af2050a07ac1ef1ce901de00880030b9201dc7c040e980f6018c9e68023009e464c07d87b70f76036442b87b32af24ff4a5591d900da09f4151862e8187003423a807b00c64f3476b8003003200442618811018605c46ad963501cb20449638e748187003423a84c3002200640018811003701ec031939b21410036031800d25ce145c25f80f4801b006c00680c30022000c2e4807b00c6145c027818701ca01dc6f140e59bb603640b240c380f6018c02780fb01b255e41dd401b80f6018c28b800300220c8c98c80fb097e006a006c47500f6018c00180190022130c0068697085900360088063000601ec00683a705ae4ba425f8cce801b003471340bd862e0d12057d39900f30bc493d4071817e0124176835d03de3d442de93ec80cb0cc419392210f86439a028c063009e004411d87b70f761ee487088570f66439ca5591d90656180c055402d80c64784011804f002208ec435886f21c21ecc873937d23b201b4192827b020a1034a0183890f4619dc18840039f16018c22c802d0006018c008823b00a20c8c03880650f62216490792212b360ad49fe94ab1dae0e2413e8009020e0a9c0a280bc80cb01440318065179d0146028802d015e018c008823b0f62216490792212b360ad49fe94ab020e0e2413e80791fb604ac1538b1b017b10e4405407980c621643d882b52442004411d833100f102be261965500cb018c42684770b3e1ee40a4945880a3014403180030d662f3a028c06300061accb1d402d827600640318051179e00b4032867f0ce22f12032cc090d122f1a016c063005a01445e7801900ca1f740578bc50c821b0423b40af80321d42032c06300a22f3c00c86830d1e2f12028c063005a103c0af80a70006006435980c30e520144004867700ca2f440c0816f16e20aa45be406580c6029c004801100324af425d859f0d1606fc60140518006018c06187290d6600b400c801100a21f7416b81b90d224a145e1405180320692016c02d2c7600641ac8062805b000c00c8011005a0144ade8bb280a3014400c8677176d014603180c30e52006400895bd097e2d743458b56805b000c00c802d00a201945e3405180c6030c39480190cfe1d1a016c00300322e9403180c30e52006434884bf16b9000e0018051005a4104057867f017902be03180af179e004411d90090d061f7405586410d3902f602980630d1e0a3c20a80d90fba11dc262833109de21d2057c0a700c602bc00480bd24425a4c14040bd80c6165c30486a6815f018c0728011015e03240a483fa815f02bc20780770aa102be347816c80ef0bec326402d80a2000c0318011279a00b402c815f02e202f403b80af05da03e4074880d0f5e1ecc2c790e110ae21bc83195790d0609fa07cc011017a02bc176807700c6000c028805902e2057c01693cd0caa03a440687af0f66438442b886f2af209fc25d868320ad03a6031800300a201640c1802d1b7502be001805100b2057c0168063015e3f7a05ec0630006014402c8183005a4f3476b8053032e1574abc932910d60f0c43740af8d1e19fc074407780c6000c028805902be00b49e68ed702ea049202cc063232603ec07c9340805b018c9e6840f0d2a043c01690e121ce016434186710c8206fc102405983420c9c02c405183be000c00c8bd500c6103c0c392b700322d840c48ba6805b018c425886b173252ba001c051208201446a08063005a) (ReplayFast.packedGroup 6 0x52a008c011003d03962e7864a813319d43468ff680fb1a440e4867b2025007e05784c0802344d40ee807d0022017432782f12bce0a2c2c3845302520ddc208801f04b60f1200fc03b0102007c1e24011815e077403e86f50c9e0bc489980990022003204cd66d1faa052c07286ab042a115492a80988023193c178807d03ba44cc1b880af063a1bd4b3685cf04ca099c88e8011094e2ac44bd89cb0cba4312008c14b027e0394355821d00220264084845480fb192c057864f00fa078c03382f1063a07d412e828b0b0e050c4bf89b712a204bc19441e3a236192a03ec64f00fa065e12e864a80fb193c17880af00fa065c0b5800d2006101c8464197847602bc31b81df032e1d743ab836f0d4a1bba0efd56d2545065e465819680fb193c17880af03ba08ec31b85cf04ca04a403e9365032f129c0cb40e5843603920eec2fb0c9d076e02b925e8297052c4f3876b13c500d601a89cc80d3063403441d58bf2169a0e8c70d1e1905a688d816882070b0408141c7889e0e0a0aac08f02a9070e10c808882bb161c0a9415b865625e2067c1e9019e06dc0ad815d041e38cc0e0c7830ee227020dbc1dd036e24720dfd2d321f60afc13641b9843e572411241a5939a18044e541a1807611fa0cbc9cf131e27444d886f90ed207e20c4c02f2b9d05f62e1864a82eb400c7ea868f1f6905b61aa904a8263059c80140578262015ca6290de82d705ac3be878113ed05ae4de8777137d05a646584fb04d9059e4b4832712fd0596465919f04d9058e0b1855f0ad23fca0b1d0050ac63fc2072c14b01c9054e4db877313cd024e22183f9083a1c14049414b8efe1dc44fc412f93c618344a840938886024a072c0e513c904ae09587810ee627e2092c125203d03e609780f88293059c4e4409981320c520a2cfe1030e31c204cc099183e0614655414382862cac3c08b0882871df43bd8777160d04fe4ac813f12ad04ee4e789cd0ec6274208bc117203d04be09783c128c904be4c583cd133d04ae4de876b138104a6094901e801b0034306860913d5031664b80c5207901f676f807d077e0f444c540c3a00e31e47f280c31a5904a608b8fda824f326c8448e07260640fa092c125192a061460d4125830e060470040659d32019464a404f809e325a08accb900124182087c4a712ca263c1eb83c1139e47e44d0410b9ba205ac735410789c23692082d1d50aba238a07dcad50376495207cc95f12c20ee44b140f580522e1a04ec04d00460272076c04d0a12182496640e9809643e2072c77713c503760c28c0a81b3013421340cd839a15749d840c78ade159483c402d805a3faa062d087211a33cc84540bd9d7a02f40b7902a818739cc806817129264fea05ecebd11a242ea057c4b7005a3e6a049d5dd1dd502461b486db0b96518a046c19124d9017e1c5819100be192a03dc191018901e6053800880ef159c103406d88de11ac00a853926e101960b98c2c80c70714222405f8e5e1c7c3b7937080a354140b78d84809f002481e402d80063ea200dc54b208d006697f927280231834487400d92a6181c4ab400388ea130c00880190006018c03d801b005a019402884e323c2003402f80c70b620ba47c1402d8006018c03d801b0d120044024823b009e017c2fc85c908e613940328051086a464c01682d705d2057c26286710d0e1904321855b00da0aec0a58f8125a216ec06e80772a0a372a03bc5c9009211cc27285e90e460eba036d0031eda1cb44f64065803619c41ef405fa2aa006a02cc6831f49013e0068fb68037003423a84c300220064001807b00c6006c028804f09c6478416b83a72125013e03d8063003601448c98023005a13143f68ed70ab6478416b815f00060044027805900ca172402f81812a0a409c3a196ab299e09d43f1406580060164027806300f6006c028802d098a156c8c98011009200642618475094a11bc23685bd09ca017c0c09505204e1c8cb55405f809e383a02cc00d1f8e013e03d8063003601448f082d700060e9c008401b8006006400884c308ea006c2718079003600340018011262e013c02f801100064c5c00686d4809f11d426180110032000c40893172546003403685e90d2213c41ce9096803701ec00880030092018c00d85c900ca01dc9d28ed70122016415d804f02be0604a8290270e860bb41ab94cf104a0dea027c07b00c601dc032804f011a464c76287b710ae356c85393fd097a03b42a3909a80b3019402c8ffe8123019403cc00d212501de032801100360164027807b00c6130c7168ddb19a22c640f1867b09a20aec71782d72769019600880030036172402c804f0032130c23a8065015e04a480040658022000c006805fa6323fe200dc04f00f6018c03280d9274a3b5c02f801b0302409c1c08077218219ec86140778cee1a2c863401b80ca006a02fc00d00be42c202cc04f00b2592400880030b92003433f869102a64252032c00300320194008404f809e1c3c036c01100064c642ea4065898635fa02fc05f1ac5013e02c80650e1e1a4400880030b920034031807b0046013c024808d08be49ec32582d700ee1c248f092cd0f7e1edc3dd8295066620f442b87b3295601b42ef862503d209c411587a100f2060406683e080f338249568e1280cb004400180910e1d016634780030032004426184750859)) (q (ReplayFast.packedGroup 6 0x44c098833d1e7902f698c815301f20134089802302860e8c17187b70f7646d487087b30ab63b5405481bb02ba451c0ad80bd0322597cb4c813a82bb36a40e8415ba28e56dc05e40f9832619dc3458d74817b4374026910f017a19ec07c4153804608f496e814585ae46d20a1caef1ead005e6518017025a329209fcd650cee358209dc7bb0f661edc870804d06c64c4209accaf0cee32aa098d2430c4d04be7e195751db1005e79a8ecd0b823bfc00b84eb09ca1c7c2f5412b80c623b2094cea51ab6383c86d909a8103020484d40d19ee23e2c08a807b01a219c409491c91f7904a695487e881a319c4632812900f604ac097848b01a212d478e92cf1f99034624580d1259e3ef2097c23b01a212d47dc40d18aba142c7de8ecd261e136c0978f1501a25262097c183030e36e2096c677194104a63388129025719dc7dd41299f7a049e2e08d14824b000c4004117897201ea08ac10f1f7d044e26180352055043e26180ae82170bdc9af80a3007e06d2084c50b23e503f60c681d9282e055a00ec35d003a43ac90e94c502260dea07dc7110b5a4dfc07d8853095258a207dd40b26fd03e67148ebb25c242e207bc4e112f903ae871937281cb02bc36c8fa881b3000c83540cf8a22142c74b40cd80063242062c58307cd030e16b82c8816b067405a40c1a9121edca1d40b5ab424874adc9624813b016c90d4099800641c2040c5651e0101f601180d880f7000c7cd4077824636f2032c0031919017e0018dbc80bb487409a4057807a571c8d5835080a305dca3d404facf22f8a024d59f091a559a022c1c52aea4cb403b40359f5219ec0578fbe805b49c48f04005869a0dcc3ff8004803f4384ad982328027341c44d84cc802317e4004400da26a0044009800d00763ed40ba80030582538c7d34011801a00ec05780110582538c2604011802602bc03e80991f5d00367e080af01ca007c01a804500221cbc38f8013001a012402b86b108e200b2024c0110026007c01a800d0b8602bc8bd812b009e06fa006c735008a1cbc38f80af22f601240758057226653040068ffc80931bb409540359f82004400f8735002602bc8bd80352d3254fc0a58537042a056cb2f80491f021a4433e8051193101267ed810b0cf6166c63e4035809200d40088013015e0c748bd812b009e017415f90fa809f02bc008917b002604ac2e1801f0e6a00b42dc805f0382054c29b90fb03e606e2024c0350b86004400f8735015e45ec0619699037e052c29b8f8102b623243b58973078e26ba01ac011003e1cd438f8013015e0c748bd80350092173c95181df0a7214cc0a59003009e45dc1b891330812063a027c05d04521e9c16940358022004c05780352006102c7da4035815e45ec05a80eb094e00d200fc013002202bc032807b05f6020400f88bf0981007e057809d015e45ec00f87090d921ce43818e35009e54fc057917b0d22058c0ae4081802201ec17d820d05ae01942e18013015e030404e917b0102052c095821b02b604943488fdb02520512040c31d22f61b2439c87032a7e06dc0e9842504ea0174040407b80ca004c057831d00f60042061c1bf025501ee2e180af22f6161c14581bf029604c2032c013015e00448bd807b00ca0b5c17d86490186077c2c3814b051627844f186071fa9030e057917b013a02d407596992266052c006821b042a556c061811700fa031205ac4850255019600980af002245ec04e814300c901ee00980af002201ec17d864901690306a4f92a2816b0c748bd809d028604ac36491850e7201743818081819e3f6a03dc013015e0c74008917b00f6077c2c3814b20060a2c0b3407b802602bc008917b00f6167c040801f01390206364816480f745ec05a807b01d6007c04040b584d20264093407b80f60206040900280f745ec032c1690255015e0d180f70182139c09680fc802756f4009404fa03e0194631804f1f563a6c948855f1f59013e011802f17a5004e178864d0022004c98c804f05e202bc02b80eb0212045425380b50c26069202bc011019a01ec39a9319009e40ac17880af027e045402b825f01f1015e17894c3263202bc1a084a703a9013e00882f101f603ac0878057025e013c2538148821f004407d80eb0876033439a82f100260424097901f02760e54087413b809e129c05a412f815e04ba07dc01105e202bc8bd813f025501ee39a871f00f6453a066c2f1074e04ec17880fb02d6033402bc2b900ae06820b5c0af02fa3ed2084c43b0892042207dc2f1298603360578fb5022a19dc65d90bf1aea42dc8328c0d02d600bc2ee80cd0c1238c407d8ec082fb167c08a867702d732ec85f90b7031241920a1c58701d6052a09dc011027602bc0a1415b92521dac496414381d645ec00f413b802202bc8bd82f1027604fe8c28ecb22b504ee14585870e8104be345867b196e002482f401182fa0042094c67b18fa402c679900e81cb1a4433e8fb2813b400c7da80818cfe32ec85f8d75216e0274606405d865a0d6c0ad401181ca04bc0088143079202bc02e813f2cda127409d405d825e04a4057966d00221bd4327805d02d605d202ec05d0076065c0408217043a14fa0b5c4a70275050e29d821b0a81015e21d805d00ae4742097c12f025205d209fcfa700063ed2097c1e302d504a6178864e82130ae40ed401f8b0e) (q (ReplayFast.packedGroup 6 0x3401a912f034e160c22781e520d20894059814107360d1a020ced70006127c09e8077121100d6006803f002e00a40208059006a000c25c805f018e131443687b9109a118c23284db0b3e01949fc9475239a05ecb038de10bda39ea02fc00300be323201ac4b91dae00d400180c5012500d626180af09720334261805908c23b5c09680af006a31bc3948583089e4bc40e386e90f36068c325853b0c3a13e41a386ad062e1d7a02fc72907ce156c2628365236d016663284c3015e0a141118fbe808301647de400d9a2e017c006803f002e013402082f727a601b491f8e0b009a48fc17b802902464d4ca4280610ab615bc2cf80831a6a01cc75b406d85ee4f4c9e28d9100da01cc0658d37109e156c166406da78a57e471d8efd02a23ba2020c05f001a00fc00b806d00820bbc897807a8083013491f93d300f60104a77808526a63a82042c04d018101ee026923f005201ec0918b6526a652143d8855b109a118c26d94951d6602f4727407b809a48fc71080bd1b6101b602f800d007e01b400b4073833653bc00a815726e206ec29f855b276101b603982f305de3b5c0148461034e44f4054806908ca37047c0807b0b5a01b484d407b9eaa0544725407395923b5a036c1511d49017e68b8017007e0034039806d05ee4f4c76b807b033602940ab81bb28ee048c25a805e80f739749a98dc080e7005c01f800d0e6601cc177806d0976429c77080bd1eb501ce00b803f001a1ccc036803f27a6005c25d802900e6118c26d8f031c22048c9a994852cfa3a9a039c84b10aa213c87087b510de23b498896951e0501b69e281a7243e15ec26d94b1109a01b425d822e80db00a4919400d807e005c261807318ca2f3c00480af001a01ec042806d19ee519c2b2886d236e1ee416b93f9023605ec39a8d3e810b130c05786771ad101ee26180af0052013407680f505ae23b42b981bb08c611942cf8d35010a48fc09595a10cee07446d1807b2651021626180af0cee1a2c85f400d89862f3c05780090bf2031407c800909862f3c0578299018a19dc0068f5a80e700fc00b84c318ca2f3c00480af050a17e407c8009179e0a1426180af005203b416b85730cee00a4232859f01da0b5c14c85f908c2130c2538f5b02d2052201fc0d3000601cc042801701a202dc25c8ed7285a02649af803f1b7902de00b8073010a034c06884bd2cba036400180cf01320bdc89e930502be3e7c00180290aba573ca04859f016e360a06cc4b90109034e2d0808481a312e406c4085821e0212060d23f1c1502f62d6911100c2212c42790e110de5a6a054c029109e21344378727246502167db8073002e02140548d5c816f131405e886c815302dc0548cef285a3322054c0a905ee02dc014803f29d60adc0af8ceb0ad64eac436884d08ca167c66e80bd911e14449c340b7a27a02a4982818d199219ec06d8cdc815319c46ad4085802e01cc7db8085016e02a4427886f27563b5a05bc01700e63edc04294eb1cba16cc76b4085810a00a47de82f7227a15cc054d2ab1b8102160148671010a3d6c177819f0ae64aac70840858ce216b488880611096213c08e868721c221bc47684c50376156c113844f1fb1020607984f480e7130c057811700e63efa03dc0d31d8901ce00b8c6500db19dc0044059962a005e7b88bad021e01ec25c801680a3048c6e04017802e03440288f8b01b201b40018d4f00060164885907080b3451476b80590006010c0d682b71f4501b6001867120e5016602f800326a63a4a028c01701a23e2c0288059010202a403680851ab501b6897804323c6140c6ad910b19de1c640368d6f19a634fc6858ce70b1a01ca054d3c31ab5020602191e3010202a409e9127015202f402180b72216030408281139b5a4d4c7254105804e465c0de8e5c8183048c6c38e0d0e7636b205bd1e30a4e030498887b100ea465c0dd8503204e04140cd8157016e37242e98f20820b52048cb40c1804e00946d940bd8086140c8f193c30916479c33290270a4e0da47078f5926a605dc1a687131d4902a602181ad11ee0adc08940818086478c0408f030086478c6d440818086478c3104059a5523f1a028c24500b2010c28191e30916479c33288f706d204f40fe86710086140c7c080811eb638440cd812300a102067538e1126a6357200bc10f1f16034400b80d900ca020400180a9024a41ca054c00320e6000c011867b20ea08f40a284568127130c01a90748103000c83980030ee9005e25c801700f501b633b8d58802f12d403d80d1002e345c6328fb71f7201b4338804d0d06428c47b8e1107e23c0a036c67100da1a1c1c090aa80db1a1c34190a3117e42ac227858300463e047ad80c1046e3a9c0c8813a802f005c03695f9026e57e4651811311ee0e0404085271c1e155c3fa8f0080db424c09382f5012601b4262409385ea130c2ad81050516110c395879f0f36545c049406d827e02f409a40179f6e005c0369027022617e445f88f70262156c04081430f6e43846ad804d02a604a4054844f27ae0644adb81bb09d61cdc381815882a7050c040855b004604ec0c881288287464c1d181811b6504c601191b5098a0b8c435886f2daa3422089d0a10cee429a05ec86f0f6621ac8708023158d01b698c80bd09164c3c76685c11dfe13ac272806d0e3e1ca41b4864d229e) (ReplayFast.packedGroup 6 0x48dc2849441213e0a8c11840db9c1e01546cd40d987e23ee206bc4ad00c9017e008805e81a71cd40d496a2816702cc11440d18046239c1528ca928790056058912709620052067c01b1215027e023956880db01b404f40cda8b21edc7888f1d2912390a062d2e506d21b6ca43403f8d7a1f149934033895a126c0194015895a507400a803e80b7029c01dc2f105725714a618343089210ec01d958d00b60c8201dc2b905e200ec06292de8197014c94340c78b5a4dfc17288ba818b0a24190405d83160172060c18b044902e622e808f0c5a02e2045c4ad00d2126ca9891791a7a0b1c045916909ea13240e1821d04260534088925302ae192426c952f01ce0e6205dc023171643f2037c06f24f63bfc22d82f524fd02762568497072e00f41ed96b50116573416381ed013902e6416937e80db00e4ae682c7093612b402d806d011102ce08e81bb015d017e2c0805f011902be011919680c706ecad08062813f0b1c24d84ad011213240368581048502362c08d1a808b12b4072403783221604b5193d721a21cbc27c86af258617645c6400d896202ba001c00d18ca000c0fa80b300ca01140cd80c100ca00dc78c8f71175a0144013407588520b6419a4037806e027a022c0b300ca000c0228f1900ea02340d580ad8ce63ef2046c07501620d2c05d407581623dc2022c06500ea01140d8941b1b8202340658bac811b2ef473680b902c2457c14384db015a3fea022c045018a2da46f1808d1ba5031606280c70197048c01340c7818a02ee1868655179202ec5be40c5977a39b47c087d1089901160fa813d095a00dc7c084af049607ac48280c516d237b46fd85251c16107c022884b1c26444471e8e0e818b048c0bb8b7d17be04845f540759c9636b45cd81bd26a2048c05c915f02c21f143e4828709b601d43f287f71eaa11440a78203015a0ee4b2640b3800607d432a8065095a126c8fb94d1006612bc0af824b03d6031418680b2818b44bc6e98ffb1fd6048473640c1a7a60384b2b921d0aee14fc1f58c30817710a4035c31d0175009e013804d053601aa01bc495006d02ee1db81f5037a24cc1d489788007000c68b912700ca44d42568083004253dc342907081670c74499400380063eec050c6791ee10236186829b24b610a416c881c81073ff433990a0804319b47ff40038106345ca0e81f505ee4f4c9548003095e027c0508021011a092c7dd87311759000e954941d03ea0bdc9e9813d094e000c484409fa83602c420d408d82262e6a041c3051f7900de01b84c880f715fc678406f892a2fca036d21b073e164a006c00d1f6d01a624d960c801b003476b4037ab8e14d48a14033816200dc16386ff2b99005624a8238801b00cc32a800d18ca069c0368581227a027c34d84ad095e4514564801500d24f149788f7f011a14f4b5186d30c92390427c86af00de089405d822880df0dc42fb910d0c4901a6257806900de349c3398d5a80df069c34d807b00de0d2c3398f5880df069c56482d7228a1a6c5cd8bd500de2fba03dc1a7095e01a456482d7228a1a6c7958f6f1ef201be31681190e125a8a034d145227a16040d3941b00d2030406b406da27a01bc0d3807b01064f1498380b300d9020e03d81a70d3602cc0419655228a01a4062858301810316049866f016d03060d3844f03ca089405dd06903e644fa041cac905ae069c34d9145243e46ec38486d3010613e435686af018102ce1a58076810702ec04180b30c5a0462060c1a70d36451490f91bb0da6176c2bd941b0e6e12d422781e5093e0894834913f03c20e7c463404fab6e4f5c39784f909aa0232001c003009d02f6001901e8177000c7fa40b780064202059c0031fb902a60018dfe814b000c72d40a380063eb204cc0031f5d024e0018fb4810b000c833408380063ca203bc0031e2d01be0018d52801b003424d80578b021322019c0571df6015c0328033193a4244256913d00de01dc5f08dfd1aa200947f6407781323fe2037d1270106128c03782f700ee576c3264083a55201ba019c05721220194041913d095a015c042809320d6015c0198099a9ee3462019c0571fc200cc3369008812750740374085a3ee057c32a913d095a3d3c25791ad010a012c2f08dfd1d2a35443349076810b567424b94db1395020e64e80579dae019463284ad00ad01ee0018baa80df19b4849406580063ea202fc7d70346239202bd14500bd00ce03284610c6e327403d8d291baa401c62b806f29c200cc02b407ba26a118427a8655283a128c03981b329b6576c03b8f0507b21784587407783660bdc32786d11efe5ad439c4073800641ea032cc6508c20194036805f1dc901b60018fee80cb507417b93c50946028c0308633099101860018ef880af21642d4805680bf160491384a30991015e4268466807f125c02b400d8006324c9138ef88007130c072800d0176345c08a8531007e19dc0538009000500fe33f8f71001a09e401f4059837a4c7201fc03f1f7900760ca801c8093073494a404185ca13840c280fa807f043cb6440039f16043c0018f9b00920032012c2a5004a098a01ad475037a03aa006cbad001a130c05786d6802f144c260400d9ee2005c23084c3007e003401a912f097201649e2804080b3003402c8fbd097e073a02cc4c3002e00fc0068035097244bc2308041007e)))) (q (q (ReplayFast.packedGroup 6 0x3ee40798011002e01940168023009a00140098f8b2302466401490a120e257bc87e85e1003d00a627682e905ce3e040d78f191566047405781cd1cb9004e0088f8b01e6005c0168023009a004c0148fbd06ce0ba47c080711ee100a679d8fbc802f03cc008802d0caa029c00b8f8b013e4c3c2604017802e00447c5401f81d621740e287b50f9a4caa00bc0f3002e01942568f191f762ce47cd4017805a011c011804d262e4b3c00f80a300e6005c2528427017e494402e8060803f4b3c07993191f76008c00f84050051007e0788f70802300140088dc08027008c00f40118022008c079801324b60c343e280ff0f72213416b82db27f2057ca8f83fd1e31004e7b880119f7200440118013003f3edc95f8e5c802f008c03992bf0149004e0098017002203cc05f8fb70a1611740268655014e00f47c0818727f2007c3db403dab2e0bd4ae291831e49004e0088012802f005c02a8fbc802f00447dc80139dae01f47db40119f7200146e080f300220c3407f82db004601341b38323002639747de951f014e3c6469b80650b0202d2009d25b0f8a0c3407f884d004601341b38323006a3b5c7de82d70046547c39a96050b3e119c26d969728aa156c2c080130125004600b81bb039a071400880632b42015c052401188c2001405380a91ba600446cd4017802e00b60028dc0802f54ac01680171f0200b416b88ed0f8a36545e78f70802f057c0798655014e0edc171816f02f63b5c01e80a5002e01da01ec03d00af118405380111cd900f62c080bf25f100269e480090f6d001606b8004804b3dc42178fb8800b00940028ed6804b019400280c9004a0384a4880570096014c1a9906d17be071401e91cb126d015e07080d8801321848708008804b3e2c01280571fd6015c012805307e203847ba4057a39a1edc42b800d00ca3e6c02983f100f247bc033402581e647343db90e1220a3e6a004c5610a1607140848553271d00160328005001a009400496b51f6e060c9ff87bd222a015c855861700cf12bc84e4057800a0024015d6b50cde3f02002c0251f6e12bc7dc800527fe1edc87088dd060e142c3de9115001200acb5a80571f7a3c947c084c901ba156c0b6402b801a00aa02bc00527fe1edc87088dd060e1ef488a8857004a002406496b509623ef47928f81095a037403790ab214a57bc83a402b9ee2496c7df40258b021324004c00900ce008624a8fba801300142638021004a0344004808680430084002807b00fe00340158ff92002060c02b407f89620084004807f0c220084824407f8962020c2448fbf00fe0012041c00502be0604044407b8bf20014041815f2a0a060403d80899f02110c059407ba7ae56dc7ed800d0e8601ec18f90032ada052a041c0830962001401580950f7212bc919909d0322436c7534083800a019c244807f82723e6a033c0211f15015e04a87b710ae57bc7ef802989123faa010c009000a00345e780670b0200a402b80211ef5015e06a800480532f3c006805700fe123c80090a7005241ca03fc00d2145015e0338bcf00ae0c340418bcf091e3ffc7f588a3248e02aa033cbcf256e003484a8057061a3fe2008c0110119002600484b11f7d00260028009091212540338005009a3eec03f8f9b167202ec1788f1880ff1f1c3d9885b221e57bc98c8f4a80af00ac46e84190f8a1ee442684cf27f1002605380570bf201fc0048f8a80ff00147c592b71ee20c347db80ff01a6547a033cfbb004a3dc202bc00500ce02343518f8a800b00140328bad012e03cc03296b500ae19d47e0405780ca2eb42648581000a015c00680f3095e01fc7dd92f701163f7a03fc4ad2d6a003403f92f70cfa412a03fd4f50cfa412c852959d29b6069202bc06501e63ef40028bad0c5a00ac04780890132015c04e84ad0ce601fc7fc8feb2ac2060c28580530f6e026c9bd82d7245e040c041409d8ce63f7a04cc49b0cda020a044c089012f125c7c540899f161954b5a80c900ae0274ab5866f2da5021e25890a680ff12bc7fd4045812e47ba002cbad01e60014072804500fe45e47b886730cfa42a203fc04501ca020c33c8fff00fe12b47f5407f81965142022cf71008a0c34027c461019213d400680a7063a03dc7db404581ca118406480450b025b2c06984af009e541403f8feb20da4bd4749407faa0a014c01b8ffd1ff639b48f7934f25c100de76d9104800b03cc064805501120a5416382b9006e02dc04c8077000a02f4043803701120b1c04c82b900ee16a49818072806f022415c82c70186124403f8a4b006e12bc00680f52b16033416b8585089e5ba488c93e881eb41ac4028f52819b4aac425885729c20332061c089058e0034b5a8bcf095e12b4264805705aa156c07a90992122142c0c180c322e903d649a80cd0d4e5382066c67520e9022602a8065019a3ef404496b508c2003405384af0992015c045821d22460d1c0ea8008819b0194006849b179e292c02d8037019a13cc7c040cd8302082c241917e806f11840068bcf00b612bc52580c9010e00dc7c095050416120c06640058b520b8c00240f3801a3efa076c19923ed03ae029930881cf41b497d8e92816702cc11240d5854a03549a084db27ae5412070c4af00c900a601494a90f761ecc3db885721c20b84026808f0a0a4df4a08830b0612043422e82e12576) (ReplayFast.packedGroup 5 0x160078ed7000a005c7c0902d01c63f7a00bced7000a08ec316800f00ca44f431b8517011e0edc3888017003a136c27a845b228603141ea815f003e12ac28880218a1612bc750401f88be24041a684ad1bf50076316800f00ca3b5c89e8013003a05cc00f8ded095a40e4257845f0092410a00fc0212b8d00767438ea300331254ae340178566003a002c62d001e44f404780171f021c440208005018e142c288810101fa382a00bc00f205a3dc2009c0130cda03ca009c0f3003a3ef4029800f002e004c89e8dc1008a3e2a009c01700a6003c0328ef1008a366ca7b8012802f003c95480a0802744f40588ee4801f0004632400b839a006406f40098a161174316800e800b11743fd8004800f001c0058009000f1444316803f02aa001c3f583f48023488c084888c801f4d6487a4009801e0f3a002c2e52d5d00060328001095e0042000c0f300ca00b400b8001000a0e5c24b91ed095e136cb5a94d51cba3edc7dc8fc102e214440e6855f0a564da40094005800a3e2a000c0051f1600b41cb91ed095e136c76b8fb700023ee2002c02f0012051c0328005263e035c25780e6800b3b5c00b8005179e01941b6801f0caa005c053803b1f363eec4028f18800b007c0328655002e00140538e0d01b612b401d8dfb100a36b200fc01700ca002432a800500da370400b8147007201a4ae6950d00963b5c0178058801301940178655002e007c012806d095e3edc0048fb8804b007402980290f6e215c0124029803a014c01490e7060e005ca2c82d71f760d0c94482b91e3100a63e3885b004b47bc7dd401f800a370400e8ed700a6195400b8069179e016c00f8e4b25123a8a00fc46124aa075cad680bf002e1954053805f225238d401e83b0803b035c7cd401780ca3dc40068fbf003e005c00e8f1905b64bf428387b721c23e6c25a8024803b005c01684ad003e00d472e8f9b0a0e0b5c00e951e802f007c016802f1dae0db400b8f9b1e3200dc882850702be1f1416b951f109a0ff200bc02d02660db418692fd002e1edc24d90e101d25652011c0f3015a3dc200fc0f31ee201940568f8b095a0ef497b8f19002f4bf433c87b701de41ba009c50b2b6100465d680f3002200b400b8013003e00a401180a32136460433690988047008c026800523c220843db87bb21c21ecc99183e5287900a6026904323c21edc87088ed256606ecad08e86803f00447c58013002e03cc0168fbd004601341b391e10f6e438447681bb1f724acc991801f00523a7c92a812e805318b4047866f2ac241d40428feb1d263bdc2c2844f0181007e8f087b721c201347dc932300ca3b5c244802a8027)) (q (ReplayFast.packedGroup 4 0x2c48c8f81002200545ea899116d10056032800f016200140288005009a002c032800f01620bdc48c8011260a057c0fa941d027a4cbc483834d095e382a008d4cd06c20e341a440098026002c00281f5001e019428b801900223d647ff80b11232383c0048f81069a00542a1813d1206241c0628081019d00560058f590caa00140fa800f00ca145c2568015006641c48238805214100467b8862d000a003c48c8f8101c200447dc40198026002c00281f5001e019428b8e4b1cda3a9405882591d0e040401080b8802702b418683230caa002c0078517014e004c00c8e5d063a2eb407694eb1f023704027834d1f1602444ba401980260c34002800f24b6009c14d87cb0246207c03a80179b8206ac7c040139e32002e0079135001e449c011400982fe05e46f140059dae00140078065227a002400980430c8e038cab584952492383c8138f59095e571c752834d0062426c26d800a802700140798fbd001e019489e91351efe12bc0098e5d1f023c646e08f8b1f7200c41a684e10015004e0078f7f0caa44f4053818d260a0c747b88f811b820c340c289168013004c7dd400581e619cc316800f00ca3b5c89e8013011e001400b8f810e223dc48938f571b5a12b40c28f4b095e117c7aa850b001212ac7a084db0031005e81694e91e55) (q (ReplayFast.packedGroup 3 0x240a380110162001c8fb83a50369001e0048005000e002c28b800f0012051c00281f50022019405882591c1e006c8af8bee8017145c0078009028e00140fa801100ca02c432a800b014e042c08f930505ee11f4326864f07e60d141a48e4705060b4430f84af0b161322008cf71000a00442148009061a051c32a80a700d500460078005001214440de93730f8a1f949378017001200140038fbc8013004c7b88009001600140fa800f00ca145c058941d255204f427a8015002236b45cd8f410246041c48540158a2e13d400281f5027a361c5be8e870246040448540118012003c03280b10a2e4aa427a941d05ee) (ReplayFast.packedGroup 2 0xca12cc68b80051f6e03cc0038f71001e00340028001014e449c0018fbe800f19cc00480070476001400080a7000603ca004c0051f6d001e00381cb001d001e0028001014e3d4c001800d1eb500160068fbf000a07d400780650a2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34969 : (runProg 6 (evenMask 217) (s34969,get4 s34969 0) p34969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h72 h85 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have good : Claims4 f s34969 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R (R Z7671 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z796,(R Z4981 u36 36),Z796,Z796⟩,⟨(R u27 Z1554 27),Z6875,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u56 Z2652 56),Z7266,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R Z188 u72 72),Z3716,(R (R Z7800 u44 44) u108 108),(R Z188 u72 72)⟩,⟨(R u91 Z964 91),Z5176,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1801,Z6988,Z1801,Z1801⟩,⟨(R u56 Z2870 56),Z7349,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z512,Z4463,Z512,Z512⟩,⟨(R Z1142 u85 85),Z5705,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7088 u44 44) u108 108),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u121 Z3132 121),(R (R Z7471 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z688,(R (R Z4820 u8 8) u72 72),Z688,Z688⟩,⟨(R u27 Z1396 27),Z6776,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2476,Z7178,Z2476,Z2476⟩,⟨(R u56 Z3282 56),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨Z35,Z3564,(R (R Z7712 u44 44) u108 108),Z35⟩,⟨(R Z825 u72 72),Z5086,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1597 91),Z6917,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2693,Z7284,Z2693,Z2693⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3762,(R (R Z7827 u44 44) u108 108),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1005,Z5312,Z1005,Z1005⟩,⟨Z1867,(R (R Z7018 u44 44) u108 108),Z1867,Z1867⟩,⟨(R u57 Z2926 57),(R (R Z7378 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z570,(R (R Z4759 u8 8) u72 72),Z570,Z570⟩,⟨(R Z1200 u85 85),Z5808,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2341,(R (R Z7105 u21 21) u85 85),Z2341,Z2341⟩,⟨Z3193,(R (R Z7498 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z709,(R (R (R Z4839 u8 8) u36 36) u72 72),Z709,Z709⟩,⟨Z1457,Z6803,Z1457,Z1457⟩,⟨Z2547,Z7199,Z2547,Z2547⟩,⟨Z3317,(R (R Z7601 u21 21) u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,(R (R Z7748 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z890,Z5106,Z890,Z890⟩,⟨Z1643,Z6936,Z1643,Z1643⟩,⟨(R u56 Z2766 56),Z7304,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3826,Z7849,(R u65 Z441 65)⟩,⟨Z1031,Z5410,Z1031,Z1031⟩,⟨(R u103 Z2009 103),Z7041,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 Z2953 57),Z7397,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4782 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1249 u120 120),Z6728,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R Z2380 u102 102) u109 109),(R (R Z7130 u44 44) u108 108),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3211,(R (R Z7524 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z729,(R (R Z4858 u8 8) u72 72),Z729,Z729⟩,⟨Z1505,Z6824,Z1505,Z1505⟩,⟨Z2579,(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),Z2579,Z2579⟩,⟨Z3380,(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,Z7765,(R u65 Z129 65)⟩,⟨Z925,(R Z5148 u36 36),Z925,Z925⟩,⟨Z1712,(R (R Z6961 u21 21) u85 85),Z1712,Z1712⟩,⟨Z2819,(R (R Z7327 u21 21) u85 85),Z2819,Z2819⟩⟩,⟨⟨Z485,Z3863,Z485,Z485⟩,⟨Z1111,Z5508,Z1111,Z1111⟩,⟨Z2135,Z7063,Z2135,Z2135⟩,⟨(R Z3074 u59 59),(R (R Z7421 u21 21) u85 85),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z672,(R (R Z4801 u8 8) u72 72),Z672,Z672⟩,⟨(R Z1354 u89 89),(R (R Z6751 u21 21) u85 85),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2439,Z7159,Z2439,Z2439⟩,⟨Z3264,Z7554,Z3264,Z3264⟩⟩,⟨⟨Z760,(R (R Z4883 u8 8) u72 72),Z760,Z760⟩,⟨Z1526,Z6850,Z1526,Z1526⟩,⟨Z2600,Z7239,Z2600,Z2600⟩,⟨Z3437,Z7646,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3512,Z7675,(R u1 Z10 1)⟩,⟨(R Z803 u8 8),Z5065,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1565 27),Z6881,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u56 Z2660 56),(R (R Z7272 u44 44) u108 108),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R Z192 u72 72),Z3722,Z7807,(R Z192 u72 72)⟩,⟨(R u91 Z973 91),Z5181,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1845,Z6999,Z1845,Z1845⟩,⟨(R u56 Z2875 56),Z7356,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u27 Z524 27),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1154,Z5736,Z1154,Z1154⟩,⟨(R Z2222 u123 123),Z7092,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z3158,Z7481,Z3158,Z3158⟩⟩,⟨⟨Z694,(R (R Z4825 u8 8) u72 72),Z694,Z694⟩,⟨(R u27 Z1402 27),Z6785,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2483 u108 108),Z7182,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3294,(R (R Z7586 u21 21) u85 85),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R (R Z7716 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R Z829 u72 72),Z5090,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1620,Z6921,Z1620,Z1620⟩,⟨(R Z2698 u120 120),Z7288,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3780,(R (R Z7831 u44 44) u108 108),(R (R Z322 u8 8) u39 39)⟩,⟨Z1014,Z5354,Z1014,Z1014⟩,⟨(R u37 Z1885 37),Z7022,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2933 121),(R (R Z7382 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z582,(R (R Z4765 u8 8) u72 72),Z582,Z582⟩,⟨Z1206,Z5841,Z1206,Z1206⟩,⟨(R Z2350 u38 38),Z7112,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3198,Z7504,Z3198,Z3198⟩⟩,⟨⟨Z713,(R (R Z4844 u8 8) u72 72),Z713,Z713⟩,⟨(R (R Z1473 u21 21) u25 25),(R (R Z6808 u21 21) u85 85),(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨Z2557,Z7204,Z2557,Z2557⟩,⟨Z3337,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R (R Z7752 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z904,Z5113,Z904,Z904⟩,⟨Z1649,Z6943,Z1649,Z1649⟩,⟨Z2797,Z7310,Z2797,Z2797⟩⟩,⟨⟨Z459,Z3832,Z459,Z459⟩,⟨Z1035,Z5432,Z1035,Z1035⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R Z7046 u44 44) u108 108),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨(R u121 Z2973 121),Z7405,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z619,(R (R Z4786 u8 8) u72 72),Z619,Z619⟩,⟨(R (R Z1253 u72 72) u120 120),Z6734,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2386,Z7134,Z2386,Z2386⟩,⟨(R Z3236 u59 59),Z7529,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z737,(R (R (R Z4862 u8 8) u36 36) u72 72),Z737,Z737⟩,⟨Z1509,(R (R Z6832 u44 44) u108 108),Z1509,Z1509⟩,⟨Z2583,(R (R Z7224 u21 21) u85 85),Z2583,Z2583⟩,⟨Z3386,(R (R Z7621 u21 21) u85 85),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z149,Z3670,Z7774,Z149⟩,⟨Z929,(R Z5154 u36 36),Z929,Z929⟩,⟨Z1752,(R (R Z6967 u21 21) u85 85),Z1752,Z1752⟩,⟨(R u103 Z2852 103),(R (R Z7331 u21 21) u85 85),(R u103 Z2852 103),(R u103 Z2852 103)⟩⟩,⟨⟨Z496,Z3873,Z496,Z496⟩,⟨Z1115,Z5586,Z1115,Z1115⟩,⟨Z2152,Z7067,Z2152,Z2152⟩,⟨Z3089,(R (R Z7437 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z676,(R (R Z4806 u8 8) u72 72),Z676,Z676⟩,⟨(R Z1358 u89 89),(R (R Z6757 u44 44) u108 108),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2449,Z7165,Z2449,Z2449⟩,⟨Z3268,Z7564,Z3268,Z3268⟩⟩,⟨⟨Z771,(R (R Z4889 u8 8) u72 72),Z771,Z771⟩,⟨Z1533,(R (R Z6863 u44 44) u108 108),Z1533,Z1533⟩,⟨Z2621,Z7246,Z2621,Z2621⟩,⟨Z3446,Z7650,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,Z7682,(R u1 Z18 1)⟩,⟨Z809,Z5072,Z809,Z809⟩,⟨(R u91 Z1580 91),Z6897,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2676,(R (R Z7276 u44 44) u108 108),Z2676,Z2676⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3745,(R (R Z7819 u44 44) u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z982 91),Z5190,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1851,Z7007,Z1851,Z1851⟩,⟨(R u56 Z2879 56),Z7360,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4751 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1170 u21 21),(R Z5758 u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z2285 37),(R (R Z7096 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3178,(R (R Z7490 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨Z701,(R (R Z4829 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1423 91),Z6792,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u57 Z2490 57),(R (R Z7189 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3303,(R (R Z7593 u21 21) u85 85),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,Z7721,(R u1 Z43 1)⟩,⟨(R (R Z852 u21 21) u25 25),Z5095,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨Z1631,Z6926,Z1631,Z1631⟩,⟨(R u37 Z2712 37),Z7292,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z343,Z3789,Z7837,Z343⟩,⟨Z1021,(R Z5377 u36 36),Z1021,Z1021⟩,⟨(R u103 (R u101 Z1987 101) 103),Z7027,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7387,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z596,(R (R Z4769 u8 8) u72 72),Z596,Z596⟩,⟨(R u56 Z1214 56),Z5856,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2355 u38 38),Z7116,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3202,Z7509,Z3202,Z3202⟩⟩,⟨⟨Z717,(R (R (R Z4849 u8 8) u36 36) u72 72),Z717,Z717⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z6813 u21 21) u85 85),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2563,Z7210,Z2563,Z2563⟩,⟨Z3352,(R (R Z7609 u21 21) u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3637,Z7756,(R u1 Z99 1)⟩,⟨Z908,Z5127,Z908,Z908⟩,⟨Z1653,Z6949,Z1653,Z1653⟩,⟨(R (R Z2804 u102 102) u117 117),Z7317,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩⟩,⟨⟨Z466,Z3840,Z466,Z466⟩,⟨Z1039,(R Z5464 u36 36),Z1039,Z1039⟩,⟨(R u57 Z2076 57),Z7050,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2977 121),(R (R Z7412 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z640,(R (R Z4792 u8 8) u72 72),Z640,Z640⟩,⟨(R Z1329 u25 25),(R (R Z6741 u44 44) u108 108),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2401,Z7139,Z2401,Z2401⟩,⟨Z3246,Z7542,Z3246,Z3246⟩⟩,⟨⟨Z747,(R (R (R Z4867 u8 8) u36 36) u72 72),Z747,Z747⟩,⟨Z1513,Z6837,Z1513,Z1513⟩,⟨Z2587,Z7230,Z2587,Z2587⟩,⟨Z3412,(R (R Z7627 u21 21) u85 85),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3692,(R (R Z7779 u44 44) u108 108),(R Z165 u36 36)⟩,⟨Z933,Z5159,Z933,Z933⟩,⟨(R Z1762 u97 97),Z6972,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u56 Z2862 56),Z7338,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z501,Z3877,Z501,Z501⟩,⟨Z1134,(R Z5612 u36 36),Z1134,Z1134⟩,⟨Z2163,Z7076,Z2163,Z2163⟩,⟨(R (R Z3101 u108 108) u123 123),(R (R Z7446 u44 44) u108 108),(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z680,(R (R Z4811 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1380 91),Z6762,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2458 u44 44),Z7169,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R u56 Z3272 56),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z775,(R (R Z4895 u8 8) u72 72),Z775,Z775⟩,⟨Z1539,(R (R Z6867 u44 44) u108 108),Z1539,Z1539⟩,⟨(R Z2642 u123 123),Z7252,(R Z2642 u123 123),(R Z2642 u123 123)⟩,⟨Z3465,Z7661,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,Z7693,(R u65 Z25 65)⟩,⟨Z816,Z5079,Z816,Z816⟩,⟨(R u91 Z1590 91),Z6906,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2683,Z7280,Z2683,Z2683⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3756,(R (R Z7823 u44 44) u108 108),(R (R Z271 u8 8) u38 38)⟩,⟨Z995,Z5233,Z995,Z995⟩,⟨Z1860,Z7014,Z1860,Z1860⟩,⟨(R u57 Z2915 57),Z7371,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4755 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1183,(R Z5776 u36 36),Z1183,Z1183⟩,⟨Z2330,(R (R Z7101 u21 21) u85 85),Z2330,Z2330⟩,⟨Z3184,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),Z3184,Z3184⟩⟩,⟨⟨Z705,(R (R Z4835 u8 8) u72 72),Z705,Z705⟩,⟨(R u91 Z1427 91),Z6798,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2523 121),Z7194,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3312 u120 120),(R (R Z7597 u21 21) u85 85),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3598,(R (R Z7734 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R (R Z878 u85 85) u89 89),Z5100,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1636,Z6932,Z1636,Z1636⟩,⟨(R u56 Z2754 56),Z7297,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨(R u1 Z411 1),Z3811,Z7844,(R u1 Z411 1)⟩,⟨Z1027,Z5389,Z1027,Z1027⟩,⟨(R u103 (R u101 Z1997 101) 103),Z7033,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨(R u57 Z2949 57),Z7392,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z608,(R (R Z4775 u8 8) u72 72),Z608,Z608⟩,⟨Z1229,Z5872,Z1229,Z1229⟩,⟨Z2374,Z7122,Z2374,Z2374⟩,⟨Z3207,Z7516,Z3207,Z3207⟩⟩,⟨⟨Z723,(R (R Z4853 u8 8) u72 72),Z723,Z723⟩,⟨Z1501,(R (R Z6817 u21 21) u85 85),Z1501,Z1501⟩,⟨Z2573,(R (R Z7216 u21 21) u85 85),Z2573,Z2573⟩,⟨Z3373,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,Z7761,(R u65 Z116 65)⟩,⟨Z918,Z5132,Z918,Z918⟩,⟨Z1657,Z6956,Z1657,Z1657⟩,⟨(R u56 Z2810 56),(R (R Z7322 u21 21) u85 85),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z480,Z3859,Z480,Z480⟩,⟨Z1106,Z5478,Z1106,Z1106⟩,⟨(R (R Z2112 u97 97) u109 109),Z7057,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2981 121),(R (R Z7417 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z4797 u8 8) u72 72),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1345,Z6745,Z1345,Z1345⟩,⟨(R Z2431 u109 109),(R (R Z7154 u44 44) u108 108),(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨(R Z3259 u123 123),(R (R Z7549 u44 44) u108 108),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z754,(R (R Z4876 u8 8) u72 72),Z754,Z754⟩,⟨Z1519,Z6844,Z1519,Z1519⟩,⟨Z2591,Z7234,Z2591,Z2591⟩,⟨Z3418,(R (R Z7632 u21 21) u85 85),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z176,Z3710,Z7790,Z176⟩,⟨(R u27 Z938 27),Z5165,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R (R Z1787 u36 36) u39 39),Z6978,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u56 Z2866 56),Z7343,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z508,Z3882,Z508,Z508⟩,⟨Z1138,Z5678,Z1138,Z1138⟩,⟨(R Z2167 u108 108),(R (R Z7082 u21 21) u85 85),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 Z3106 57),(R (R Z7461 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z684,(R (R Z4815 u8 8) u72 72),Z684,Z684⟩,⟨(R u91 Z1390 91),Z6768,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2464,Z7174,Z2464,Z2464⟩,⟨Z3276,(R (R Z7575 u21 21) u85 85),Z3276,Z3276⟩⟩,⟨⟨Z781,(R (R Z4902 u8 8) u72 72),Z781,Z781⟩,⟨Z1548,Z6871,Z1548,Z1548⟩,⟨Z2647,Z7256,Z2647,Z2647⟩,⟨Z3475,(R (R Z7667 u44 44) u108 108),Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3508,(R (R Z7672 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R Z798 u8 8),Z5005,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1558 27),Z6877,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u56 Z2654 56),Z7268,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R Z189 u72 72),Z3718,(R (R Z7801 u44 44) u108 108),(R Z189 u72 72)⟩,⟨(R u91 Z967 91),Z5177,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u103 Z1808 103),(R (R Z6994 u44 44) u108 108),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u56 Z2871 56),Z7350,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u27 Z515 27),(R (R Z4733 u8 8) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R Z1143 u85 85),Z5707,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2219 u108 108) u123 123),Z7089,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u121 Z3138 121),(R (R Z7472 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z689,(R (R Z4821 u8 8) u72 72),Z689,Z689⟩,⟨(R u27 Z1398 27),Z6777,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2477,Z7179,Z2477,Z2477⟩,⟨(R u56 Z3284 56),(R (R Z7582 u21 21) u85 85),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3568,(R (R Z7713 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z826,Z5087,Z826,Z826⟩,⟨(R u91 Z1598 91),Z6918,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2694 u120 120),Z7285,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3763,(R (R Z7828 u44 44) u108 108),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1006,Z5318,Z1006,Z1006⟩,⟨(R Z1868 u108 108),(R (R Z7019 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7379 u44 44) u108 108),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z576,(R (R Z4761 u8 8) u72 72),Z576,Z576⟩,⟨Z1201,Z5814,Z1201,Z1201⟩,⟨Z2342,(R (R Z7106 u21 21) u85 85),Z2342,Z2342⟩,⟨Z3194,(R (R Z7499 u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨Z710,(R (R Z4840 u8 8) u72 72),Z710,Z710⟩,⟨(R (R Z1469 u21 21) u25 25),Z6805,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2551,Z7200,Z2551,Z2551⟩,⟨Z3319,(R (R Z7602 u21 21) u85 85),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,(R (R Z7749 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z894,Z5108,Z894,Z894⟩,⟨Z1646,(R (R Z6939 u44 44) u108 108),Z1646,Z1646⟩,⟨(R u56 Z2768 56),(R (R Z7307 u21 21) u85 85),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3828,Z7850,(R u65 Z443 65)⟩,⟨Z1032,Z5411,Z1032,Z1032⟩,⟨Z2011,Z7042,Z2011,Z2011⟩,⟨(R u57 Z2954 57),(R (R Z7398 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4783 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1250 u72 72) u120 120),Z6729,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2381 u102 102),Z7131,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3219,Z7525,Z3219,Z3219⟩⟩,⟨⟨Z732,(R (R (R Z4859 u8 8) u36 36) u72 72),Z732,Z732⟩,⟨Z1506,Z6825,Z1506,Z1506⟩,⟨Z2580,(R (R Z7221 u21 21) u85 85),Z2580,Z2580⟩,⟨Z3382,(R (R Z7618 u21 21) u85 85),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,Z7766,(R u65 Z130 65)⟩,⟨Z926,(R Z5150 u36 36),Z926,Z926⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6963 u21 21) u85 85),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2821,(R (R Z7328 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨Z486,Z3864,Z486,Z486⟩,⟨Z1112,Z5530,Z1112,Z1112⟩,⟨(R Z2140 u44 44),Z7064,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R (R Z3075 u44 44) u59 59),(R (R Z7422 u21 21) u85 85),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z673,(R (R Z4802 u8 8) u72 72),Z673,Z673⟩,⟨(R Z1355 u89 89),Z6752,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2443,Z7160,Z2443,Z2443⟩,⟨Z3265,Z7555,Z3265,Z3265⟩⟩,⟨⟨Z761,(R (R Z4886 u8 8) u72 72),Z761,Z761⟩,⟨Z1527,(R (R Z6856 u44 44) u108 108),Z1527,Z1527⟩,⟨Z2604,(R (R Z7241 u44 44) u108 108),Z2604,Z2604⟩,⟨Z3441,Z7647,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3514,Z7676,(R u1 Z11 1)⟩,⟨Z804,Z5066,Z804,Z804⟩,⟨(R u27 Z1566 27),Z6882,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2662,(R (R Z7273 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R Z193 u72 72),Z3724,Z7808,(R Z193 u72 72)⟩,⟨(R u91 Z977 91),Z5182,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1847,Z7000,Z1847,Z1847⟩,⟨(R u56 Z2876 56),Z7357,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u27 Z528 27),(R (R Z4742 u8 8) u72 72),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1156,(R Z5754 u36 36),Z1156,Z1156⟩,⟨(R u37 Z2278 37),Z7093,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3172,Z7485,Z3172,Z3172⟩⟩,⟨⟨Z698,(R (R Z4826 u8 8) u72 72),Z698,Z698⟩,⟨(R u27 Z1403 27),Z6787,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2484 u108 108),Z7184,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3297,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3577,(R (R Z7717 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z830,Z5091,Z830,Z830⟩,⟨Z1622,Z6922,Z1622,Z1622⟩,⟨(R Z2699 u120 120),Z7289,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3784,(R (R Z7832 u44 44) u108 108),(R (R Z323 u8 8) u39 39)⟩,⟨Z1016,Z5361,Z1016,Z1016⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),Z7023,(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨(R u121 Z2939 121),Z7383,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4766 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u56 Z1208 56),Z5850,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2351 u38 38),Z7113,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3199,(R (R Z7505 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z714,(R (R Z4846 u8 8) u72 72),Z714,Z714⟩,⟨Z1476,(R (R Z6810 u21 21) u85 85),Z1476,Z1476⟩,⟨Z2558,Z7205,Z2558,Z2558⟩,⟨Z3339,(R (R Z7606 u21 21) u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R (R Z7753 u44 44) u108 108),Z88⟩,⟨Z905,Z5115,Z905,Z905⟩,⟨Z1650,Z6944,Z1650,Z1650⟩,⟨(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R Z7313 u44 44) u108 108),(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R (R Z2800 u102 102) u117 117) u120 120)⟩⟩,⟨⟨Z460,Z3833,Z460,Z460⟩,⟨Z1036,Z5443,Z1036,Z1036⟩,⟨(R u57 Z2067 57),Z7047,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2974 121),Z7407,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z621,(R (R Z4787 u8 8) u72 72),Z621,Z621⟩,⟨Z1307,(R (R Z6735 u21 21) u85 85),Z1307,Z1307⟩,⟨Z2388,Z7135,Z2388,Z2388⟩,⟨Z3239,(R (R Z7532 u44 44) u108 108),Z3239,Z3239⟩⟩,⟨⟨Z738,(R (R (R Z4863 u8 8) u36 36) u72 72),Z738,Z738⟩,⟨Z1510,Z6833,Z1510,Z1510⟩,⟨Z2584,(R (R Z7225 u21 21) u85 85),Z2584,Z2584⟩,⟨Z3388,(R (R Z7623 u21 21) u85 85),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3689,(R (R Z7776 u44 44) u108 108),(R Z162 u8 8)⟩,⟨Z930,(R Z5155 u36 36),Z930,Z930⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z6968 u21 21) u85 85),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R (R Z2854 u117 117) u120 120),Z7335,(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨Z497,Z3874,Z497,Z497⟩,⟨(R Z1117 u21 21),Z5587,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z2160,(R (R Z7069 u21 21) u85 85),Z2160,Z2160⟩,⟨Z3096,Z7438,Z3096,Z3096⟩⟩,⟨⟨Z677,(R (R Z4807 u8 8) u72 72),Z677,Z677⟩,⟨(R u27 Z1363 27),Z6758,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2450,Z7166,Z2450,Z2450⟩,⟨(R u56 Z3269 56),Z7566,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z772,(R (R Z4891 u8 8) u72 72),Z772,Z772⟩,⟨Z1535,(R (R Z6864 u44 44) u108 108),Z1535,Z1535⟩,⟨Z2623,Z7249,Z2623,Z2623⟩,⟨Z3449,(R (R Z7653 u44 44) u108 108),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,Z7683,(R u65 Z19 65)⟩,⟨Z810,Z5073,Z810,Z810⟩,⟨(R u91 Z1584 91),Z6900,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2677,(R (R Z7277 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨Z247,Z3746,(R (R Z7820 u44 44) u108 108),Z247⟩,⟨Z985,Z5191,Z985,Z985⟩,⟨Z1854,(R (R Z7009 u44 44) u108 108),Z1854,Z1854⟩,⟨(R u56 Z2881 56),(R (R Z7363 u44 44) u108 108),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4752 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1180,(R Z5760 u36 36),Z1180,Z1180⟩,⟨(R u37 Z2290 37),(R (R Z7097 u21 21) u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3179,(R (R Z7491 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z702,(R (R Z4831 u8 8) u72 72),Z702,Z702⟩,⟨(R u91 Z1424 91),(R (R Z6793 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u57 Z2497 57),Z7190,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3306,(R (R Z7594 u21 21) u85 85),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,Z7724,(R u1 Z44 1)⟩,⟨(R u65 Z859 65),Z5096,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1632,Z6927,Z1632,Z1632⟩,⟨(R u37 Z2714 37),Z7293,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u103 Z346 103),Z3791,Z7839,(R u103 Z346 103)⟩,⟨Z1022,(R Z5379 u36 36),Z1022,Z1022⟩,⟨(R u103 (R u101 Z1988 101) 103),Z7030,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨Z2946,Z7389,Z2946,Z2946⟩⟩,⟨⟨Z602,(R (R Z4770 u8 8) u72 72),Z602,Z602⟩,⟨(R u56 Z1219 56),Z5860,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2367,Z7118,Z2367,Z2367⟩,⟨Z3203,Z7510,Z3203,Z3203⟩⟩,⟨⟨Z718,(R (R Z4850 u8 8) u72 72),Z718,Z718⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z6814 u21 21) u85 85),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2568,Z7212,Z2568,Z2568⟩,⟨Z3353,(R (R Z7610 u21 21) u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,Z7757,(R u1 Z101 1)⟩,⟨Z909,(R Z5128 u36 36),Z909,Z909⟩,⟨Z1654,(R (R Z6952 u44 44) u108 108),Z1654,Z1654⟩,⟨(R (R Z2805 u102 102) u120 120),Z7318,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z472,Z3849,Z472,Z472⟩,⟨Z1040,(R Z5467 u36 36),Z1040,Z1040⟩,⟨(R u121 Z2093 121),Z7051,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2978 121),(R (R Z7414 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z643,(R (R Z4793 u8 8) u72 72),Z643,Z643⟩,⟨(R Z1330 u25 25),Z6742,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2406 u39 39),(R (R Z7145 u44 44) u108 108),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3247,(R (R Z7546 u44 44) u108 108),Z3247,Z3247⟩⟩,⟨⟨Z751,(R (R Z4869 u8 8) u72 72),Z751,Z751⟩,⟨Z1514,Z6840,Z1514,Z1514⟩,⟨Z2588,(R (R Z7231 u44 44) u108 108),Z2588,Z2588⟩,⟨Z3413,(R (R Z7628 u21 21) u85 85),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3696,(R (R Z7780 u44 44) u108 108),(R (R Z166 u8 8) u36 36)⟩,⟨Z934,Z5162,Z934,Z934⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z6975 u44 44) u108 108),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u56 Z2863 56),Z7339,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z504,Z3879,Z504,Z504⟩,⟨Z1135,Z5674,Z1135,Z1135⟩,⟨(R Z2164 u108 108),Z7078,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R (R Z3102 u108 108) u123 123),Z7447,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z681,(R (R Z4812 u8 8) u72 72),Z681,Z681⟩,⟨(R u91 Z1381 91),Z6763,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2460 u44 44),Z7170,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨(R u56 Z3273 56),(R (R Z7572 u21 21) u85 85),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z776,(R (R Z4896 u8 8) u72 72),Z776,Z776⟩,⟨Z1542,(R (R Z6868 u44 44) u108 108),Z1542,Z1542⟩,⟨(R Z2644 u123 123),Z7253,(R Z2644 u123 123),(R Z2644 u123 123)⟩,⟨Z3469,Z7662,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,Z7695,(R u65 Z26 65)⟩,⟨Z819,Z5081,Z819,Z819⟩,⟨(R u91 Z1591 91),Z6909,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2687,Z7281,Z2687,Z2687⟩⟩,⟨⟨(R Z272 u38 38),Z3757,(R (R Z7824 u44 44) u108 108),(R Z272 u38 38)⟩,⟨Z1001,Z5282,Z1001,Z1001⟩,⟨Z1863,Z7015,Z1863,Z1863⟩,⟨(R u57 Z2916 57),Z7372,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z560,(R (R Z4756 u8 8) u72 72),Z560,Z560⟩,⟨Z1184,(R Z5780 u36 36),Z1184,Z1184⟩,⟨Z2332,(R (R Z7102 u21 21) u85 85),Z2332,Z2332⟩,⟨Z3186,(R (R Z7495 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨Z706,(R (R Z4836 u8 8) u72 72),Z706,Z706⟩,⟨(R u91 Z1428 91),(R (R Z6799 u44 44) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2529 121),(R (R Z7195 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3314 u120 120),(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3599,(R (R Z7741 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z883,Z5101,Z883,Z883⟩,⟨Z1640,(R (R Z6933 u21 21) u85 85),Z1640,Z1640⟩,⟨(R u56 Z2755 56),(R (R Z7300 u44 44) u108 108),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R Z429 u25 25),Z3813,Z7845,(R Z429 u25 25)⟩,⟨Z1028,Z5403,Z1028,Z1028⟩,⟨(R u103 (R u101 Z1998 101) 103),Z7036,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨(R u57 Z2950 57),Z7393,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z612,(R (R Z4776 u8 8) u72 72),Z612,Z612⟩,⟨Z1232,Z6719,Z1232,Z1232⟩,⟨(R (R Z2376 u102 102) u109 109),Z7124,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3208,Z7518,Z3208,Z3208⟩⟩,⟨⟨Z724,(R (R Z4854 u8 8) u72 72),Z724,Z724⟩,⟨Z1502,Z6819,Z1502,Z1502⟩,⟨Z2574,(R (R Z7217 u21 21) u85 85),Z2574,Z2574⟩,⟨Z3375,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,Z7762,(R u65 Z117 65)⟩,⟨Z920,Z5135,Z920,Z920⟩,⟨Z1658,Z6958,Z1658,Z1658⟩,⟨(R u56 Z2811 56),(R (R Z7324 u21 21) u85 85),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z481,Z3860,Z481,Z481⟩,⟨Z1107,Z5479,Z1107,Z1107⟩,⟨Z2117,Z7058,Z2117,Z2117⟩,⟨(R u121 Z2982 121),(R (R Z7418 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z4798 u8 8) u72 72),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1347,Z6746,Z1347,Z1347⟩,⟨Z2435,(R (R Z7155 u44 44) u108 108),Z2435,Z2435⟩,⟨(R Z3260 u123 123),(R (R Z7550 u44 44) u108 108),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z755,(R (R Z4877 u8 8) u72 72),Z755,Z755⟩,⟨Z1520,Z6845,Z1520,Z1520⟩,⟨Z2592,Z7235,Z2592,Z2592⟩,⟨Z3432,(R (R Z7636 u44 44) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z181,Z3712,(R (R Z7797 u44 44) u108 108),Z181⟩,⟨(R u27 Z941 27),Z5171,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1788 u36 36) u39 39),Z6979,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u56 Z2867 56),Z7344,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z509,Z3883,Z509,Z509⟩,⟨Z1139,Z5693,Z1139,Z1139⟩,⟨(R Z2169 u108 108),Z7083,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z3112 57),(R (R Z7468 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z685,(R (R (R Z4816 u8 8) u36 36) u72 72),Z685,Z685⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6769,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2465,(R (R Z7175 u21 21) u85 85),Z2465,Z2465⟩,⟨(R u56 Z3278 56),(R (R Z7576 u21 21) u85 85),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z783,(R (R Z4903 u8 8) u72 72),Z783,Z783⟩,⟨Z1550,Z6872,Z1550,Z1550⟩,⟨(R u56 Z2648 56),(R (R Z7258 u44 44) u108 108),(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3483,(R (R Z7668 u44 44) u108 108),Z3483,Z3483⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3509,Z7673,(R u1 Z6 1)⟩,⟨(R Z799 u8 8),Z5061,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1560 27),Z6878,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2656,Z7269,Z2656,Z2656⟩⟩,⟨⟨(R Z190 u72 72),Z3719,(R (R Z7802 u44 44) u108 108),(R Z190 u72 72)⟩,⟨(R u91 Z970 91),Z5178,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1811,Z6997,Z1811,Z1811⟩,⟨(R u56 Z2872 56),Z7351,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4734 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1146 u85 85),(R Z5708 u36 36),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2220 u108 108) u123 123),Z7090,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u121 Z3144 121),Z7475,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z690,(R (R Z4823 u8 8) u72 72),Z690,Z690⟩,⟨(R u27 Z1399 27),(R (R Z6780 u21 21) u85 85),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2481,Z7180,Z2481,Z2481⟩,⟨Z3291,(R (R Z7584 u21 21) u85 85),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3570,(R (R Z7714 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R Z827 u72 72),Z5088,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1603,(R (R Z6919 u21 21) u85 85),Z1603,Z1603⟩,⟨(R Z2695 u120 120),Z7286,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3776,(R (R Z7829 u44 44) u108 108),(R (R Z298 u69 69) u102 102)⟩,⟨Z1008,Z5331,Z1008,Z1008⟩,⟨(R Z1869 u108 108),(R (R Z7020 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 Z2931 121),(R (R Z7380 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z577,(R (R Z4762 u8 8) u72 72),Z577,Z577⟩,⟨Z1202,Z5815,Z1202,Z1202⟩,⟨Z2345,Z7108,Z2345,Z2345⟩,⟨Z3195,(R (R Z7500 u21 21) u85 85),Z3195,Z3195⟩⟩,⟨⟨Z711,(R (R Z4842 u8 8) u72 72),Z711,Z711⟩,⟨(R Z1470 u25 25),(R (R Z6806 u21 21) u85 85),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2553,(R (R Z7202 u21 21) u85 85),Z2553,Z2553⟩,⟨Z3322,(R (R Z7603 u21 21) u85 85),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R (R Z7750 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z896,Z5109,Z896,Z896⟩,⟨Z1647,Z6940,Z1647,Z1647⟩,⟨Z2771,Z7308,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z450 65),Z3829,Z7851,(R u65 Z450 65)⟩,⟨Z1033,Z5417,Z1033,Z1033⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z7043,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u57 Z2955 57),Z7403,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4784 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6730,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2382,Z7132,Z2382,Z2382⟩,⟨(R Z3233 u59 59),Z7526,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z733,(R (R (R Z4860 u8 8) u36 36) u72 72),Z733,Z733⟩,⟨Z1507,Z6826,Z1507,Z1507⟩,⟨Z2581,(R (R Z7222 u21 21) u85 85),Z2581,Z2581⟩,⟨Z3384,(R (R Z7619 u21 21) u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z139,Z3666,Z7768,Z139⟩,⟨Z927,(R Z5151 u36 36),Z927,Z927⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2824,(R (R Z7329 u21 21) u85 85),Z2824,Z2824⟩⟩,⟨⟨Z488,Z3866,Z488,Z488⟩,⟨Z1113,Z5556,Z1113,Z1113⟩,⟨Z2148,Z7065,Z2148,Z2148⟩,⟨(R (R Z3076 u44 44) u59 59),(R (R Z7427 u44 44) u108 108),(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨Z674,(R (R (R Z4803 u8 8) u36 36) u72 72),Z674,Z674⟩,⟨(R Z1356 u89 89),Z6753,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2444,Z7161,Z2444,Z2444⟩,⟨(R u56 Z3266 56),Z7556,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z764,(R (R Z4887 u8 8) u72 72),Z764,Z764⟩,⟨Z1530,Z6859,Z1530,Z1530⟩,⟨Z2606,Z7242,Z2606,Z2606⟩,⟨Z3443,Z7648,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3515,Z7678,(R u1 Z15 1)⟩,⟨Z806,Z5067,Z806,Z806⟩,⟨(R u27 Z1570 27),Z6883,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u56 Z2665 56),(R (R Z7274 u44 44) u108 108),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3742,Z7814,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z979 91),Z5184,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1848,(R (R Z7002 u44 44) u108 108),Z1848,Z1848⟩,⟨(R u56 Z2877 56),Z7358,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4749 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1158,(R Z5755 u36 36),Z1158,Z1158⟩,⟨(R u37 Z2281 37),Z7094,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3173,Z7488,Z3173,Z3173⟩⟩,⟨⟨Z699,(R (R Z4827 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1421 91),Z6789,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2486 u108 108),Z7185,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3300,(R (R Z7591 u21 21) u85 85),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,Z7718,(R u1 Z41 1)⟩,⟨(R u1 Z833 1),(R Z5092 u36 36),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1626,Z6924,Z1626,Z1626⟩,⟨(R u37 Z2703 37),Z7290,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3786,Z7833,(R (R Z324 u8 8) u39 39)⟩,⟨Z1018,(R Z5373 u36 36),Z1018,Z1018⟩,⟨(R u103 (R u101 Z1985 101) 103),Z7024,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨(R u121 Z2940 121),Z7384,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z592,(R (R Z4767 u8 8) u72 72),Z592,Z592⟩,⟨(R u56 Z1210 56),Z5854,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2353 u38 38),Z7114,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3200,Z7506,Z3200,Z3200⟩⟩,⟨⟨Z715,(R (R Z4847 u8 8) u72 72),Z715,Z715⟩,⟨Z1483,(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),Z1483,Z1483⟩,⟨Z2560,(R (R Z7208 u44 44) u108 108),Z2560,Z2560⟩,⟨Z3341,(R (R Z7607 u21 21) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,Z7754,(R u1 Z89 1)⟩,⟨Z906,Z5116,Z906,Z906⟩,⟨Z1651,(R (R Z6946 u21 21) u85 85),Z1651,Z1651⟩,⟨(R (R (R Z2802 u102 102) u117 117) u120 120),Z7314,(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R (R Z2802 u102 102) u117 117) u120 120)⟩⟩,⟨⟨Z462,Z3835,Z462,Z462⟩,⟨Z1037,Z5445,Z1037,Z1037⟩,⟨(R u57 Z2070 57),Z7048,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2975 121),Z7408,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z622,(R (R Z4788 u8 8) u72 72),Z622,Z622⟩,⟨Z1324,Z6737,Z1324,Z1324⟩,⟨Z2389,Z7136,Z2389,Z2389⟩,⟨Z3240,Z7535,Z3240,Z3240⟩⟩,⟨⟨Z739,(R (R (R Z4865 u8 8) u36 36) u72 72),Z739,Z739⟩,⟨Z1511,Z6835,Z1511,Z1511⟩,⟨Z2585,(R (R Z7226 u21 21) u85 85),Z2585,Z2585⟩,⟨Z3390,(R (R Z7624 u21 21) u85 85),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3690,(R (R Z7777 u44 44) u108 108),(R (R Z163 u8 8) u36 36)⟩,⟨Z931,(R Z5156 u36 36),Z931,Z931⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z6969 u21 21) u85 85),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u56 Z2860 56),(R (R Z7336 u44 44) u108 108),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z498,Z3875,Z498,Z498⟩,⟨Z1132,(R Z5608 u36 36),Z1132,Z1132⟩,⟨Z2161,Z7071,Z2161,Z2161⟩,⟨(R (R Z3099 u108 108) u123 123),Z7440,(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z678,(R (R Z4808 u8 8) u72 72),Z678,Z678⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z6759,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2451,Z7167,Z2451,Z2451⟩,⟨Z3270,(R (R Z7567 u21 21) u85 85),Z3270,Z3270⟩⟩,⟨⟨Z773,(R (R Z4892 u8 8) u72 72),Z773,Z773⟩,⟨Z1537,(R (R Z6865 u44 44) u108 108),Z1537,Z1537⟩,⟨Z2626,(R (R Z7250 u44 44) u108 108),Z2626,Z2626⟩,⟨Z3451,Z7654,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3539,Z7685,(R u65 Z21 65)⟩,⟨Z813,Z5076,Z813,Z813⟩,⟨(R u91 Z1585 91),Z6901,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2681,Z7278,Z2681,Z2681⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3749,(R (R Z7821 u44 44) u108 108),(R (R Z269 u8 8) u38 38)⟩,⟨Z989,Z5192,Z989,Z989⟩,⟨Z1856,Z7010,Z1856,Z1856⟩,⟨(R u56 Z2882 56),Z7364,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4753 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1181,(R Z5768 u36 36),Z1181,Z1181⟩,⟨(R u37 Z2291 37),(R (R Z7099 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3180,(R (R Z7492 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z703,(R (R Z4832 u8 8) u72 72),Z703,Z703⟩,⟨(R u91 Z1425 91),Z6794,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u57 Z2499 57),Z7191,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3309,(R (R Z7595 u21 21) u85 85),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3593,Z7727,(R u1 Z45 1)⟩,⟨(R u65 Z866 65),Z5097,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1634,Z6928,Z1634,Z1634⟩,⟨(R Z2722 u21 21),(R (R Z7294 u21 21) u85 85),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3792,Z7840,(R (R Z347 u69 69) u72 72)⟩,⟨Z1025,Z5385,Z1025,Z1025⟩,⟨(R u103 (R u101 Z1995 101) 103),Z7031,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨(R u57 Z2947 57),Z7390,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z603,(R (R Z4773 u8 8) u72 72),Z603,Z603⟩,⟨(R Z1222 u8 8),Z5866,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2368,Z7119,Z2368,Z2368⟩,⟨Z3204,Z7513,Z3204,Z3204⟩⟩,⟨⟨Z720,(R (R Z4851 u8 8) u72 72),Z720,Z720⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z6815 u21 21) u85 85),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2570,Z7213,Z2570,Z2570⟩,⟨Z3359,(R (R Z7611 u21 21) u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,Z7759,(R u1 Z104 1)⟩,⟨Z911,Z5129,Z911,Z911⟩,⟨Z1655,Z6953,Z1655,Z1655⟩,⟨Z2806,(R (R Z7320 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨Z475,Z3854,Z475,Z475⟩,⟨Z1041,(R Z5470 u36 36),Z1041,Z1041⟩,⟨(R u121 Z2100 121),Z7052,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2979 121),(R (R Z7415 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4794 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1331 u25 25),Z6743,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u103 Z2416 103),(R (R Z7152 u44 44) u108 108),(R u103 Z2416 103),(R u103 Z2416 103)⟩,⟨Z3257,(R (R Z7547 u44 44) u108 108),Z3257,Z3257⟩⟩,⟨⟨Z752,(R (R Z4870 u8 8) u72 72),Z752,Z752⟩,⟨Z1517,(R (R Z6841 u44 44) u108 108),Z1517,Z1517⟩,⟨Z2589,Z7232,Z2589,Z2589⟩,⟨Z3415,(R (R Z7629 u21 21) u85 85),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3707,(R (R Z7781 u44 44) u108 108),(R (R Z167 u8 8) u36 36)⟩,⟨Z935,Z5163,Z935,Z935⟩,⟨Z1765,Z6976,Z1765,Z1765⟩,⟨(R u56 Z2864 56),Z7340,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z506,Z3880,Z506,Z506⟩,⟨Z1136,Z5675,Z1136,Z1136⟩,⟨(R Z2165 u108 108),Z7079,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R (R Z3103 u108 108) u123 123),Z7449,(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z682,(R (R Z4813 u8 8) u72 72),Z682,Z682⟩,⟨(R u91 Z1387 91),Z6765,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2461 u44 44),Z7172,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3274,(R (R Z7573 u21 21) u85 85),Z3274,Z3274⟩⟩,⟨⟨Z777,(R (R Z4897 u8 8) u72 72),Z777,Z777⟩,⟨Z1545,Z6869,Z1545,Z1545⟩,⟨(R Z2645 u123 123),Z7254,(R Z2645 u123 123),(R Z2645 u123 123)⟩,⟨Z3470,Z7664,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3545,(R (R Z7698 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z822,Z5083,Z822,Z822⟩,⟨(R u91 Z1592 91),Z6911,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2688,Z7282,Z2688,Z2688⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3760,(R (R Z7825 u44 44) u108 108),(R (R Z294 u69 69) u72 72)⟩,⟨Z1002,Z5283,Z1002,Z1002⟩,⟨(R Z1865 u108 108),(R (R Z7016 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z2923 57),Z7373,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z565,(R (R Z4757 u8 8) u72 72),Z565,Z565⟩,⟨(R Z1197 u85 85),Z5796,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2333,(R (R Z7103 u21 21) u85 85),Z2333,Z2333⟩,⟨Z3187,(R (R Z7496 u21 21) u85 85),Z3187,Z3187⟩⟩,⟨⟨Z707,(R (R Z4837 u8 8) u72 72),Z707,Z707⟩,⟨(R u91 Z1429 91),Z6800,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2537 u97 97) u117 117),Z7196,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨(R Z3315 u120 120),(R (R Z7599 u21 21) u85 85),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3603,Z7744,(R u65 Z65 65)⟩,⟨Z884,Z5103,Z884,Z884⟩,⟨Z1641,Z6934,Z1641,Z1641⟩,⟨(R u56 Z2757 56),Z7301,(R u56 Z2757 56),(R u56 Z2757 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3816,Z7846,(R u65 Z434 65)⟩,⟨Z1029,Z5405,Z1029,Z1029⟩,⟨(R u103 (R u101 Z1999 101) 103),Z7039,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨(R u57 Z2951 57),Z7394,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4777 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1238,(R (R Z6724 u44 44) u108 108),Z1238,Z1238⟩,⟨(R (R Z2377 u102 102) u109 109),Z7125,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3209,Z7519,Z3209,Z3209⟩⟩,⟨⟨Z726,(R (R Z4856 u8 8) u72 72),Z726,Z726⟩,⟨Z1503,(R (R Z6822 u44 44) u108 108),Z1503,Z1503⟩,⟨Z2577,(R (R Z7218 u21 21) u85 85),Z2577,Z2577⟩,⟨Z3376,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,Z7763,(R u65 Z118 65)⟩,⟨Z922,Z5136,Z922,Z922⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6959 u21 21) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u56 Z2813 56),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z482,Z3861,Z482,Z482⟩,⟨Z1108,Z5480,Z1108,Z1108⟩,⟨Z2122,(R (R Z7061 u44 44) u108 108),Z2122,Z2122⟩,⟨Z3052,(R (R Z7419 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z4799 u8 8) u72 72),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1350,Z6747,Z1350,Z1350⟩,⟨Z2437,(R (R Z7156 u44 44) u108 108),Z2437,Z2437⟩,⟨(R Z3262 u123 123),(R (R Z7551 u44 44) u108 108),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z758,(R (R Z4881 u8 8) u72 72),Z758,Z758⟩,⟨Z1524,Z6846,Z1524,Z1524⟩,⟨Z2593,Z7236,Z2593,Z2593⟩,⟨Z3433,Z7644,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z182,Z3713,(R (R Z7798 u44 44) u108 108),Z182⟩,⟨(R u27 Z945 27),Z5172,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u103 Z1797 103),Z6980,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u56 Z2868 56),(R (R Z7346 u44 44) u108 108),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z510,Z3884,Z510,Z510⟩,⟨Z1140,Z5695,Z1140,Z1140⟩,⟨Z2170,Z7084,Z2170,Z2170⟩,⟨(R u57 Z3118 57),(R (R Z7469 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z686,(R (R Z4817 u8 8) u72 72),Z686,Z686⟩,⟨Z1394,(R (R Z6772 u44 44) u108 108),Z1394,Z1394⟩,⟨Z2469,Z7176,Z2469,Z2469⟩,⟨(R u56 Z3279 56),(R (R Z7578 u21 21) u85 85),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z784,Z4908,Z784,Z784⟩,⟨Z1552,Z6873,Z1552,Z1552⟩,⟨Z2649,Z7259,Z2649,Z2649⟩,⟨Z3489,(R (R Z7669 u44 44) u108 108),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3510,Z7674,(R u1 Z9 1)⟩,⟨(R Z801 u8 8),Z5064,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1564 27),Z6880,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u56 Z2658 56),Z7271,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z191,Z3721,Z7804,Z191⟩,⟨(R u91 Z971 91),Z5180,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1815 u97 97),Z6998,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u56 Z2873 56),(R (R Z7355 u44 44) u108 108),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4738 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1148,Z5735,Z1148,Z1148⟩,⟨(R (R Z2221 u108 108) u123 123),Z7091,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R (R Z3155 u109 109) u117 117),Z7476,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z691,(R (R Z4824 u8 8) u72 72),Z691,Z691⟩,⟨(R u27 Z1401 27),Z6782,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2482 u108 108),(R (R Z7181 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3293,(R (R Z7585 u21 21) u85 85),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R (R Z7715 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R Z828 u72 72),Z5089,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1606,Z6920,Z1606,Z1606⟩,⟨(R Z2696 u120 120),Z7287,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z300,Z3778,(R (R Z7830 u44 44) u108 108),Z300⟩,⟨Z1011,Z5338,Z1011,Z1011⟩,⟨(R Z1870 u108 108),(R (R Z7021 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2932 121),(R (R Z7381 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z579,(R (R Z4763 u8 8) u72 72),Z579,Z579⟩,⟨(R u56 Z1205 56),Z5816,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2348,(R (R Z7111 u44 44) u108 108),Z2348,Z2348⟩,⟨Z3196,Z7502,Z3196,Z3196⟩⟩,⟨⟨Z712,(R (R Z4843 u8 8) u72 72),Z712,Z712⟩,⟨(R (R Z1472 u21 21) u25 25),(R (R Z6807 u21 21) u85 85),(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,⟨Z2554,Z7203,Z2554,Z2554⟩,⟨Z3327,(R (R Z7604 u21 21) u85 85),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R (R Z7751 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z898,Z5112,Z898,Z898⟩,⟨Z1648,Z6942,Z1648,Z1648⟩,⟨(R Z2778 u38 38),Z7309,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z455 u89 89),Z3830,Z7852,(R Z455 u89 89)⟩,⟨Z1034,Z5431,Z1034,Z1034⟩,⟨(R u103 Z2042 103),Z7045,(R u103 Z2042 103),(R u103 Z2042 103)⟩,⟨Z2972,(R (R Z7404 u44 44) u108 108),Z2972,Z2972⟩⟩,⟨⟨Z618,(R (R Z4785 u8 8) u72 72),Z618,Z618⟩,⟨(R (R Z1252 u72 72) u120 120),Z6731,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2383,Z7133,Z2383,Z2383⟩,⟨(R Z3234 u59 59),Z7528,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z735,(R (R (R Z4861 u8 8) u36 36) u72 72),Z735,Z735⟩,⟨Z1508,Z6827,Z1508,Z1508⟩,⟨Z2582,(R (R Z7223 u21 21) u85 85),Z2582,Z2582⟩,⟨Z3385,(R (R Z7620 u21 21) u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z141,Z3668,(R (R Z7769 u44 44) u108 108),Z141⟩,⟨Z928,(R Z5152 u36 36),Z928,Z928⟩,⟨(R Z1737 u38 38),(R (R Z6965 u21 21) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u103 Z2849 103),(R (R Z7330 u21 21) u85 85),(R u103 Z2849 103),(R u103 Z2849 103)⟩⟩,⟨⟨Z491,Z3868,Z491,Z491⟩,⟨Z1114,Z5584,Z1114,Z1114⟩,⟨Z2150,Z7066,Z2150,Z2150⟩,⟨(R (R Z3077 u44 44) u59 59),Z7431,(R (R Z3077 u44 44) u59 59),(R (R Z3077 u44 44) u59 59)⟩⟩,⟨⟨Z675,(R (R Z4804 u8 8) u72 72),Z675,Z675⟩,⟨(R Z1357 u89 89),Z6756,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2445,Z7163,Z2445,Z2445⟩,⟨Z3267,Z7558,Z3267,Z3267⟩⟩,⟨⟨Z765,(R (R Z4888 u8 8) u72 72),Z765,Z765⟩,⟨Z1531,Z6860,Z1531,Z1531⟩,⟨(R Z2616 u59 59),Z7244,(R Z2616 u59 59),(R Z2616 u59 59)⟩,⟨Z3445,Z7649,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3528,Z7680,(R u1 Z16 1)⟩,⟨Z807,Z5071,Z807,Z807⟩,⟨(R u27 Z1571 27),(R (R Z6894 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2675,(R (R Z7275 u44 44) u108 108),Z2675,Z2675⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3743,(R (R Z7818 u44 44) u108 108),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z980 91),Z5185,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1850,Z7005,Z1850,Z1850⟩,⟨(R u56 Z2878 56),Z7359,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4750 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1167,(R Z5756 u36 36),Z1167,Z1167⟩,⟨(R u37 Z2284 37),(R (R Z7095 u21 21) u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3174,(R (R Z7489 u21 21) u85 85),Z3174,Z3174⟩⟩,⟨⟨Z700,(R (R (R Z4828 u8 8) u36 36) u72 72),Z700,Z700⟩,⟨(R u91 Z1422 91),Z6790,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2487 u108 108),Z7186,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3302,(R (R Z7592 u21 21) u85 85),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3579,Z7719,(R u1 Z42 1)⟩,⟨(R u1 Z840 1),Z5093,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1628,(R (R Z6925 u44 44) u108 108),Z1628,Z1628⟩,⟨(R u37 Z2706 37),Z7291,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z326 u39 39),Z3787,Z7834,(R Z326 u39 39)⟩,⟨Z1019,(R Z5376 u36 36),Z1019,Z1019⟩,⟨(R u103 (R u101 Z1986 101) 103),Z7025,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨(R u121 Z2942 121),Z7386,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z593,(R (R Z4768 u8 8) u72 72),Z593,Z593⟩,⟨Z1212,Z5855,Z1212,Z1212⟩,⟨(R Z2354 u38 38),Z7115,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3201,Z7507,Z3201,Z3201⟩⟩,⟨⟨Z716,(R (R Z4848 u8 8) u72 72),Z716,Z716⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z6812 u21 21) u85 85),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2561,Z7209,Z2561,Z2561⟩,⟨Z3351,(R (R Z7608 u21 21) u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,Z7755,(R u1 Z92 1)⟩,⟨Z907,(R Z5117 u36 36),Z907,Z907⟩,⟨Z1652,Z6947,Z1652,Z1652⟩,⟨(R (R (R Z2803 u102 102) u117 117) u120 120),Z7315,(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R (R Z2803 u102 102) u117 117) u120 120)⟩⟩,⟨⟨Z463,Z3839,Z463,Z463⟩,⟨Z1038,Z5452,Z1038,Z1038⟩,⟨(R u57 Z2074 57),Z7049,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2976 121),Z7410,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z639,(R (R (R Z4789 u8 8) u36 36) u72 72),Z639,Z639⟩,⟨Z1327,Z6738,Z1327,Z1327⟩,⟨Z2392,(R (R Z7138 u44 44) u108 108),Z2392,Z2392⟩,⟨Z3245,(R (R Z7539 u44 44) u108 108),Z3245,Z3245⟩⟩,⟨⟨Z740,(R (R (R Z4866 u8 8) u36 36) u72 72),Z740,Z740⟩,⟨Z1512,Z6836,Z1512,Z1512⟩,⟨Z2586,Z7228,Z2586,Z2586⟩,⟨Z3401,(R (R Z7625 u21 21) u85 85),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3691,(R (R Z7778 u44 44) u108 108),(R (R Z164 u8 8) u36 36)⟩,⟨Z932,Z5158,Z932,Z932⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z6970 u21 21) u85 85),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u56 Z2861 56),Z7337,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z499,Z3876,Z499,Z499⟩,⟨Z1133,(R Z5611 u36 36),Z1133,Z1133⟩,⟨Z2162,(R (R Z7075 u44 44) u108 108),Z2162,Z2162⟩,⟨(R Z3100 u123 123),Z7441,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z679,(R (R Z4810 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1379 91),Z6761,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2455,Z7168,Z2455,Z2455⟩,⟨Z3271,(R (R Z7568 u21 21) u85 85),Z3271,Z3271⟩⟩,⟨⟨Z774,(R (R Z4893 u8 8) u72 72),Z774,Z774⟩,⟨Z1538,(R (R Z6866 u44 44) u108 108),Z1538,Z1538⟩,⟨(R Z2641 u123 123),Z7251,(R Z2641 u123 123),(R Z2641 u123 123)⟩,⟨Z3463,(R (R Z7660 u44 44) u108 108),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,(R (R Z7690 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z815,(R Z5078 u36 36),Z815,Z815⟩,⟨(R u91 Z1586 91),Z6905,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2682,Z7279,Z2682,Z2682⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3750,(R (R Z7822 u44 44) u108 108),(R (R Z270 u8 8) u38 38)⟩,⟨Z992,Z5199,Z992,Z992⟩,⟨Z1857,Z7012,Z1857,Z1857⟩,⟨(R u56 Z2884 56),Z7365,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4754 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1182,(R Z5774 u36 36),Z1182,Z1182⟩,⟨Z2329,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z2329,Z2329⟩,⟨Z3181,(R (R Z7493 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z704,(R (R Z4833 u8 8) u72 72),Z704,Z704⟩,⟨(R u91 Z1426 91),Z6796,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2516 121),Z7192,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3311 u120 120),(R (R Z7596 u21 21) u85 85),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,Z7728,(R u65 Z62 65)⟩,⟨(R u65 Z872 65),Z5099,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1635,Z6929,Z1635,Z1635⟩,⟨Z2753,Z7296,Z2753,Z2753⟩⟩,⟨⟨Z406,Z3805,Z7842,Z406⟩,⟨Z1026,Z5388,Z1026,Z1026⟩,⟨(R u103 (R u101 Z1996 101) 103),Z7032,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨(R u57 Z2948 57),Z7391,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z605,(R (R (R Z4774 u8 8) u36 36) u72 72),Z605,Z605⟩,⟨Z1228,Z5868,Z1228,Z1228⟩,⟨Z2371,(R (R Z7121 u44 44) u108 108),Z2371,Z2371⟩,⟨Z3206,(R (R Z7515 u44 44) u108 108),Z3206,Z3206⟩⟩,⟨⟨Z722,(R (R Z4852 u8 8) u72 72),Z722,Z722⟩,⟨Z1500,(R (R Z6816 u21 21) u85 85),Z1500,Z1500⟩,⟨Z2571,(R (R Z7215 u21 21) u85 85),Z2571,Z2571⟩,⟨Z3372,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,Z7760,(R u65 Z115 65)⟩,⟨Z914,Z5131,Z914,Z914⟩,⟨Z1656,Z6955,Z1656,Z1656⟩,⟨(R u56 Z2807 56),(R (R Z7321 u21 21) u85 85),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z478,Z3858,Z478,Z478⟩,⟨Z1095,Z5474,Z1095,Z1095⟩,⟨(R u121 Z2106 121),(R (R Z7055 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2980 121),(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z4796 u8 8) u72 72),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1344,Z6744,Z1344,Z1344⟩,⟨(R u103 Z2417 103),(R (R Z7153 u44 44) u108 108),(R u103 Z2417 103),(R u103 Z2417 103)⟩,⟨(R Z3258 u123 123),(R (R Z7548 u44 44) u108 108),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z753,(R (R Z4874 u8 8) u72 72),Z753,Z753⟩,⟨Z1518,Z6843,Z1518,Z1518⟩,⟨Z2590,Z7233,Z2590,Z2590⟩,⟨Z3417,(R (R Z7630 u21 21) u85 85),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z175,Z3708,Z7782,Z175⟩,⟨Z936,Z5164,Z936,Z936⟩,⟨(R (R Z1786 u36 36) u39 39),Z6977,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u56 Z2865 56),Z7341,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z507,Z3881,Z507,Z507⟩,⟨Z1137,Z5677,Z1137,Z1137⟩,⟨(R Z2166 u108 108),Z7080,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z3105,(R (R Z7454 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z683,(R (R Z4814 u8 8) u72 72),Z683,Z683⟩,⟨(R u91 Z1388 91),(R (R Z6766 u21 21) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2463,Z7173,Z2463,Z2463⟩,⟨(R u56 Z3275 56),(R (R Z7574 u21 21) u85 85),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z778,(R (R Z4901 u8 8) u72 72),Z778,Z778⟩,⟨Z1547,Z6870,Z1547,Z1547⟩,⟨(R Z2646 u123 123),Z7255,(R Z2646 u123 123),(R Z2646 u123 123)⟩,⟨Z3472,Z7665,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3550,(R (R Z7705 u44 44) u108 108),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R Z824 u72 72),Z5085,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1596 91),Z6913,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2689,Z7283,Z2689,Z2689⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3761,(R (R Z7826 u44 44) u108 108),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1003,Z5305,Z1003,Z1003⟩,⟨(R Z1866 u108 108),(R (R Z7017 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2924 57),(R (R Z7377 u44 44) u108 108),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z567,(R (R (R Z4758 u8 8) u36 36) u72 72),Z567,Z567⟩,⟨(R Z1198 u85 85),Z5805,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2336,(R (R Z7104 u21 21) u85 85),Z2336,Z2336⟩,⟨Z3192,(R (R Z7497 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z708,(R (R Z4838 u8 8) u72 72),Z708,Z708⟩,⟨(R u91 Z1430 91),Z6802,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2541,Z7198,Z2541,Z2541⟩,⟨(R Z3316 u120 120),(R (R Z7600 u21 21) u85 85),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,Z7747,(R u65 Z66 65)⟩,⟨Z887,(R Z5105 u36 36),Z887,Z887⟩,⟨Z1642,Z6935,Z1642,Z1642⟩,⟨(R u56 Z2764 56),Z7303,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3823,Z7848,(R u65 Z437 65)⟩,⟨Z1030,Z5409,Z1030,Z1030⟩,⟨(R u103 (R u101 Z2000 101) 103),(R (R Z7040 u21 21) u85 85),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨(R u57 Z2952 57),Z7395,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4781 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1248 u72 72),Z6727,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2379 u102 102) u109 109),Z7126,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3210,Z7520,Z3210,Z3210⟩⟩,⟨⟨Z728,(R (R Z4857 u8 8) u72 72),Z728,Z728⟩,⟨Z1504,Z6823,Z1504,Z1504⟩,⟨Z2578,(R (R Z7219 u21 21) u85 85),Z2578,Z2578⟩,⟨Z3378,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,Z7764,(R u65 Z126 65)⟩,⟨Z924,Z5137,Z924,Z924⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6960 u21 21) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2815 56),(R (R Z7326 u21 21) u85 85),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z484,Z3862,Z484,Z484⟩,⟨Z1109,Z5492,Z1109,Z1109⟩,⟨Z2134,Z7062,Z2134,Z2134⟩,⟨(R (R Z3073 u44 44) u59 59),(R (R Z7420 u21 21) u85 85),(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩,⟨⟨Z671,(R (R Z4800 u8 8) u72 72),Z671,Z671⟩,⟨Z1353,Z6750,Z1353,Z1353⟩,⟨Z2438,(R (R Z7157 u44 44) u108 108),Z2438,Z2438⟩,⟨(R Z3263 u123 123),Z7552,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z759,(R (R Z4882 u8 8) u72 72),Z759,Z759⟩,⟨Z1525,(R (R Z6849 u44 44) u108 108),Z1525,Z1525⟩,⟨Z2594,Z7238,Z2594,Z2594⟩,⟨Z3434,(R (R Z7645 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z187,Z3715,(R (R Z7799 u44 44) u108 108),Z187⟩,⟨(R u27 Z954 27),Z5175,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1799,Z6986,Z1799,Z1799⟩,⟨(R u56 Z2869 56),Z7347,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z511,Z3886,Z511,Z511⟩,⟨Z1141,Z5700,Z1141,Z1141⟩,⟨(R (R Z2193 u44 44) u59 59),Z7085,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u57 Z3124 57),(R (R Z7470 u44 44) u108 108),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z687,(R (R Z4819 u8 8) u72 72),Z687,Z687⟩,⟨(R u27 Z1395 27),Z6773,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2475,Z7177,Z2475,Z2475⟩,⟨(R u56 Z3281 56),(R (R Z7579 u21 21) u85 85),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z790,(R Z4911 u36 36),Z790,Z790⟩,⟨Z1553,Z6874,Z1553,Z1553⟩,⟨Z2651,(R (R Z7265 u44 44) u108 108),Z2651,Z2651⟩,⟨Z3491,(R (R Z7670 u44 44) u108 108),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34969 ok34969)
