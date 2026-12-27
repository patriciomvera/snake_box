import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s15864 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080981567642140758) (lf 57349) (lf 57349)) (node (lf 59927477723149) (lf 129752305074196) (lf 59927477723149) (lf 59927477723149)) (lf 136354475983000) (lf 70927023841393)) (node (node (lf 927828394254614662) (lf 136350985551916) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1515671) (lf 8117360116132747804708) (lf 1515671) (lf 1515671)) (lf 141302345490593) (lf 3277089)) (node (node (lf 51129237069845) (lf 8412490009113151242280) (lf 51129237069845) (lf 51129237069845)) (lf 9298023808193998979228) (lf 13429734148749317144620) (lf 3187075)) (node (node (lf 53330676293657) (lf 8117288045344570212364) (lf 53330676293657) (lf 53330676293657)) (lf 1794243) (lf 16712114357) (lf 1026927928028200990))) (node (node (node (lf 1597603) (lf 1080989267981631588) (lf 1597603) (lf 1597603)) (node (lf 34637904994319) (lf 6936696432321592819738) (lf 34637904994319) (lf 34637904994319)) (lf 1810525) (lf 70926620958785)) (node (node (lf 6641530511650192507012) (lf 131953878499386) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622761) (lf 120958090969136) (lf 12416622761) (lf 12416622761)) (lf 827429) (lf 3309885)) (node (node (lf 103914654638235) (lf 9150449846254446313516) (lf 103914654638235) (lf 103914654638235)) (lf 17114325179) (lf 110621361578709332567638062) (lf 13087522846)) (node (node (lf 1351717) (lf 130851279847436) (lf 1351717) (lf 1351717)) (lf 1958095) (lf 16980598971) (lf 878300894926897196))) (node (node (node (lf 1171591) (lf 1144052853146370172) (lf 1171591) (lf 1171591)) (node (lf 11216124835161333678124) (lf 122056126218266) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 9298167940976408625308) (lf 141304224555201)) (node (node (lf 7895918115861830975622) (lf 139653010145376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126004373065261210) (lf 130856648556636) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 8121016421) (lf 3391829)) (node (node (lf 8117414157133615939724) (lf 9371783757939645825076) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115691323553) (lf 7584210993) (lf 15033524320)) (node (node (lf 3154452519) (lf 5682263785514463297550) (lf 3154452519) (lf 3154452519)) (lf 14430134419) (lf 141304224768189) (lf 1144021519816441908))) (node (node (node (lf 1269899) (lf 131951999451166) (lf 1269899) (lf 1269899)) (node (lf 33538661720085) (lf 140748226822176) (lf 33538661720085) (lf 33538661720085)) (lf 1843297) (lf 3326221)) (node (node (lf 32437673631771) (lf 6862999526919656341528) (lf 32437673631771) (lf 32437673631771)) (node (lf 139101174472891) (lf 129757136912476) (lf 139101174472891) (lf 139101174472891)) (lf 8121098281) (lf 3195245)) (node (node (lf 122606218076303) (lf 6936642381429482881036) (lf 122606218076303) (lf 122606218076303)) (lf 1728707) (lf 2056419) (lf 1026927927625547800)) (node (node (lf 11342766245) (lf 87970862596116) (lf 11342766245) (lf 11342766245)) (lf 188022327492630) (lf 9445872510601273245884) (lf 1008922877850550356)))) (node (node (node (node (lf 1204357) (lf 1144031962425442390) (lf 1204357) (lf 1204357)) (node (lf 130304812916909) (lf 8117360107336654782484) (lf 130304812916909) (lf 130304812916909)) (lf 6241869851) (lf 70927023808609)) (node (node (lf 1812111379) (lf 125356003328046) (lf 1812111379) (lf 1812111379)) (node (lf 104465954029718) (lf 8117414159328276348964) (lf 104465954029718) (lf 104465954029718)) (lf 17248821469) (lf 3309873)) (node (node (lf 18143888187405) (lf 6862972516317008347180) (lf 18143888187405) (lf 18143888187405)) (lf 4362592287) (lf 139104396091621) (lf 3359103)) (node (node (lf 106113677910173) (lf 90169349013516) (lf 106113677910173) (lf 106113677910173)) (lf 1925259) (lf 16443416757) (lf 1144001176099864606))) (node (node (node (lf 106501) (lf 1135032463510175844) (lf 106501) (lf 106501)) (node (lf 131403384938639) (lf 103364428267546) (lf 131403384938639) (lf 131403384938639)) (lf 12839492374438441861148) (lf 141304359002353)) (node (node (lf 7822230220957683957892) (lf 126456722931776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526425) (lf 140749300564016) (lf 12953526425) (lf 12953526425)) (lf 134156258156770) (lf 3408193)) (node (node (lf 103914386186381) (lf 9298113870836938735660) (lf 103914386186381) (lf 103914386186381)) (lf 9371810785588751483038) (lf 140203907735759) (lf 13087637548)) (node (node (lf 55528894341157) (lf 8191147079233580695564) (lf 55528894341157) (lf 55528894341157)) (lf 16040714383) (lf 16846250171) (lf 1116999921515298860))) (node (node (node (lf 11208351879) (lf 105563585773596) (lf 11208351879) (lf 11208351879)) (node (lf 106114751783085) (lf 8191345245313766752282) (lf 106114751783085) (lf 106114751783085)) (lf 69825498701855) (lf 141303419248833)) (node (node (lf 1261038683667218452) (lf 139653278580836) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723839311931) (lf 140752387571806) (lf 68723839311931) (lf 68723839311931)) (lf 925799) (lf 3178845)) (node (node (lf 18144022454287) (lf 8265006138411358617658) (lf 18144022454287) (lf 18144022454287)) (lf 106115557105825) (lf 70926084186161) (lf 15436177510)) (node (node (lf 11745435815) (lf 8191093037137563779086) (lf 11745435815) (lf 11745435815)) (lf 6241820693) (lf 141304224719085) (lf 954868683447631936))) (node (node (node (lf 1206988891270258698) (lf 102265856147496) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 103915996881045) (lf 8117414157129253093408) (lf 103915996881045) (lf 103915996881045)) (lf 70925010313249) (lf 3293455)) (node (node (lf 120407194837147) (lf 8855148809891132719132) (lf 120407194837147) (lf 120407194837147)) (node (lf 139100906021021) (lf 140752387571806) (lf 139100906021021) (lf 139100906021021)) (lf 7315742819) (lf 3342701)) (node (node (lf 8191075032088930599054) (lf 9445399575458545303564) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 876623) (lf 2007157) (lf 1144021517937393688)) (node (node (lf 12416589993) (lf 9445453623052120358932) (lf 12416589993) (lf 12416589993)) (lf 122060220809366) (lf 14093889002893577273406) (lf 1035944475614822484)))) (node (node (node (node (lf 1204359) (lf 1035951072684589152) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 8781496937186935144468) (lf 130303739076749) (lf 130303739076749)) (lf 16846135515) (lf 70927023611969)) (node (node (lf 29139004497941) (lf 105565196386356) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639449) (lf 8191345250811324891172) (lf 3825639449) (lf 3825639449)) (lf 17248821409) (lf 3424565)) (node (node (lf 51129505521677) (lf 8264952087519248678956) (lf 51129505521677) (lf 51129505521677)) (lf 8523341871) (lf 8855504637150434525356) (lf 3506559)) (node (node (lf 123705863938201) (lf 8707601870102859120652) (lf 123705863938201) (lf 123705863938201)) (lf 1679501) (lf 17249018041) (lf 1008913530189774888))) (node (node (node (lf 1220741) (lf 1117019160754192486) (lf 1220741) (lf 1220741)) (node (lf 1071953480082833550) (lf 129752707727386) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 139103322218709) (lf 141304358969537)) (node (node (lf 5838725143) (lf 139650862661696) (lf 5838725143) (lf 5838725143)) (node (lf 16711622809) (lf 129754989428796) (lf 16711622809) (lf 16711622809)) (lf 1099008066820260004) (lf 3260741)) (node (node (lf 103914654638221) (lf 9371972904725949218860) (lf 103914654638221) (lf 103914654638221)) (lf 70922862567457) (lf 9372026984762366017742) (lf 12483387450)) (node (node (lf 99517413531813) (lf 8117414146134136815628) (lf 99517413531813) (lf 99517413531813)) (lf 16107815116) (lf 70926889492573) (lf 864790093830291508))) (node (node (node (lf 92369178378372) (lf 136349911810076) (lf 92369178378372) (lf 92369178378372)) (node (lf 132504104607919) (lf 90170691190816) (lf 132504104607919) (lf 132504104607919)) (lf 140202833862875) (lf 3416479)) (node (node (lf 1253527) (lf 139654083887216) (lf 1253527) (lf 1253527)) (node (lf 33539064438813) (lf 120958090969136) (lf 33539064438813) (lf 33539064438813)) (lf 843817) (lf 3342685)) (node (node (lf 52228882915343) (lf 8412724209487914467392) (lf 52228882915343) (lf 52228882915343)) (lf 141300197695649) (lf 17248952557) (lf 16644137080)) (node (node (lf 15503515811) (lf 5903651739295679725588) (lf 15503515811) (lf 15503515811)) (lf 14295916693) (lf 139104664527037) (lf 1026926277485690944))) (node (node (node (lf 918828891447050372) (lf 136350717116456) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1098981675520925844) (lf 140748226822176) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 15101321437) (lf 3424537)) (node (node (lf 8043618172539877081226) (lf 8486276978811053899804) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472877) (lf 9445804943405474496604) (lf 139101174472877) (lf 139101174472877)) (lf 16846266603) (lf 3309935)) (node (node (lf 8191210140077751713934) (lf 6936669403027247153164) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1679555) (lf 8121131061) (lf 963856091493089308)) (node (node (lf 26941055082509) (lf 8707601874500905631764) (lf 26941055082509) (lf 26941055082509)) (lf 15101255833) (lf 140204578824383) (lf 1135023663659057236)))) (node (node (node (node (lf 1335435) (lf 1144037463741677664) (lf 1335435) (lf 1335435)) (node (lf 1062952877965025420) (lf 130851816718356) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14967070875) (lf 70926889525345)) (node (node (lf 99516339658901) (lf 136351522422836) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120705081) (lf 8781713118765142343716) (lf 8120705081) (lf 8120705081)) (lf 8634112179769926238370) (lf 3506487)) (node (node (lf 51131384569877) (lf 8412553061706957799468) (lf 51131384569877) (lf 51131384569877)) (lf 12953575583) (lf 69826572574767) (lf 13087473688)) (node (node (lf 1008911880453079196) (lf 1146892) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 7449862223) (lf 8523833403) (lf 1116999921246863400))) (node (node (node (lf 11074183301) (lf 1135039060579942512) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622121) (lf 8191147086930162090010) (lf 35737416622121) (lf 35737416622121)) (lf 8265136760400524181660) (lf 141304224751857)) (node (node (lf 14429642899) (lf 125359358771296) (lf 14429642899) (lf 14429642899)) (node (lf 105016045559963) (lf 1933420) (lf 105016045559963) (lf 105016045559963)) (lf 15503999142) (lf 3195211)) (node (node (lf 121506572181645) (lf 7084387489496965791790) (lf 121506572181645) (lf 121506572181645)) (lf 96718788228421268288241712) (lf 1974385) (lf 14228217940)) (node (node (lf 6641602578041397330052) (lf 129751768203276) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1728595) (lf 114852675792889672658419772) (lf 1080971125033140276))) (node (node (node (lf 122891) (lf 105563719991326) (lf 122891) (lf 122891)) (node (lf 132504104607913) (lf 1310752) (lf 132504104607913) (lf 132504104607913)) (lf 9371954918371161194702) (lf 3195149)) (node (node (lf 1253525) (lf 7084324427007554584600) (lf 1253525) (lf 1253525)) (node (lf 95509714830349899919622172) (lf 8781641067768174051376) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 991333) (lf 3440993)) (node (node (lf 122606352326799) (lf 5682263784414951669772) (lf 122606352326799) (lf 122606352326799)) (lf 9445602264933595545760) (lf 1666398940121808978) (lf 17046790270)) (node (node (lf 1384489) (lf 8191048004439824875540) (lf 1384489) (lf 1384489)) (lf 134705007206549) (lf 9445872513900345131196) (lf 1135012668542779456))) (node (node (node (lf 9961593097067773902854) (lf 117659287601196) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 516119) (lf 1343524) (lf 516119) (lf 516119)) (lf 17248821471) (lf 3277083)) (node (node (lf 33537319477275) (lf 7822284265248361283614) (lf 33537319477275) (lf 33537319477275)) (lf 139100905971869) (lf 68726792478765) (lf 3408249)) (node (node (lf 53328528793629) (lf 87970325725196) (lf 53328528793629) (lf 53328528793629)) (lf 1695939) (lf 7852433461) (lf 1144000076588236828)) (node (node (lf 59926672416781) (lf 103364025614356) (lf 59926672416781) (lf 59926672416781)) (lf 16711852185) (lf 1153061709118423230) (lf 1008923973604081750))))) (node (node (node (node (node (lf 155655) (lf 1080981571400237142) (lf 155655) (lf 155655)) (node (lf 103915728511141) (lf 130851816718356) (lf 103915728511141) (lf 103915728511141)) (lf 136354475966616) (lf 70927023841377)) (node (node (lf 927837190347636870) (lf 138550008840236) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1564839) (lf 8191147092427720228900) (lf 1564839) (lf 1564839)) (lf 1843421) (lf 3178789)) (node (node (lf 33537051025421) (lf 8486529186987256873000) (lf 33537051025421) (lf 33537051025421)) (lf 1564735) (lf 13429788193594314407980) (lf 3219847)) (node (node (lf 10625612834976808796184) (lf 8191075021639542636556) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1925315) (lf 16980549861) (lf 1080971123556745246))) (node (node (node (lf 7158066364012550996100) (lf 1117018061242564708) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060943) (lf 8117288053041151606810) (lf 61026184060943) (lf 61026184060943)) (lf 68725987057749) (lf 70926084087873)) (node (node (lf 7822122132367603810436) (lf 136351925076026) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622745) (lf 122057602613296) (lf 12416622745) (lf 12416622745)) (lf 7315693605) (lf 3326269)) (node (node (lf 86322065875085) (lf 9298023798844391161900) (lf 86322065875085) (lf 86322065875085)) (lf 12819226783) (lf 140203907735787) (lf 11275427880)) (node (node (lf 29140078370853) (lf 140746884644876) (lf 29140078370853) (lf 29140078370853)) (lf 1695887) (lf 17114816747) (lf 1026915282369413164))) (node (node (node (lf 1237127) (lf 1144052856904466556) (lf 1237127) (lf 1237127)) (node (lf 11216124835161333678120) (lf 129752707727386) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 1826911) (lf 141303956250849)) (node (node (lf 1253401) (lf 131956697071716) (lf 1253401) (lf 1253401)) (node (lf 137451571470490) (lf 140752253354076) (lf 137451571470490) (lf 137451571470490)) (lf 843877) (lf 3359063)) (node (node (lf 8117414155484147122316) (lf 8412580087702768582708) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 141300197744801) (lf 70926084202545) (lf 15033983072)) (node (node (lf 6912548903) (lf 5903624714399380570126) (lf 6912548903) (lf 6912548903)) (lf 8043744303020015894674) (lf 139105067180253) (lf 864793392365174842))) (node (node (node (lf 1155085) (lf 136350046027806) (lf 1155085) (lf 1155085)) (node (lf 11363716799950966136852) (lf 96767761055776) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 70925010329693) (lf 3162383)) (node (node (lf 85232590831888008332066826) (lf 9297996766251510611992) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139100906021045) (lf 140752253354076) (lf 139100906021045) (lf 139100906021045)) (lf 991273) (lf 3244397)) (node (node (lf 122608365592731) (lf 8117234002149041668108) (lf 122608365592731) (lf 122608365592731)) (lf 1859779) (lf 2056403) (lf 1080971123154092056)) (node (node (lf 11879653543) (lf 8117288049742616723476) (lf 11879653543) (lf 11879653543)) (lf 188022797295638) (lf 2089087) (lf 1026937272601968724)))) (node (node (node (node (lf 1335429) (lf 1144031966183538774) (lf 1335429) (lf 1335429)) (node (lf 130304007577741) (lf 8191147083631627206676) (lf 130304007577741) (lf 130304007577741)) (lf 6376087579) (lf 70927023808577)) (node (node (lf 10403094675) (lf 126455514972206) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 8707709969688055742500) (lf 1515577) (lf 1515577)) (lf 15101304993) (lf 3326257)) (node (node (lf 33537319477269) (lf 6862999537914772619308) (lf 33537319477269) (lf 33537319477269)) (lf 8523358271) (lf 132507057823917) (lf 3383707)) (node (node (lf 106113677910169) (lf 6493992581253686394892) (lf 106113677910169) (lf 106113677910169)) (lf 8634058124478226382986) (lf 2039929) (lf 878296496611885096))) (node (node (node (lf 172037) (lf 1144039659006836836) (lf 172037) (lf 172037)) (node (lf 131404458745999) (lf 1261594) (lf 131404458745999) (lf 131404458745999)) (lf 12839492372788973043740) (lf 141304359002337)) (node (node (lf 7822230220957885309060) (lf 131954281152576) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711688377) (lf 1540156) (lf 16711688377) (lf 16711688377)) (lf 1099008066820260004) (lf 3547567)) (node (node (lf 121506572230797) (lf 8412724198492798189612) (lf 121506572230797) (lf 121506572230797)) (lf 1581121) (lf 140203907735727) (lf 11678081070)) (node (node (lf 88255274414894044227608580) (lf 8707655913298387664908) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 16175079629) (lf 16846119099) (lf 1144008872681259052))) (node (node (node (lf 92369178378372) (lf 123155772080156) (lf 92369178378372) (lf 92369178378372)) (node (lf 132503030849709) (lf 8781650062872800903194) (lf 132503030849709) (lf 132503030849709)) (lf 69825364451359) (lf 9482770506747171569856)) (node (node (lf 1261038684137005078) (lf 139653412798566) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 33539064504365) (lf 130857722298476) (lf 33539064504365) (lf 33539064504365)) (lf 7584145449) (lf 3195229)) (node (node (lf 52229017165851) (lf 8486367067296275890234) (lf 52229017165851) (lf 52229017165851)) (lf 141300197728433) (lf 16175194349) (lf 15436636262)) (node (node (lf 11342766215) (lf 1163278) (lf 11342766215) (lf 11342766215)) (lf 7852433429) (lf 141304224719037) (lf 954870336271843392))) (node (node (node (lf 9887652997285959254020) (lf 105564391079976) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702859460757) (lf 120957017227296) (lf 134702859460757) (lf 134702859460757)) (lf 1585337444088922204) (lf 3326223)) (node (node (lf 6862900449933387776138) (lf 6641602571436743295004) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557138589) (lf 130857722298476) (lf 106115557138589) (lf 106115557138589)) (lf 8255283307) (lf 3162479)) (node (node (lf 8191210140627843104918) (lf 5903651734897633214476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 876635) (lf 8389599349) (lf 711654512359882780)) (node (node (lf 828759099802173604) (lf 90169885884436) (lf 828759099802173604) (lf 828759099802173604)) (lf 15101255893) (lf 14093884496544365527102) (lf 1080980468130512980)))) (node (node (node (node (lf 1335431) (lf 1080987068958376032) (lf 1335431) (lf 1335431)) (node (lf 130304812884109) (lf 120956211920916) (lf 130304812884109) (lf 130304812884109)) (lf 14832853147) (lf 70926889590897)) (node (node (lf 46732801155093) (lf 125356405981236) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639541) (lf 8707854084876131860516) (lf 8120639541) (lf 8120639541)) (lf 17248821409) (lf 3359031)) (node (node (lf 51131384602653) (lf 8412526040109193527340) (lf 51131384602653) (lf 51131384602653)) (lf 8523341855) (lf 9298240007368015970476) (lf 3178881)) (node (node (lf 123708011454621) (lf 9445471633052583362572) (lf 123708011454621) (lf 123708011454621)) (lf 14832738445) (lf 140754200461496) (lf 1026927928699289640))) (node (node (node (lf 1351813) (lf 1117019164512288870) (lf 1351813) (lf 1351813)) (node (lf 1071961176731410574) (lf 140747824168986) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 139103322218653) (lf 141304358904033)) (node (node (lf 10268893331) (lf 131955623329876) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 140750105870396) (lf 1531963) (lf 1531963)) (lf 134156258156708) (lf 3293509)) (node (node (lf 121506840682637) (lf 9298276000423524368428) (lf 121506840682637) (lf 121506840682637)) (lf 35737953509409) (lf 8855513644349823500462) (lf 13087752250)) (node (node (lf 125905692598437) (lf 8707709956493916209164) (lf 125905692598437) (lf 125905692598437)) (lf 131956429406412) (lf 70926889492541) (lf 1026919680415924276))) (node (node (node (lf 11275534470) (lf 138548935098396) (lf 11275534470) (lf 11275534470)) (node (lf 106114751766697) (lf 8117306070738196004896) (lf 106114751766697) (lf 106114751766697)) (lf 140202833862815) (lf 3449251)) (node (node (lf 10805780629) (lf 138555109113976) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860061) (lf 122057602613296) (lf 68723570860061) (lf 68723570860061)) (lf 8121098341) (lf 3162463)) (node (node (lf 105014166282395) (lf 9298185939426093072448) (lf 105014166282395) (lf 105014166282395)) (lf 141300197630113) (lf 16175177905) (lf 16644595832)) (node (node (lf 15503581351) (lf 6936669407425293664276) (lf 15503581351) (lf 15503581351)) (lf 121510330785941) (lf 139104664395965) (lf 1026927930309902400))) (node (node (node (lf 918828892453707914) (lf 138549740404776) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1098979476296204436) (lf 8781650066171335786528) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 15101321437) (lf 3522841)) (node (node (lf 1286173) (lf 9150359765465805717532) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 8781713150650979549278) (lf 139101174472861) (lf 139101174472861)) (lf 16040943843) (lf 3391859)) (node (node (lf 1318945) (lf 8117261023746805940236) (lf 1318945) (lf 1318945)) (lf 1794253) (lf 8389566549) (lf 1008913529384468508)) (node (node (lf 59926672416805) (lf 8781388850795878055956) (lf 59926672416805) (lf 59926672416805)) (lf 16711868569) (lf 140203773386943) (lf 1135023667417153620)))) (node (node (node (node (lf 1597579) (lf 1035953267949748324) (lf 1597579) (lf 1597579)) (node (lf 1062952877763625100) (lf 140747421515796) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 14698569883) (lf 70926889525313)) (node (node (lf 117108525703317) (lf 138550545711156) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639529) (lf 9445795905419894161444) (lf 8120639529) (lf 8120639529)) (lf 1876069) (lf 3359035)) (node (node (lf 51131384569869) (lf 9297996777246626889772) (lf 51131384569869) (lf 51131384569869)) (lf 17114341567) (lf 69826438324271) (lf 10470121500)) (node (node (lf 1008911880453079192) (lf 120955675049996) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 6375989263) (lf 17114833147) (lf 1135014319756378152))) (node (node (node (lf 1105927) (lf 1144046259834699888) (lf 1105927) (lf 1105927)) (node (lf 62126769446953) (lf 103364428267546) (lf 62126769446953) (lf 62126769446953)) (lf 9298167940976811344028) (lf 141304224751841)) (node (node (lf 10671546503) (lf 131956428636256) (lf 10671546503) (lf 10671546503)) (node (lf 138001394393243) (lf 1949806) (lf 138001394393243) (lf 138001394393243)) (lf 15973802150) (lf 3260747)) (node (node (lf 121508719730837) (lf 7084387492795500675124) (lf 121508719730837) (lf 121508719730837)) (lf 96718788228421268288241696) (lf 7584211053) (lf 14228676692)) (node (node (lf 8412490009117514285188) (lf 8191345237617185357836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5839167571) (lf 114852675792889672658288700) (lf 1116991672963498036))) (node (node (node (lf 221195) (lf 117658348077086) (lf 221195) (lf 221195)) (node (lf 1080969475564880044) (lf 120957017227296) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 8265145767599913156766) (lf 3244301)) (node (node (lf 1319065) (lf 8264916047727113371672) (lf 1319065) (lf 1319065)) (node (lf 95509714830349899516968988) (lf 120958896275516) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 8120999977) (lf 3490145)) (node (node (lf 122608365609119) (lf 5903624713299868942348) (lf 122608365609119) (lf 122608365609119)) (lf 9445602264933595480224) (lf 2056437) (lf 17047249022)) (node (node (lf 3288670245) (lf 6051252713483388846100) (lf 3288670245) (lf 3288670245)) (lf 1098999269653364884) (lf 9445872513900345000124) (lf 1135014321366990912))) (node (node (node (lf 9961593105863866925062) (lf 123156845821996) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1396149973103722518) (lf 120957285662756) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 15101321377) (lf 3326235)) (node (node (lf 51129505521691) (lf 8412580075608140677150) (lf 51129505521691) (lf 51129505521691)) (lf 139100905906333) (lf 68727060930605) (lf 3424633)) (node (node (lf 35736342749209) (lf 6493974566855176880140) (lf 35736342749209) (lf 35736342749209)) (lf 1794255) (lf 16980582645) (lf 864777999202385950)) (node (node (lf 33538124849165) (lf 1212436) (lf 33538124849165) (lf 33538124849165)) (lf 16711950489) (lf 1153061708313116862) (lf 1026938372113596502))))) (node (node (node (node (node (lf 1106053) (lf 1135024763170685014) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 140747421515796) (lf 97318390243469) (lf 97318390243469)) (lf 1794139) (lf 70927023841345)) (node (node (lf 927837191354310794) (lf 139649520484396) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1564823) (lf 8707655926492527198244) (lf 1564823) (lf 1564823)) (lf 17248821469) (lf 3178801)) (node (node (lf 51129237069837) (lf 9150611973642008690728) (lf 51129237069837) (lf 51129237069837)) (lf 4362592315) (lf 13429788191944845590572) (lf 3375485)) (node (node (lf 10625756950164884652056) (lf 8707583855704349605900) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1925339) (lf 16980549845) (lf 1116979578335592478))) (node (node (node (lf 1409392645) (lf 1117018065000661092) (lf 1409392645) (lf 1409392645)) (node (lf 131403519221927) (lf 8117306067439661121562) (lf 131403519221927) (lf 131403519221927)) (lf 12839492374438441861204) (lf 116061638510497148122693696)) (node (node (lf 7822230220957885309074) (lf 123158187999296) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622837) (lf 129754184122416) (lf 16711622837) (lf 16711622837)) (lf 130307497681061) (lf 3350935)) (node (node (lf 103914386186389) (lf 9371810775139363586092) (lf 103914386186389) (lf 103914386186389)) (lf 17114325167) (lf 140203907735783) (lf 13087604776)) (node (node (lf 55528357437477) (lf 6936768482219049484300) (lf 55528357437477) (lf 55528357437477)) (lf 16040845519) (lf 17114816731) (lf 1026927928967725100))) (node (node (node (lf 1368199) (lf 131951596797976) (lf 1368199) (lf 1368199)) (node (lf 11216124835161333661736) (lf 130852219371546) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 69825498701911) (lf 141303956250817)) (node (node (lf 1261025489527685140) (lf 136354743648356) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1548349) (lf 129757271130206) (lf 1548349) (lf 1548349)) (lf 6913040425) (lf 3408215)) (node (node (lf 8117414157133615890572) (lf 8486367063997741006900) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557171377) (lf 8657969261) (lf 15301959780)) (node (node (lf 6912598055) (lf 6493947546356924235790) (lf 6912598055) (lf 6912598055)) (lf 1744981) (lf 139105067180221) (lf 1080971125435793466))) (node (node (node (lf 1206980094170578948) (lf 139648580960286) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11363716797751741415444) (lf 8117360113933724549152) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 53332690051105) (lf 3211535)) (node (node (lf 87421711769747) (lf 6346391615862070296604) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916399599773) (lf 129757271130206) (lf 103916399599773) (lf 103916399599773)) (lf 1925227) (lf 3260781)) (node (node (lf 122608365592719) (lf 8191020978444014092300) (lf 122608365592719) (lf 122608365592719)) (lf 827477) (lf 1859795) (lf 1134990678310223896)) (node (node (lf 11879653541) (lf 8191075026037589147668) (lf 11879653541) (lf 11879653541)) (lf 14967038163) (lf 70927023726687) (lf 1026937276360065108)))) (node (node (node (node (lf 1597573) (lf 1026943869671735392) (lf 1597573) (lf 1597573)) (node (lf 103915460010125) (lf 8781442893991406600212) (lf 103915460010125) (lf 103915460010125)) (lf 14967087323) (lf 70927023743073)) (node (node (lf 14161191059) (lf 131953073193006) (lf 14161191059) (lf 14161191059)) (node (lf 4362543157) (lf 122056797306916) (lf 4362543157) (lf 4362543157)) (lf 2105569) (lf 3375413)) (node (node (lf 51129505521685) (lf 7084360466799689891884) (lf 51129505521685) (lf 51129505521685)) (lf 4228341807) (lf 139104396091565) (lf 3408255)) (node (node (lf 123708011454623) (lf 6936714439023520940044) (lf 123708011454623) (lf 123708011454623)) (lf 1810637) (lf 1693423836756607032) (lf 878300894658461736))) (node (node (node (lf 303109) (lf 1144039662764933220) (lf 303109) (lf 303109)) (node (lf 855780697969049742) (lf 120956614574106) (lf 855780697969049742) (lf 855780697969049742)) (lf 12839492374438441811996) (lf 141304359002305)) (node (node (lf 2080579607) (lf 136352327729216) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 120958896275516) (lf 12416524441) (lf 12416524441)) (lf 129757741858980) (lf 3178821)) (node (node (lf 88521223348365) (lf 8486529189186280128556) (lf 88521223348365) (lf 88521223348365)) (lf 35738221944865) (lf 140203773485231) (lf 12080734260)) (node (node (lf 95119098552483) (lf 8781442889593360089100) (lf 95119098552483) (lf 95119098552483)) (lf 131956429406412) (lf 9372081034554964132026) (lf 1026927929101942830))) (node (node (node (lf 10201645188) (lf 125354795368476) (lf 10201645188) (lf 10201645188)) (node (lf 106114751783081) (lf 9445732849527552720922) (lf 106114751783081) (lf 106114751783081)) (lf 69825364418591) (lf 9482770506746634698944)) (node (node (lf 1261038684137005076) (lf 136355548954736) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 33539064504349) (lf 140753327095916) (lf 33539064504349) (lf 33539064504349)) (lf 991335) (lf 3277149)) (node (node (lf 18144022421519) (lf 9371810782835944980538) (lf 18144022421519) (lf 18144022421519)) (lf 141300197728417) (lf 17248952559) (lf 16107266160)) (node (node (lf 15503532199) (lf 8191147080333092323342) (lf 15503532199) (lf 15503532199)) (lf 12544308438262509879316) (lf 141304224522429) (lf 963875882702389312))) (node (node (node (lf 774704907278172292) (lf 125355600674856) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322458773) (lf 122056528871456) (lf 134702322458773) (lf 134702322458773)) (lf 12987084341976450695200) (lf 3277077)) (node (node (lf 8043492070650799079562) (lf 6862963500321660567580) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472885) (lf 140753327095916) (lf 139101174472885) (lf 139101174472885)) (lf 16040960235) (lf 3211631)) (node (node (lf 8191210140627843104910) (lf 84671790792716) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1486246157188972554) (lf 8121131109) (lf 810733704162213916)) (node (node (lf 1417261) (lf 8117306064141126238228) (lf 1417261) (lf 1417261)) (lf 16711868629) (lf 141304358887647) (lf 1080980471888609364)))) (node (node (node (node (lf 1597575) (lf 1135030260728823904) (lf 1597575) (lf 1597575)) (node (lf 1062952877965025444) (lf 122055723565076) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 14967070931) (lf 70926889590881)) (node (node (lf 46732801187861) (lf 126455917625396) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543145) (lf 8781641061171104284708) (lf 4362543145) (lf 4362543145)) (lf 15504023779) (lf 3408183)) (node (node (lf 33537050976269) (lf 9297969755648862617644) (lf 33537050976269) (lf 33537050976269)) (lf 12953575611) (lf 9298226494919463764140) (lf 3277185)) (node (node (lf 123708011454617) (lf 96766418878476) (lf 123708011454617) (lf 123708011454617)) (lf 15906480269) (lf 2056315) (lf 1035935127954047016))) (node (node (node (lf 10000375941) (lf 1144040762276560998) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664227982) (lf 96767358402586) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 139103053717661) (lf 141304358904001)) (node (node (lf 10671562903) (lf 123159664394326) (lf 10671562903) (lf 10671562903)) (node (lf 1414197357364871227) (lf 1802332) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 15973802210) (lf 3342661)) (node (node (lf 121508719763613) (lf 9372062976718496792620) (lf 121508719763613) (lf 121508719763613)) (lf 70922862469153) (lf 9372026984762365821102) (lf 12886040640)) (node (node (lf 125906229469349) (lf 120955675049996) (lf 125906229469349) (lf 125906229469349)) (lf 16107962574) (lf 70926889361469) (lf 1026927929504596020))) (node (node (node (lf 11275534468) (lf 139648446742556) (lf 11275534468) (lf 11275534468)) (node (lf 132503030833321) (lf 8707601881097975398432) (lf 132503030833321) (lf 132503030833321)) (lf 140202699612319) (lf 3383707)) (node (node (lf 10805780629) (lf 139654620758136) (lf 10805780629) (lf 10805780629)) (node (lf 68723839311925) (lf 129754184122416) (lf 68723839311925) (lf 68723839311925)) (lf 925797) (lf 3318163)) (node (node (lf 122606352326811) (lf 9298194946625347829824) (lf 122606352326811) (lf 122606352326811)) (lf 7121298999747529801888) (lf 17248952497) (lf 16912572540)) (node (node (lf 15503515783) (lf 84672327663636) (lf 15503515783) (lf 15503515783)) (lf 14832803989) (lf 139104127525053) (lf 1080971125838446656))) (node (node (node (lf 7527046286980775231620) (lf 105564659515436) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 516153) (lf 96768029491236) (lf 516153) (lf 516153)) (lf 141302345490653) (lf 3162395)) (node (node (lf 18143888236565) (lf 9297933718055750565916) (lf 18143888236565) (lf 18143888236565)) (lf 103915996946589) (lf 16846282987) (lf 3252619)) (node (node (lf 18144022470681) (lf 8191048000041778364428) (lf 18144022470681) (lf 18144022470681)) (lf 1925325) (lf 8389566517) (lf 1080971123422527516)) (node (node (lf 33538393350157) (lf 9445471637450629873684) (lf 33538393350157) (lf 33538393350157)) (lf 16711950549) (lf 1153061709118554334) (lf 1144030862913814612)))) (node (node (node (node (lf 1335443) (lf 1035953271707844708) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488437388) (lf 8781641052375011262484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 16846119067) (lf 70926889394241)) (node (node (lf 117110136316053) (lf 125356808634426) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639513) (lf 103365904662576) (lf 8120639513) (lf 8120639513)) (lf 893029) (lf 3391803)) (node (node (lf 88521223397525) (lf 8265006130714777223212) (lf 88521223397525) (lf 88521223397525)) (lf 12819325103) (lf 69826438291503) (lf 13087506460)) (node (node (lf 1008911880453062808) (lf 122055186694156) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 7449731087) (lf 16980599019) (lf 1144021519011135528))) (node (node (node (lf 1543626759) (lf 1135043458626453624) (lf 1543626759) (lf 1543626759)) (node (lf 11215908654132681343016) (lf 8117414153830718210074) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 9298167940976811278492) (lf 141304224751809)) (node (node (lf 14429708439) (lf 136354475212896) (lf 14429708439) (lf 14429708439)) (node (lf 104466222637210) (lf 2097280) (lf 104466222637210) (lf 104466222637210)) (lf 130857387704486) (lf 3293515)) (node (node (lf 121508719730829) (lf 7896044232040197341236) (lf 121508719730829) (lf 121508719730829)) (lf 106115691421873) (lf 70926084202605) (lf 14362435670)) (node (node (lf 8412526037914533249156) (lf 9445723834631716569100) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14430150867) (lf 141304224768237) (lf 1135014320561684532))) (node (node (node (lf 1155211) (lf 123155906297886) (lf 1155211) (lf 1155211)) (node (lf 1080969475564880040) (lf 122056528871456) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 9371954918371161129118) (lf 3260685)) (node (node (lf 12416458905) (lf 8264925054926368129048) (lf 12416458905) (lf 12416458905)) (node (lf 106115557187765) (lf 8781641074365243818044) (lf 106115557187765) (lf 106115557187765)) (lf 827433) (lf 3514795)) (node (node (lf 87421577519247) (lf 81373255860236) (lf 87421577519247) (lf 87421577519247)) (lf 9445602264933327044768) (lf 2007267) (lf 954870333587488792)) (node (node (lf 3825606697) (lf 6493974571253223391252) (lf 3825606697) (lf 3825606697)) (lf 1761367) (lf 9445872513899808129212) (lf 1144021520621748288))) (node (node (node (lf 9961593105864873598986) (lf 125355869110316) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1564857) (lf 122056797306916) (lf 1564857) (lf 1564857)) (lf 17248821471) (lf 3178785)) (node (node (lf 15944730714125) (lf 9298023791147809767454) (lf 15944730714125) (lf 15944730714125)) (lf 9298023808194401697964) (lf 68726792429613) (lf 3449251)) (node (node (lf 53328528793625) (lf 6936696424625011425292) (lf 53328528793625) (lf 53328528793625)) (lf 1925327) (lf 16712114405) (lf 954870333990141982)) (node (node (lf 59927477723173) (lf 120956211920916) (lf 59927477723173) (lf 59927477723173)) (lf 123159665344664) (lf 2105473) (lf 1026938375871692886))))) (node (node (node (node (node (lf 1138821) (lf 1135024766928781398) (lf 1138821) (lf 1138821)) (node (lf 103915728511117) (lf 96766955749396) (lf 103915728511117) (lf 103915728511117)) (lf 6376104027) (lf 70927023808625)) (node (node (lf 1204243) (lf 105564793733166) (lf 1204243) (lf 1204243)) (node (lf 1368215) (lf 8781442902787499622436) (lf 1368215) (lf 1368215)) (lf 15101304993) (lf 3211569)) (node (node (lf 51131384569883) (lf 9150620980841263448104) (lf 51131384569883) (lf 51131384569883)) (lf 4362592303) (lf 13429788193594314358828) (lf 3416479)) (node (node (lf 10625756967207516225564) (lf 9445453618654073847820) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1794187) (lf 16980549813) (lf 1134993976845107230))) (node (node (node (lf 2483134469) (lf 1135032459752079460) (lf 2483134469) (lf 2483134469)) (node (lf 131404458762415) (lf 8707601877799440515098) (lf 131404458762415) (lf 131404458762415)) (lf 12839366271999406669852) (lf 141304359002361)) (node (node (lf 7822230218758660702340) (lf 125357211287616) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526441) (lf 130853695766576) (lf 12953526441) (lf 12953526441)) (lf 134706081079461) (lf 3375425)) (node (node (lf 121506572230805) (lf 8265096202707324796972) (lf 121506572230805) (lf 121506572230805)) (lf 17114325151) (lf 132507192058031) (lf 11543863340)) (node (node (lf 55528894308389) (lf 8117360102938608271372) (lf 55528894308389) (lf 55528894308389)) (lf 14966972559) (lf 17114816699) (lf 1035935128222482476))) (node (node (node (lf 10134610055) (lf 94568469331996) (lf 10134610055) (lf 10134610055)) (node (lf 97318524526761) (lf 140747824168986) (lf 97318524526761) (lf 97318524526761)) (lf 53332690001951) (lf 141303956119745)) (node (node (lf 10330428900450345598996) (lf 138553766936676) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026805) (lf 130856782774366) (lf 35738222026805) (lf 35738222026805)) (lf 8121098343) (lf 3490135)) (node (node (lf 1302559) (lf 7896071256936496496698) (lf 1302559) (lf 1302559)) (lf 106115557171361) (lf 7584194609) (lf 15302418532)) (node (node (lf 11342766243) (lf 84671925010446) (lf 11342766243) (lf 11342766243)) (lf 5704933397) (lf 139105067049149) (lf 1144016569262653498))) (node (node (node (lf 1206988890263601156) (lf 98967321215016) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 103916265447573) (lf 103364830920736) (lf 103916265447573) (lf 103916265447573)) (lf 70925010329633) (lf 3260687)) (node (node (lf 102815008792731) (lf 7084261378811794538524) (lf 102815008792731) (lf 102815008792731)) (node (lf 139100906021037) (lf 130856782774366) (lf 139100906021037) (lf 139100906021037)) (lf 7449976939) (lf 3309933)) (node (node (lf 7010483411371519295630) (lf 8781316788803793485836) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 178127595274244) (lf 137455329886418) (lf 1135014318682636312)) (node (node (lf 12416524453) (lf 8781370836397368541204) (lf 12416524453) (lf 12416524453)) (lf 14967038103) (lf 14093889002893577404478) (lf 1035944471856726100)))) (node (node (node (node (lf 1138823) (lf 1026943873429831776) (lf 1138823) (lf 1138823)) (node (lf 130304812884133) (lf 8117414150532183326740) (lf 130304812884133) (lf 130304812884133)) (lf 14832853203) (lf 70927023743041)) (node (node (lf 1220629) (lf 136351119769646) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 140748495257636) (lf 3825639465) (lf 3825639465)) (lf 1843361) (lf 3391797)) (node (node (lf 33537319477261) (lf 7822230229749414133804) (lf 33537319477261) (lf 33537319477261)) (lf 8523341883) (lf 9298240007368016167116) (lf 3441023)) (node (node (lf 106113677893785) (lf 8191093036038052151308) (lf 106113677893785) (lf 106113677893785)) (lf 1941709) (lf 17249018101) (lf 954870334661230632))) (node (node (node (lf 1155205) (lf 1080990367493259366) (lf 1155205) (lf 1155205)) (node (lf 1071961176731410598) (lf 122056126218266) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 121510733455517) (lf 141304358969585)) (node (node (lf 5838675991) (lf 138551351017536) (lf 5838675991) (lf 5838675991)) (node (lf 16711622825) (lf 122058407919676) (lf 16711622825) (lf 16711622825)) (lf 134155788370084) (lf 3227973)) (node (node (lf 103914654638229) (lf 9150611975841031946284) (lf 103914654638229) (lf 103914654638229)) (lf 70922862567473) (lf 140203773255855) (lf 13087703092)) (node (node (lf 99517413499043) (lf 103363488743436) (lf 99517413499043) (lf 99517413499043)) (lf 15034073292) (lf 2072701) (lf 1080971124630487086))) (node (node (node (lf 11275387012) (lf 126454307012636) (lf 11275387012) (lf 11275387012)) (node (lf 132503030849705) (lf 6493992592248802672672) (lf 132503030849705) (lf 132503030849705)) (lf 105785658228184424664121374) (lf 9482770504547611443392)) (node (node (lf 10268893333) (lf 138554572243056) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860085) (lf 8707709976285125509168) (lf 68723570860085) (lf 68723570860085)) (lf 8121016361) (lf 3293533)) (node (node (lf 52229017165839) (lf 9298122885732774887482) (lf 52229017165839) (lf 52229017165839)) (lf 106115288670369) (lf 16175194289) (lf 16107724912)) (node (node (lf 11745419427) (lf 8781650056275731136526) (lf 11745419427) (lf 11745419427)) (lf 14832804051) (lf 139104664527069) (lf 1008913531800387648))) (node (node (node (lf 918820095354028164) (lf 131952670539816) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1098981675520925860) (lf 129753110380576) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1585337444088922144) (lf 3375385)) (node (node (lf 8043618171440365453450) (lf 8412490002516081475612) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557073053) (lf 140753461313646) (lf 106115557073053) (lf 106115557073053)) (lf 15906726115) (lf 3285391)) (node (node (lf 8191210140627843072142) (lf 6493947545257412608012) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1695949) (lf 8121131093) (lf 864776899690758172)) (node (node (lf 33538393350181) (lf 8191093040436098662420) (lf 33538393350181) (lf 33538393350181)) (lf 16711950551) (lf 141304358756543) (lf 1117009265149542484)))) (node (node (node (node (lf 1204363) (lf 1135030264486920288) (lf 1204363) (lf 1204363)) (node (lf 1062946280693858444) (lf 129752305074196) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 16846151899) (lf 70926889590849)) (node (node (lf 83418980732527781374738436) (lf 131953475846196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362543129) (lf 8707863092075386617892) (lf 4362543129) (lf 4362543129)) (lf 15504007331) (lf 3424567)) (node (node (lf 51129237020685) (lf 7084387488397454164012) (lf 51129237020685) (lf 51129237020685)) (lf 12953575599) (lf 1957999) (lf 10201686040)) (node (node (lf 1008894837821505688) (lf 103363488743436) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1695823) (lf 8523849851) (lf 1080971124227833896))) (node (node (node (lf 11074117765) (lf 1117024662070427760) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 8117360110635189665818) (lf 1450033) (lf 1450033)) (lf 9298167940976811344076) (lf 141304358772929)) (node (node (lf 10671546515) (lf 139652339056726) (lf 10671546515) (lf 10671546515)) (node (lf 11585104751533025091610) (lf 1818718) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 130857387704486) (lf 3162443)) (node (node (lf 103914386137229) (lf 9372080991117006307372) (lf 103914386137229) (lf 103914386137229)) (lf 96716463925156082222497824) (lf 9372022478413690945710) (lf 13087801408)) (node (node (lf 99517413499013) (lf 122055186694156) (lf 99517413499013) (lf 99517413499013)) (lf 16107962572) (lf 68726792364093) (lf 1035926879670681652))) (node (node (node (lf 106507) (lf 95668115193886) (lf 106507) (lf 106507)) (node (lf 132504104607917) (lf 103364830920736) (lf 132504104607917) (lf 132504104607917)) (lf 140202699579551) (lf 3178765)) (node (node (lf 12416393365) (lf 139654889193596) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311917) (lf 130853695766576) (lf 68723839311917) (lf 68723839311917)) (lf 7584129065) (lf 3375457)) (node (node (lf 122606352326807) (lf 9150621013826612281444) (lf 122606352326807) (lf 122606352326807)) (lf 9445602264933595545776) (lf 1153054011731837104) (lf 16913031292)) (node (node (lf 8486285992611741450374) (lf 8117261028144852451348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 16443416725) (lf 9445872513900345131228) (lf 1116998270033264704))) (node (node (node (lf 1171471) (lf 116559775957036) (lf 1171471) (lf 1171471)) (node (lf 466967) (lf 103365099356196) (lf 466967) (lf 466967)) (lf 1843423) (lf 3195163)) (node (node (lf 18143888236557) (lf 8486285987109820284958) (lf 18143888236557) (lf 18143888236557)) (lf 139100905971885) (lf 1941613) (lf 3375481)) (node (node (lf 35736342749213) (lf 9445426597056309575692) (lf 35736342749213) (lf 35736342749213)) (lf 1679499) (lf 7852564533) (lf 1116978478823964700)) (node (node (lf 59927477755949) (lf 96766955749396) (lf 59927477755949) (lf 59927477755949)) (lf 15101239449) (lf 1153061709118554302) (lf 1144030866671910996)))) (node (node (node (node (lf 1597587) (lf 1080989264223535204) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 87971265249306) (lf 1433647) (lf 1433647)) (lf 9224371956933029675162) (lf 70926621089857)) (node (node (lf 117110136348821) (lf 126456320278586) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 1441840) (lf 12953526453) (lf 12953526453)) (lf 7315693605) (lf 3440955)) (node (node (lf 88521223397517) (lf 8412580083304722071596) (lf 88521223397517) (lf 88521223397517)) (lf 12819325087) (lf 110620845065368920025317422) (lf 10604339230)) (node (node (lf 15235063971) (lf 129751768203276) (lf 15235063971) (lf 15235063971)) (lf 1827023) (lf 16980599003) (lf 810742500255236140))) (node (node (node (lf 2617368583) (lf 1144050657881211000) (lf 2617368583) (lf 2617368583)) (node (lf 11216124826914795126824) (lf 120956614574106) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 9298154428528259072156) (lf 141304224686273)) (node (node (lf 14429642887) (lf 138553498501216) (lf 14429642887) (lf 14429642887)) (node (lf 137451705696443) (lf 122060555403356) (lf 137451705696443) (lf 137451705696443)) (lf 7584145509) (lf 3342667)) (node (node (lf 8117288054694580748428) (lf 8264979113515059462196) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 141300197744829) (lf 62129856946225) (lf 14362894422)) (node (node (lf 8412526040113556504708) (lf 9445732841830971326476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14698586323) (lf 141304224768221) (lf 1144013270727770164))) (node (node (node (lf 1171595) (lf 125354929586206) (lf 1171595) (lf 1171595)) (node (lf 1482805) (lf 130852622024736) (lf 1482805) (lf 1482805)) (lf 9371950412022486253726) (lf 3293453)) (node (node (lf 1515673) (lf 8486285983811285401624) (lf 1515673) (lf 1515673)) (node (lf 106115557187757) (lf 122060555403356) (lf 106115557187757) (lf 106115557187757)) (lf 991345) (lf 3178861)) (node (node (lf 122606218076311) (lf 6493920523659648335884) (lf 122606218076311) (lf 122606218076311)) (lf 9445602263833815416992) (lf 2007251) (lf 1026904287253135384)) (node (node (lf 97318121824421) (lf 6936696429023057936404) (lf 97318121824421) (lf 97318121824421)) (lf 1540282755446358038) (lf 9335178535360133824700) (lf 963886881576763476))) (node (node (node (lf 96217938911367) (lf 131952938975276) (lf 96217938911367) (lf 96217938911367)) (node (lf 1515687) (lf 129753378816036) (lf 1515687) (lf 1515687)) (lf 15101321377) (lf 3211553)) (node (node (lf 33537051025429) (lf 8412724190796216795166) (lf 33537051025429) (lf 33537051025429)) (lf 9298023808194401697948) (lf 13429788193594314408036) (lf 3539321)) (node (node (lf 53330676293663) (lf 87970325725196) (lf 53330676293663) (lf 53330676293663)) (lf 1695883) (lf 16712114389) (lf 1008893187278503966)) (node (node (lf 59926403915789) (lf 122055723565076) (lf 59926403915789) (lf 59926403915789)) (lf 136353804877976) (lf 70927023841401) (lf 1035945571368353878))))))
set_option maxRecDepth 524288 in
private def p15864 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x276404a82d113a20ffc0c8817300c2017c02e8809028204fc16282f905d2023c06780b10d1e2be40b3881f060615bc360860b0f621f0c13185990d220ad4329869e816305cc39e877701620174030813f011e050417c87c90f6215bc1dd83cd0ca21b141ef844d0d810646168818b13a20ffc4ec806100ba07340c880d9027d1a3e3bb877a839b062c168809513a20ffc15689d9070e0dfc00b8007039a09640ca835d06b60c6c18c82ed08be02a42b487710ef21dac2268a5c839b062c04a87850d1e07343ff84d90fa11e160c580950eef182c360c6c10d371a6c347c79f0d1d1b063cf84d910551a6e2928b2685a3276424782d08d1f133426c881a85a3276421883f70b0a062c04a89d10d36209c347882713a2005c00387510eb2182c39a880906b60bb4168871a8d3711dc4ec468f84b2144639a869b0ea1077e0e684b8812b1d344ec818b07120dfc1bb805f0fae02541fa85850862077c40244c9862e2cda168c0a10ad1077e2cd831b0bb6175c59b823305e21b0204ac18b0fae0a9c4ec8809002e001c04a859b06362cbc238847b06b206c617680a90ad21c6a04ac18b0fae0a9c4ec880907120ddc0308017000e274404a858705da203441184b704de028c0d881950a220d6c1ac85d903be0c642b084b905a2181c264409590121ddc030805f002e001c0548831090e11c40b480950c0e1a3c3fd8788812b018402f81690fde1eec3c280950ff520c600b8007101202a43bb848f0ad1201640287508eef1ddc30387789047160c15382ed036a09ba3ebc8230316274426f87d69047062c30f89d10992073426487ff09aa208a264c4c910612cde0e4824d045928a606d804c93b30dfc1bb83ae81ab035405049d1855e1f1a4e1c3250a651fd6153831b04b20d5a3dfc2af0b251b062998511039a1ffa347c7bf012a1fd2338c11912e515a62b48670879b018402e868f0d82098c1e682c5084205024e0c59b0be9209e2cd85f5160e175a0bbc1770e69207e3fa860b0f911fee030805d0ff6207c4b280f713b1207e030805f029e052c4e04569811e018402e856900c2017440f48098866064c404481f821203d40868972901b0bb414f858704e12026030805d1451201630387588d37182c3ac46558caa1a6c15a47fb80c2017c4e189e502a2274237bc70b0ded1fc6030805f08a605a2391c979133603ec4b6418b8316138c39147eb8a1a177237dc6fd0df51f9e24a84b48fc7160c2ed426580c209923e6c59b0bb11ede14f82708df31fec37c47b3816a0c9c0b3416d8632059a0b4c169050a05b22b4c569022e1b0e080896a8ce3018402e86c30ce1196632c867f8e0619fa3cfc5830a1212a42b085d68ebf274c0828a0e8ce3018402e86708d872cdc59c4671966e275a2b4c06100ba26044f180fd14450f7637e867084cb0c5415e418b8ea2062c39181bd09a21edc3d981d78afa1ffc13f8592837b160415285928317003c0038b451686164c2be857f0af6156c39188051012062c3f887e30c32180c3f587f5063617dc29284c50fcd062e39187cd1686164c2b4857d0af615fc00c825f000e06f4404880506ee0e1c21b855b051e0f7400b800f09ba209c30c8603103e20ac18d85f70bf21494295818b03ae029c3af828904ca2d043cf825706b90996057809304ca27b434684630caa1b0a402c805101313744064805900a187426e8826900b1f241b287d08d871b0c1ef48018cda19ba3ffc49509711aa635487fb8e0e1a3a3fcc5a70bf11a4e32a869304f51f363e68b430b251ece26e87b28f9b001c00787cd07e601423e6c57d0af6156c39187fb100a2d1c3fc861d0c32180c3e6880110120c6c26285f70a4a1ffa5a3c007001e2d161fd80509687001c158800f00a11f1e2bd85928f5704444e842d180c21de43c487ab05a21f1a514c2f302810b4607082d114512d0600b800f07ce055c060418b870e0dfc030805f00360064007800708b602cc0c58166967f018402e8017000e0bac053813e866f1a9c19b4b3d87f61d4259dc59b0bae08242ed4b3993a204444ac4b37966a256c07d8962966b041407b89e28f47169c2b3479f8f3e06940d187b28f3f1e8c0d3879e966703640284a7594ea2a940ff89949663080454e466d8e161b0a119c59b0bed08c611882830465025e04b86b10dde19b22f0c41301d917762f0855b0bb912de2d082c28957160c2ef8561095512ce2c285de895b074424b84b686bf12b42ae84b286b70d7c13e835a965f18dc18d85f8825b04b45954b2d81362cae02e803500dd1bd602e8211072a00dc03846e38dc61abe37a86ae82730e4c01a813900dd2ca615382ad033508161028070964f073425d40b3816a02cc22d838700452c9602f80829647009c0f88067164308fc343c6590e061a1a58fc54716392bf602e8afc963b12742804b1b8cba2c6637786cc962f13b41c54b158aa60eca11ac3a1074608d2589c54b09da1442588c22300f52c3e20c838a80cf015c033407b80b201ea586c53f0a012c2e13d868d0e161a4a584c1e5009d2c1e1c7854b160b0e841d84af9864e166c57c4b038cae198e380866296031c0433a4aff8dce1b5432f4afd872201c257dc3a301050ede1ba837d075d0ed61da836f076d1b6e36e86da87bf0eec1ef4af988a618ac2fc44bd83a612f257bc1cd096d2bd614682c70671) (q (ReplayFast.packedGroup 6 0x3c2076c06101d90f0e1b083c280e70174039407580ba01d2036c05d00d912661b184988103017c040471780be2bea038c05d00e101be02e806e81070ea4041470d87460e1a208c63913a104e602e813885f3015c07e808905f201aa207c411081d1bc636a86f08e171794290434f869e1c2602180450511015602e8393026600bc037405380a6001402a42298b6e10a2041c05f009208a4041440f881e159a326c67d030d16ee32685bb0c9d19de38186768d970074053467f8cfe1b2a35fc05f0832058435f47058e0a25f44b880fb13611c1638280f7022228f2382ca69020a288237bc1f9132d1bce19a85b1115d1b9e1b0838a8dc307e455846cd88ee2292362c47707591b0636686ef0d611afe076801101011a7e34f89bb020e25d234fc1030236292234ec5a50bf11a462db85028d1f1a1c122468b8d0e090233ac3190cea05ba344c31f058103e6344810f01f2044c4b946898d12046c083896a8d1326040818a228d03158427a84b90a6d19e623484288ceb0a041aa466187aa10da32ac56709e60d8c1c54649865a0902323c0db033518de352868a8ab31bcc2ac46338df61b62315c6750e021ab2314c1c9045d17b636f8b1c89e713d42798566810b017c04245eb865a061a2f0c02900ce197c36a86e71639172e20683cd0f9a11722e0c38d09160eba2ddc57b0bbd16e62d082be8adb0d8c2b3456b88c610a20d5c25f035514a615e819a81a7034c026452383ee07d44dc44758d4a19821f8c6ef0d010f3620685ed08ea11721c4c061011617821c3c05f008202021bfc49d09422a621bbc0f704ca022417c43438dde19e2181c5c10b96159a0edc1db16450b4e0c586ce857b0d0c1a882888303030c0c0805103b20912151c6d50d11099602b8025021201920e6c02500d62bfc280418b8daa1b9a0bcc5290a460e2a0bbc3210ff105d6151827082db15341d9416792f6041453240b18d7e0db204cc31f0579003e0ba87550132003c0b982f302ce0d6a04cc099001e05cc0bb80b102cf059c00781730c5a05b413241778316059e0ba87550132003c0b9864101630f3438f40998d1e026438d817905a611c43a040998d1e003c0ba809902e605b43aa82f30c5a0d6a04cc00f02ea20243aa400f82ea05cc1c3806106fe017c007809902d2073422c80b10fb220540bb88410c220ddc55440b1813205cc030805f070e05a4007837f039a116405e8167063e0c0c14180b108860e2404a8aa90e6a0fc428b85350a6e18e43ff87450eb21cc43a8856d0b3217ac14c858d08f31bdc38443f180c205cc02f809902d20e1c007837f039a116405e8167050612ec0b98099001e02c43ac872b0e92147456b42b58e061b8204ac5fd01290736030817300be02640b481750eaa11e404a8aa88163018402f82b48133003c0ba8099155202c40e680950fb107365548175070e0dfc2b5868f08be0fc40e6456b812a1e1a058c0991552003c1c3837f08ba1a3c3bf877b0c221e2204cc00f070e0dfc04c845d04c9026639a81cd0bfa05d40b9806100ba099438f80b10eaa11d4184813f02820ba431d808f0136026416287310ea21ce439682990ade2bd427dc6a904c505de0bb87d8801f13ec0ba800f0e9a1d5431587d7155113ee0ba817300c2017c27d86290c661f6440a817f02ee1ecc3c344fb955205d404a875486ef0fcc325417582ea276219cc40107fa18bc189c57f0f7d003e007873482db0e1c030837f00be117422c83e702d90b7e18d863506b909960b9806100be05a4348418b870e0ddc38d843d05a505d619c873505be1a3c13286c102e60e1c1bf818b06ba0c6c22f831302ea11c41ad871b07d62cfa0bac1750e2d0c4e360838705be1a3c1bf826502e6062c1ae831b07e2117a0c5c26515520a9c0c542df8d821c7a132c33904ca1cd2169c06100ba1a7c4b782b7822228da132c6470c9218dc2fe86c102e6018402e871f0eb21d343a886550d1e0c4c2cb856b08ea17a4384870d0e161c1c382869d05be0504132871b0e620b4c07082b685bf0b142dd85b909f61c9c17782df0e361cc407d82b68d8305cc030805f02d211e40b98339079a1cd2353c28104fa059a1e6c06100be0f3219cc1730d4e2aa430283390fe21d6219cc3390e3d1a9e19c817300c2017c38f847902d11a7e07b80fb134d1a6e35386538e161c2219cc653065605cc030805d028e0c2434d85fd039a02c40a0813f058a023c04c809b0e5a1ce4146857904c61aa419c469b9552185c0a38b3d0399194e23886530d231c7c347c06100be195451c814913991956030805f0296053c4e2465382e6018402f87f102d211d455486050eb11946205815101c515a6142835c8a230b4403343cd86320d74140816685f3038c580865685a3198435286b4856b0c8c116828702cd02ce32a86a6801f05cc030801b0032001c007837f00be0ad40b48457064e059c059874103021c5a15ac71f02fe1d020e6c71f02f61c5a0d8c007001e065606c804c8323024c1314177902a06043b240cf864608b204ac9d909060252058c71b02ee1c7a04ac18b13a21d440c5809505a2001c4ec801701620a7414c8293019e1cd4404825906b60bb405485690ed9033e39a81950e2d02c64ec800f000e02c41f8804c81630b440c5809513a2005c003819102e602c434d851104b206c41ad40b18316) (ReplayFast.packedGroup 6 0xe4597406580521d440324389824e0e225b5c38d09062922238c40d08e12da6109807088831194203844096cf0e3c2a983b081a700c40694b0980662c225b2c54f14c928a60208a28962b0e3c58a4b63880e10a22b6c3610ad91dfe07a877e96c3153c5824b5f88a617e203ac03500e92d761cf83b294cb123c1da47b1880e1ec203cc39f00f11c36020870d14ca2ce2382c39500e914be04580ea88b70f9c22d452d8a5a14bc1c545778aee098a0bac06100ba03e607c8704813b162404e8174969b0c3c5a64171817a05c25adc31d04592d6614f85e78b0e09ba2c6c5710b19166628c860f0b32179a5abc3250bf52d5630285978b2e17a25a9c31d0a690c0e181864a96a30c944184b4f8b3217a25a6c599089217a25a5c31906b12d261528270968f0a942c0826e813f162404f87b68e831d0c3a0802294cb0c8c5324b4387aa0ff20cac031032917be2f7815b08b92d062be87be967f0bbc1ad480580fa20141204069822201a2106c13d04191d360958074804f009c3a645d38ba6159a23fc12316550cbe402823e841b00dc106412d872204b216cc3830a6d08361068074829b0cbc16c407988fe0eba01ec03d029a01e259ec0d900a52ce60208716966f00bc57e4b3584462c8403442d98b6a0b62599c39302561d52597c2690371191e247864696470e541098072840b0e44102491788ee245a071c40901f6038a114c11308ca101c1144b1b871a120c1d64b1188e60eba587c1f900cd1ce624683b484ef10a439c86d0819b0e3c23e855107590316066827701891636149858c961b0e443aa4a8b873e0fa24d9c0d9080526ae00e800b014d1b2e01c86cb037d24a607b89cc92370aa41ac4917873e0eba48ac13b014915be2b7858c921f114c486c3270bf51a5e1c9813d00e915e614e80ad0d2d15d60fa8b31154907be2ba8a8b03dd15d62ba8b31132915d64d989aa840308044948575121d08062bc8573122907ee4858201133e07ec53f4201921607f410089889217242c4918915058e246a485c90b122e0b3c486490b85920b544854acf8052019a545c1f91365194658086630736194205cc0b900450d0e1a1865d00d5269658689a4936726cc56781fb150926ce0fa81f1151507be4c689b303de26421efc44507bd26360fc81f303ee2632586c1fd1315030601c80a0800b002400280c082db0e840b64aff805e0132220c11700ca2c6c213443b88760dcc2204afb872201ba57cc391076102ee05d80b500992bd6014882694cb013402781c901a110b658c842c94bb00bc1054a4987460eba51cc5e5089d288609e820700e510ae2db842a8e63102439848fd865e23f24ecc6c10855099e33d86d081af035c13380a080cb009408b8064939b00a4032420b872a082a4e2c1bd0371149e29384bc8b3f07240f5459d8b3a167c1c545e78622179a40fc027093e207a160c3150581265e0c982eb06b10a5e2b9829705aa064219dc30b067525ae0bc85f6908313b428948318b3617e2415c38f075915ae203856a840b00dc10247c98f921baa413c11100c9109658c842482b30e9c0ac80809047052403c481f8a02206e57f8066902b102435c474981121d22404c23f00fa201633186848fff0e6c0a7807c8ff7004402847f989da14d23fac5a105811eee0f984e70f761ade0c586b68fe300b425183668eb3088c03e40ed81de1d6407647ef873a2c423ecc393025601ba3ebc5b108d210b23e8c287045d1f3635d86c88eff02243bf47c9863e03ba105c20b00e10db658c836c8f871cf43bb866b0da11eee25187b288e311c421b47b389ce2c32068c0df01a20a223d8c3990d311e7e019804116111cf6232873c8f13049c04580ee8f0f0e2c07785a9057d1e1613e816a8eff052c20580e2890b121421b471589e61c523bdc3f10ccd1de60188b328eef0e6c0a780788ee3022c3b6c03107aa036405143c387ca0f0a3b5c079160601923b2c4ed0e2b018438a4759863e16e23aac02f00dd1d4616886fc8e9b07c403346e781421624051438782b20e9c1c345cf8142028c2c4826e83570f141b281ab014902ae04683c2814b02ac00480a481bb03740ce45c38836159a207c5cf0b86103c37385668e93102c058867b01c51cf620384268d6b1ad439cc47500c91cd62c285da8c5718ac39846e380561b8a398c0890202038a396c2890e5702dc05d80228e4f16c42a485068c5718ac37e471f8022013238ac3a5161d1c1e2d885490a051c0e06d80528dc7140437186fc8e03045c012806a8dfb0f241b346ef88121a62375c08b01d90d3e1a0834e85f3102c17c45a788ba0c862d38321057d19460a886510dbb000c03c46d589ce088c29045cb83c607a41444377874a172a0e6c05b06ed015e02b81cc85f3009417c465180b6194235fc0fd1669081602e820481c7016c071407d80b201f203cc05900f11aae1828af480cb015c032406980ae01a2035c05700d51a961d386be879b0e941e646738d5619ca34bc6fd0d2d1a8e35286a28cf71a9433d466b8d4a19aa35cc7030d711b1e36e86c68ab31c1c2ac46a18daa1a82369c6ef0e291a6638086988d7b1c0437546bb8e021b4a1b6c6bb06d91ae635c836c8d6f1af41b646998d6e0db213dc69904f51a5e34b827a8d2b1a5413d471b891e276231ac6350fe903ae03080ea81df018407740f180c2))) (q (q (ReplayFast.packedGroup 6 0x17f41c8847f096e2bf4096862d0492190431e86af07660e841d18169061a233443188d5111e22f428c8449139e292c0a48a72861b0c34270888c861b0c3427088a0861b0704357839108fe04b41d983a302d20c3427088bb10c223445a6870f0df615e42b78845165a22ca23ec03515fa082c102847d10e609541af88cf09aa231a23ec4dd06be231a09bc47d0d5d01d609b807497370e4448b4b938a6a14c40e984b88ca303dc32886571251121e06d848696570e4403c4497871e125a220c3c908810346029804f008a03421cac49d0a0d01d61ca821300e9283e15085e689f70a84144433b851a13ec19d44918222042450740dd892203722bac5751655125e1d0849684db00e413645ef873a17ba5c4c39116c11f2604587c88fcf0e343f3478780c21e1a0d5c02d03552dde1168b3896bb168c1c5416d891a05b25a1c48316852d3e32c89cc86a30e6c02c869881bb0d4406e4b2b96622ac2588c53113861a722a0c3351565076e2a0822303b520ae2a8848d10551d661ce8758947b1044200471f80121c7a514c1f917250e1e0fc8a9e865f14ac19285f6849f1b4c117422d81b6123c0298a2905020abc2018401077a08b41c383e8845b123c06d8053076a093c0e4832f0459141e014850700d51ad601486b506cd264624e84a1132128a606d8053091e0ed412781c9065e167c514822c865f0c5c191864680f70cbc03d459f849e167a3e1c4670bca217448688c08873104c09384388da32ddc08887c30da2000423a882688570464215424184460902516c4731711275e09b8b2a863b2dcc0b0801100920c74042469189ce14fc34849718a7e20123f3c39f16211c1e0178b4e80d307e4034865f0cba062c58c870706d62e6a24bc54b076507460e8849709711e8601c8269037d04064d88961020225c2380c5ff115d1b4e592832301011abe1c88b5c8cb70c6c18a85ac8c4b12a40df401188320042281c2c709f61aaa256c65715e906ee59387e7095a06ea036c03500d9117e19885b30a06189436986e487d711741f5845e8a0f1abc32d4261821609840fe85b30a0d19e620480fb0cf11a8e2d88ba480e7081c09480728a0f1c043518506834f1e840d387a480af127c02b406d840e01b20ffc1ff005e01040278b37048e2ce20ffc1ff13311abe35783668edb03f451e475f816a173a081c75f0206046c4eb413b82761db23cfc0f7022228b22e9c0b502d507fe1d18b670f3e01045b5819513f62e9c55c849d05a22ad202bc1ff09ce14ec02b45c78b8e174a5d3cba715711b7625082d085eb0bd405340e382921b740714bb589422a4a5d9c48307690416082865097631efc2014baf8292038a5d6c0d9170107960f28b3c844f0c6c29a4225844a089a375c1250dd50cf619e87089757155439c4227844e0a225d4c54f16352e7e1e2847096cb11dc1da47018b660cc416d45038b66140a280cb65173e124c577848f076a14e45d4849d0a010b4638082d10df92e7e5cf8ba9091e0ed427b835f0a7200a406d870304aa09640ce80f300d6197c0c5849d123e24ac30e85069037206c283450189ce206c2804b8d971a197a5d4cb9f174f07fc53c400b8026002c0264ba589ce14f427f4ba389160e3421e4ba186f60dcc1d845038a7a140a5cfc1e50e051786273853b0bc1206e014881a8927155424983b48a0b128c2824b9d871a12240b64b9b822219e62d88678970309a45c04661871a120c330443f824e10fa238c38d08e12d8e2328b6288570f24203842a87cf074c25d400587ce0012243c487032d2e661de83e896432c845874b9781b20f542014303869a0c0a5c9c1f114fd18ae204862a945300cc5144b7587322dd2136c3d704da029a133cb9304ce1cc25cac2d30a0d2e4e20483c90202109a294c4910a512e460fb85b70a0d10ee2d783c5087508ce3168232970f127443e43c387a20f0a358c3d5170d10b621686b08b5316a416143c3811a0f0a0cfc19f09312e3e19a85e50c49140e27385028fa30a143e84b8d8316141a3a4c05b0e9101b609b806c83cf079c0f08288971702d4144464983ee19225c4c13b08711be637c858c863b0c741174b8784d22452348c1f70d2100461d38161002203c2351c6a30dd11d361c9874c8f77102c3dd4b85866a119c0c345218bc6148221fc413087d2e0e0c5850496ff04345bf4b81811604940604b7f87921cf25bac05b16e90df620c837c96fb0c641aa4b7b825205aa297c1230a5d1e262098788944711a43d5c331030d1afe35f87ab0212045c51147ab8d7e1eac4eb4b79828a0df40a04a6994d2046c08b89de94d329a408a89e296ef044439e4b7588161a625b9c3a702c20202008c011010129262478a4896e3022c092803904d202a22e1c41d0b852da6006802103710df604580f086df0dbc1be85148b730c542dc481f8ab61584257430185fa039c180470b87321c2a315c02b0c551bbe02d86ee8dab07fc40f45ef8a7e1b52240c4810bdd15d61628574966307e45984b558062035a4cbc29f132d1bf601586fc969f0e545b44a2186162d52187c30f169d03361cf80cc882b0e4c5104073872201ca1e1c415078508361c9820c813f0bac04f4b5985da2d625b7c8d51162185c46b4771824e1dc25b6c0b502dd2c561cf8b14965f14fc28f451b8a36113a51cc4631471270e4e185308ea3) (ReplayFast.packedGroup 6 0xd7c069849904e6050c2b382c50b2a16b41728093019712ac4cc409384022214049846f0db21b5c1ee86530bd209d413c830b01962362049c8db1222247449380930675031622c8493091e0ed42a885fd017a05c406d80530e3e08b438d817308060ef454585c1075e0f6c1b8839107d2023c018819508860554240845702ae1c240f382bd01ba192c09782e9043a12cc2ca81ef018a22142f4830f06222422062c70f0e220f7436d80c508de236a22cc0bd091e0ed406d80530e3e08b438d87bf08060ef4545847d0b820ebc26983e907b60dc41c8800502aa056c018819503ce055c384855709f60a9c34080a10bae04bc344821d03f607bc55986310b910d26247817105060a140cd852906360c4c1a4855f077a2ec21a4c3e915161172189c3fd0626100218fc315063e191a1a3c03303d505c61bd8373075d03f60e48458804f042407e8a1f022e023c03180f302e2040406d848f00a6065c0ce83b503b20cac1a48347063214e451b8709009a00cc51281f10d1e009a0b8c10901fa287c079838d0916036c2438b6b122e135c029819d076a0dec18c8ba302e228f2327c4e70d3118ee140827d02dd18ce15682af080118c631889230bfe2482318c60b0c0a24ca2e4c937124a185c49a42f585ea028a289c5d10a2516f62de85c90ad917462e285d10ad90266472809911d90d46203835088f711dc58a425d8b622e5412e400588f600122e5c4e70b9511d60fc87b30dbe1ba433184750fde00045874615889e087c2f185348bbf02ec0b7416b8da605aa231c38f1625109620387270b62118c21286e48b9714ec36a45938556164a2ddc3230e5916662228a210b320f8a22cc32317150f8620b8458877319bc33683e107720f6a2cec0af0195166636387108b1718b417683568af316045a440e781ce026205fc581054a09ca05cc0bf017115de176863d06ad0eee1298b3e819302bc1dd809307c2200406442e985d21fd22b7c13d1645158e05180a704d20502058c4e7073a02c22b0c39f0d8906360c6808080f7088c1ce807a8a331d6c28ac60b0ea514460148b0e8a070e3426b44d9842e2e1a26bc483075d134e22b8327017a17e42b183e8899700a4288836684a30c5c128835c897f266c55081f114f512f618d863106b903d635f84bd12e6258c07a8980897b12f4361895a897b043407d8958897729d40f98988895728a453a447d871e0eba23cc61510a111b61b883830a29111e319846c85b30de416c4433953a0ea637b8ab0869f11e418742c189760d02081c2c102062194222885a820f1a7c5574103888e112445b4101820e040408181170ed9040608381008583230445a844d10b907560ea84b885371424254411589360b0414d4107822a0d3c4ac810712c50d3e07f8670822b045408143418682130c26e84d9120d0d061a084cd09a224121a0c90309c6255a186c8f3098223c2160c4db09a61e5a14dc799106e135c41241cb8b420b020abc1cb02ad0a6601b8afa85170ce422c425d8b6215aa11acb030eed071e0a7875882af071c011414b8b4617d209bc05f07522c5a002c703000a056c0ab85ca800b1c0c06d819b069e0d0402680050b9502ce21982f30bb901b609c80b300da04dc2db8ab4826f00d41058ab880db01b40968a5700da0e4423f8a3b04ba00d4105806d156202cc1c8847f02720814096835f155a16c45598555026e2abc0a58465091a08d447f425d806a082c036849d156109262b28561083d08d61c883b30d5e08d2123c49d0942295211ac3a302d102ce1c8847f006a2bf409c806d0416081411b812d011e017423e85dd096e17f42aa8249051609742ef859b01661d3c46688d10b3a18ec1cf83a3117622840b4886108922d1c55782c7112d02ce11b85dd0bfa09742ef80b3048e08d212ec5830af60a6c45188c5051a0a6211ac5610b3608d42ee85fd0956077c18684bf113e222c12e88ca861b227444488c904bb1aac34d8598846b283c397859d07422c9c2558895097e224a059c32b0bba155411b825d01660a6c2ef8561046a18ec5a383b310ce0e8425e84cb112908d63a988990b3a179c13f827d04690a6e2bd8587113102ce2ee85fd051a02cc2ef85830af6228c46282998d560b1c3548576816717742fe859505320c1435582c701650a662b088690e6616741d084bd0996227a145c249065604e40368035041617742aa85fd072211fc25b8205046e023c02e829b04ba0a64186828b09c221a2186c08f096e0a64195830d09c2219a186c58b0bba161c2ef859b0a310a662ee85fd11421d3c14588970b0e179c2ef827f04fa08d42ce428b85320a2a14dc249053204e40368035041617742aa85fd072211fc25b8205046e023c507829b11420a2c44b429b840a01b45078249053204e401a820b0bba17f41c8847f096e08dc04784d309562274449828b8ae2140a124c13900da00d410585dd0aaa0e4457e82050492094c455828b115a134c25588a6851722ac2ee863b07660e842558b27114e12fc4544249827201b401a820b0bba1554102830d04920a2c14d828f0bce226431e8890861b1774435886f0c7a21c426984ab10d9092609c806d006a082c2ee8555049222ac12e830d09c222b228cc48d0c9d0c3645585dd0722189c31d83b30b760e842b084bd099622a2124c13900da00d410585dd0aaa)) (q (ReplayFast.packedGroup 6 0x2d042be879707f61e8c14a81c104721d8c3e2817b0592054c19b436f86760fd4394873b06ca1d1c1aac50b03350d363c083650ef90d261938b5e868f0d94407434390420d943f6433b957a185c3a9433986161f743ed86030f9d0c7e18f88390c46205a18fc61b0c3a204a181c3030c2e182c42142e38b0e168417185d883370d8c0cd41b9804200340dc81be862f0d8c2be84b0862715ec2cd85d6862318643b9422787060de418b8226861f048c092812706b22d2c18a8b78861b0dc4006806e85f30dc4006826f00e2095c1ad40a9801a007c05083f7015109d61b182f884e709d43a541a78f3613744144115822a09ca0c6c01506f206320d2c3630a4d068e0d381a3034a1ed2185c30b1086184440b430b8c3a181440c4303907e181441e42f98a4a12d2177c59b0ad90bae4e8875285d31ea426087a484a30e0c1bc81b5054e094429b42d589861f92167c5ff0ea509d613a8724857b0d8c010800d138a15f425741b9968206e2156c38307020aac32d835885170a2c307861b10850a2e41d860510710a1e0a7876a84f707e456642798042003400a801f0e8109d6267875284170dc4006807100de082c59f4263893a098a139c8210f261384412427189c21d4a137c371001a01c4177806e84c7128454d420987060dc41048512846b0a042b4419d8ef617aa05dc19d0176043c089810b12c508b61e4842d0df908064ec86fc800314fc0fc807b0446000459041fb846a099207ec2ad01f9074e22286530cda165c13c83de83a310d439a41b5854e096416f419d94d202ec4ad81191301066e2be84a882b7257c08689a68177056c24880bb1361056e534897c82ab0c6418b808482a702b4184869282870bac3db41318c7a164a097c64303790486153825306a9047e2b886090df2098a080c57f0b25039e13d86c707c503765ae896a800f005c00380a081b7074c14440d38d4e2df2062c53103a614d205dc10d0226258204cc207166d024e0e884b906c6008a03ccae90ca2291a035c3d307b21952002c06b01b6123c029800516520ed41a48709009a00cc57f819b04b201e404984ab133d01e606d8053091e001459483b5033609641a48709009a00cc0f58287032e0e3c23e855100f20c4c1ab83e905de0bcc2af8565095e0dba049c0db00a6123c0028b29076a066c12c83490e120134019806b15fe0d7c10b887d094229fa035c0db091e014c0028b29076a0d24384804d00662bfc0cd825909ee024c24780db000a0ed4029819b04b22ca41a48709009a2bfc01984f706be1362002c48f076a036c029800507fa18cc2008313078a19142a88493033a03cc035809903d6011457f8093072a266204cc0db091e014c1da8005062610042a68551092619140b880e707fa0edc19c86390c6602ec0f3831f0b5a15fc593800b013212642b383d1079e00cc0a9819d028e01ac062813101a603cc29c8999040209ca062c3b50a7209c40a180dd037d026624780db076a014c002863308020c4c24980bb03ce0c7c0358645033a03cc2a8863907fa0f1424d81b503662cdc17e80990a0e266204cc4330aea07dc4ca406b81b6014c24780050c660ed42008313092602ec2a68b270aa2191431c83fd0afe0edc00580c5156202640358499063e0d7c0d981b5121615d417440bb850e0d1c05d40c581b6123c02983b5000a05c406280e7873e0a2a062c48f076a036c0298005062615442008645033a04c4090812f1372124c0a380d304e9026624783b501b6014c00283130a9a2c9c24985510802191431c83fd0afe0ce431983b702e208b40b98ab100d60c7c0ad85ad0ace0f3c1e884a904e2026444d80c5058e0a344a788e30b3a02bc1dc40c592a6130c4aa409981320314164894309862512062c93d127624fc4708941015e166204cc2cf05aa25344a4894b1272251c28e844515e501ae0ce805303ce1c241378aff043a039c0fd4005828e123c1da83b701b6014c11680bd00d6157c2ae8a8b0b820ebc23e8391018a001408f821707d2077c0aa84570a6e155c2c784030b1216141eb864b03120d340f78ab10202026447a82cf11d5001600283e8823f123c06d8053076a01ac2af80bd151611f42ae83b7045a047c1f481df08ae14dc2ab858f0605047e24780bd00d6157c545847d01b6014c1da80c506be0ebc1c8822d076e085c04985c10aba0fa40ef815508ae14dc2ab858f08060f5c0808143061a23ba062c0bd03ce056c1f44093895612ea035c48f076a14e406d84590a9a154424980c50c8a06740798093023e15d455c802900d6197c0c581351639047e049848f076a11642a8854d018a0fb431c864502e20af408f8ab885d307b459b899e857b0e34242411f823e04b44cc411f81b6123c0ce82bd023e266215ec48f076a14e40a18b3701bb0e440f683af072e0374139c9d5147e04d424e86e281bb04d406e8ab4826b139c55d40dd8dde17b2049c09301b6123c22c83b5018a19140ce80f3092615442a6814700a607645bb8131024204bc09a80d3133214e406e820184e600a41a1820084eb290c57282f9142d09ce56f82f91425080639889fa81bb28d44e38b351489034e4cc83871571024e06d848f08b20ed40628645033a18bc31c83ed0b22124c2a8854d0bfa02f41db81710016014c0b98443073e2cac3f3815509020f9459381e70e12) (ReplayFast.packedGroup 6 0x6440508719018a1cbc38e809113dd031e04f8742816702cc04f8abd031e1d0a059c0af03121614056c2ef0eb5027e049873b015e0d8400a84310b0a06541ed409b815e003400a82f3015a031c04d80b30416027c48d8359054e012a04dc09b0e85031e04d80af0c821d0a04fc2f307060e041b8836300360de418a8319081e2de204dc18d0136031c09880ad015e0bcc0c4809f0b0a10d408a8141024218f40c98753011e1c6439787330e520a74165811e832702bc17985b88243161408a8381157a0c3c30482ab0ea5026e05780930135031e05780930242026e39d809b018d063e306874e824302bc05681310242003400a804a82430bcc1dd8253024216f40e9418d815e0bcc049875b0c5a166c0e8873a826302b405782f306e200340388131027211fc0c4809f0b0a063c0c981cb031a1d6a0c9c62d16760d6a0c6c18d0e9d063e057863f05f10636306872f018a1ccc1a781588313024c39d4131812602bc39d80c78b0a0452056c1310312063c0b980af05e603cc049873b034a1c64390874f013e161408a80ad0e5e023c14880c70ce61bfc0ac85fd0c1a07442cd875a82b302bc55e858d0c7a1d4a098c189032602bc17980f301260e041bc863f0e76069439081d1013e10d42d0859b0e5e1fac399875b08ba1ca422482cb155d04561b0843507b5024e057813102b2069c04981d9078a04543a7819b0a4a09ca08ac0af0262166c04981d906c60d8429c85670b0615ec08a413182b22af4057875b031a1d3c3038130831b02bc1b1818d0b060a6a0c6c3c502b2066c3a9809309b61d1a098c1310ea5056604980af0c7e18f4138874e818b07140624093878a02bc3928093034e08243ad874b02b21d3c0c6863d046506360578abd0c0e0baa0acc0af04b218fc11c814281271c9405783630126077c31f841104a22af43a98159037e0bba0acc75b05b21824264818d0e85024e3928093044e093415380af07060d8c00a83790c5a20c41ae81590992080a126c38306c60de412c824d040508e62848556837f02bc2c38583082209641b181df0042003431a826f05e217440df80cb05d21e9a0e2c443088a071439f40c588921c82049c383001a006c00a8379003e03140498530820f11340834233898e1d4a104c36315ed080e0ef8532815f1d5c05781d7891a06ca0e9c33f043107161b080bd07d106e630181d2836b0c6c2c541a9854a15da0d1c40d034502ce32080b2826315ec09841a7863608ca057c5af015d068e1c68a2c8203044c51140e781de03d2057c0af01930dc41bc83b0815f0324057800501ce0d8c08081b503be20fc266883482030324080827503461e642668794834709d427184d11065040606480e7107e138c3ce40c982020fd4064819b8382050a064c10107ea02bc155800501ce03241568359063615b42be82388323068c3c9878d03521e2a064c10107ea02bc073819b032208e43fb87c116820fbc1fd879d10161da414780c8833700140578101055612f410483f50336050e3a383650e7504060578101157a071400280af0556039c0d384bd06360d64104838106e2008421b81d7062e080c5a08751037215f41c0836306c2007c3d1814301de0c3407a83110ee9075e55e83430c320d1c3f041c5815e0014073859303820aac2ad857f04720c6c16f854f0bed070e0a88a1e83670dc41bc83ae834f20ec30c8818815f02bc39b41a584f2064c38e41538a1606cc1af40e781ce1d5c1678abc81cf178c55e815301ce06941fa81a7032207143de83ef07f6201c0e1876683230fd40c841c5957a180407381a507ea069c3dc83ef07f6200c3b181c3852203220d3c7f30c021fb20d2c1a50c02180c40941a59072183440b40e78382039c0e081530bc62af430181a5101e0fd40c883fb03821ed41fa87e50ec20a441f780c90ff9069655e860302a60d940d281010fc106961fa836309ba1e3c0ef84c30fd106461c18381001a007c1fd85810ada16b418a82dd132e028c2bc41538bc602bc55e87db067218041fa87d50f9607041b287d2815f2af419580af0bc6181419c830305160fd40e087f306ca20a2057c0af0ead039e41483650fe615fc3df81a6815f2af430e833b02a602bc185831f065e156c3df828c815f054c19d83f5032207140d2823907de0c94295832f121e17ec2ad844307f61efc1a6830901ce1e3c3f4875d015e1f7a073c3650f2620743b087fd015f0a540e180af01cd07160c88abd0c360d0a0c8cabd0c360d8c1b08b410afa075c1fd81c105161fb43cb8763105e0fbc3d18573052a070c40187c5015e0c1416486930d1a06440de87b882a70cec55e8153038a0fd414b82bd0516070411c42bd957a186c1c18379121e0af40eb81c10a650af61a18525057a0d943c984d110390af616a87e8852f2d0411c83490ab61efa11cc82d06ca1fda0e2cabd0c3a071455e831f051a0c2a0a9c33b157a18740a9830b063e08e4146c28d101e07061aa81c0851b1e4413a84c5102108e655e861d038b2d043df880f0afe0d943f0415386760cac1b1815306de07b416b81c108da0fd411c81bd03be0fec0e284fd15620bf41b287f708ee05da0e2c7e50f5a1e0440e87b50ec20c1c0e2828d052e02b458542398676003400a8b4483832d0415e415386762af430d836306c20a2c3d7878307ea0c1c3f683651042)))) (q (q (q (ReplayFast.packedGroup 6 0x2e1451941938d2a064c35a41b3893a10920bac49d00c9058e250898a815f16a405780c48247018420980c481ef0e8458d409389da0e3c03083a1018a107407b854b0116048c0d9809280fb0e6c2a586630d7601f4227821f0bc60a32049c52f0382024a076c1f91595034e07680d2824f01840ba81410edd034e1ad80d3079902962f9837506e60e840458163014a0a441d5853481db0e341d080ec81e304940188ba1046a1baa06ac0fb0cf2033e33f819080d70a5c03540518e12067c02840a5819e2d6c078406b871a0e840308413024e022c1c487890f92035415d8b6d00d60a54052843f09120b8a14bc473071a0e840308143052b104c030806b08710a4e210811102b5080e35e820284130e7c10442918832169c1be405b80b61994411428f89ce2cba101c39d040508e60928238813717f404d428b88ce0a2a103c385040d0a361d087f883bf0e3c4204017802e077a081c38f020503de1c780f68137145c04d428b8a862e3a143c9c10bea169421b428586e60eb213cc2d30d4509d60a7827484ef16bc5cf4275829225d2113c197143e102c113419d832e09c208cc1fd079204640ce408987920222139c98d1349098627f843b06cd09661a2833c8407198c1014209883203120bec32d041104de494814904b104ae251826081db104c093813680df01bc4e640978726104c09587d901da10f2044c0890056102407d80b30dfa18ac0be8096847308e43754271893a0d7c42f426f8a7e1a4411186e90c6e19220cec5b709461fc40ce86b306d62e0a0cec9d90fe1044e0898465029e06740e3408d883e02341df80a284d707d4370423383f2132a033c1f90466019a12ccb030eb1094e29183a884a3126c35a419b8a9216c40cd424f84462b02126c2231575069624e81a4848b151c0cdc49d033508ce119865e838709ac0e142338de208ca11cc7c916da2e0211ac7c90bbd064e27584e90325082e10581c68407080c2f7844b0eb100861cd802083bf00740ef42338a7e139c111839d08ea0004262851e844f1d64105c66b0161066e01481f9171a2c3a0a5c14b0bea1694062410f8336043c5a7416782ce2a0a104c1f50d162b3a08dc5b50235081e1bd8b1080df018c037411d823a0c3a08fc293023d077e00481de82f312940bc420380b2193a100c0390ac502c602c80b08237046c13b40ab87a202aa0efc3c1017302e41f441cb8396077c30d861f11a5077e4568613115d0776429884b0c3a21220ebc47910a5074e42488510c1621520e5c8cf119a185c455409d96de027438088ac838b0c9c04841c387ae02920e0c327064614d20dfc4a1016506d608680b283670c845a982be835300d40918704834f0c9c418419b829e043c0cd416b82d60202059c6fd0d8202ca0d2c3c90401067e08381ea8337119c3d54197829e070a0c9c3c7079615620c8c33508d2061a0c7c20f04d21b2a0c6c81f0492107c2af84ae815302a4287408d811a022c20f4189849e2c920c0c1dd066609120abc4f102ad05e6277819e81db0024076416783fe27220acc1810305050e1d2814282af105c0624143882e13d406240ff81fe2aa41988a9c826f022c3e480d4826300243fd40ff865a150202dc05b1029037607f8a1e801b003406e4121801a1caa08ac00d0b7502e600680b8820f00340ab4103801a04da07bc00d0ec90386006852c81ab00343c340c9801a1c52063c00d02f10316006838a8047003401140b38792109a057c5ab058502b6103869681530bdc2f3409f91f60d9447c409d8c0a182c469409b8886053c3e140938c761d7c0b74091801a1a745ae85f880df01bc07b82b680df059c50f402182220a1a00fc5470a762b62006c0c903ae06cc010801f0e7602bc2c282ef001a075c28c8abc80430fd40cd401f801a03240eb8abd0042070400f4021878a050a00fc515015e160c056401b8946293a00ac2fb0fd5003639b8091015e02cc00a829f001a06a41ab87530c7e137c3a7400d812202bc00a829f036a1d6c40680b301261cec04e809f01361c741b8800d00de0e041b08379050a0c643e483eb032e1c841f48431020e1cfa00ac0b3013e02bc049873b0b0a026c38e809106e20034037838306c6008400d801506f2007c39780a908621d0406280c7062a103c3998219059a10cc39440c58042007c0068015015e024c39d809b0b0a027c05484310e82108439781730bfa18b43ad80c5088e0562063c0b3015e024c39d858501222af41ab82ab05de1d4c304875a8167027c05780930e7616140488371001a026c037836300420bb417887290152175431280ca815300341b0801f01aa0f6a04fc0af01261cec2c2809b0e3a02441b8800d00de0e041b1836106f2007c04f82ed05c20bc407787330e520bbc0598235018e0d7418c85c707d61c841ed83e901c202a40818a2e818f0bc417682a70ba22da406540b3815e024c39d858501361c741b8800d00de024404f82ef0eb60bb439782c500420d8400a801f0c8218f42e687410ea60f6c149808f023d027e1b18361013e0d6a048c371001a026c0378093015e0d8c1b0809106a60d2c39d871d0b0a027e2b38381003e16842df80ef01f1024605781890b0a0bbc3ad80c706f202cc12c8257015e06242c282ef013e2af4006809b06c600841b0801f0c121d4c0e083f907da27142b383e116b2) (ReplayFast.packedGroup 6 0x11c40d18b970f8e15ec3538376805b036401883d509062e5c5a181bd002e029a00ac015001e009c1c7856107422d9c58d80050052010c01a80510cae19741f88a59092e11841c78561074220ac276811100d62ba40c881491482018401680c5155e101408d4035800a0e844158a6b15be00d4571810f005a2b6a028caf514b1010e5318ad315a201ac2564015800a009c007804301ee0e8400a8a6f15c22bd432b806b046900565b280148073127401c8a6314d6066c538403981b200c455a8af50222195c35a8b01078a100c0de80a7010e022c5d78a3500d2291a00ac3a101b200c403b8039011600545988acf0cbe062c24e84cb078a028c079805114c629ac02e8a6680a32cc4567865d07e2195c331865f054601440358aaf15a616dc122406b8d76198c1a884e5016501465688adf15b6151c0a78777065a17ac01d8158807301ac32f86570316198c58086bb00de07e458f836909ca00e45358a1f020a29b201cc0350166038c5204035947e194456f4015874203640188061011600d4092801516aa00e4028404394ca2d945d9800f00c6009c01880d900ea07945d08bab167a065438f81e90086173c112821b0282047412d4075804e03640188bb3001e01dc1d080f116c20ed45d58b3d032a1c7c1ba81e903c6010c144822504b2270c29a825b03aa17c417a855d0bae0fd45d581cb00f229c2037cad1146a0414569406b80522c3c037403985720704075400f800a003a01acb8116e208e41fb8284801f003c1d280350a960e3c3624035801e2e6c4dc800f006a01ac013803906be264403a874508ee0e940478077081a0f5458d838d0cc2068c2a680af0286031c2ec80d304e6087448c857b0b0e247c489892b126224bc163811e8073003c01a806b004e00e403acb650a9a25e44cd899512da052406a89a2807311dc1d2840d07aa2c6c33081a30a9a086401c80d9136610440de89ab138901ae01a806b13220d7c10b80cb10f901ae0078077004e00d45d683a5083211dc0af808b0786036413680c9167a078405281e680bb151c5c84035801e153c5b24015824a0e1437587c902de2db405e81c3015613ca007c015001e009c09c8077006a13b41c783a100ba0314124816d09da0e3c1d080c50a9605d4103403580ea00d40d482110125003e00a8979092e11841d08b670a962c6c01380d9105601dc007806b06b603fc03e816904ea03e40a088e680fb0e84415854b09da0e3c5b380ff16360d6c09380c5040e101424b846101b200c4045841d012a03cc03e89bb137e2abc2da84290d9e1a8404f81ed05b6097c05383d703a202342e1409f8a96118c3f181de80fb125c230814f00fa193204ac41d01161b9c2e185db011b1254287406b933a01dc016827502d2125c23083a10a962c6c06c803110560e3c276808d080e01f433e86830d9201ac0ef81ed041e0254079810b13450256391810b030e1cf44748993047606aa035c5af16c603cc07d806b12ed02361d0854b1636266a035c0950b8a0234062402d81b200c41d0882b09da152c1c78061011604945c080c501ae1b9c05082070b8612540548462801f0e3c1d0854b09da009c4d489a7001e2aa40a78407018a01f433e86ad0d92040454e802d12de03ec21485af03be143c107818c805b00c40458bad024a028c4c583c5005a058c1b3401580d626641c8802700da0e845868b3715f205b459e89d701e6005459f81ed0a72054c04f8ae114de2ac407f88af0b6a2bb204fc0270722275c036809f14d629b40d98a60813f03fc24e88a680d7009c09c8077004e01ac1d081231636153403b816909060f5401880d9136606f448a80a706b604c44e88b41013e26141468a1f1306261c4be81510b6623f204fc27501fe027a013cb07004d05d65c984b9050602420afc15f08b5048e1d08ba8822f04cc14c40cf8a9a1ce2013c02713f502ce1cd814f08ca101c30a87fe807f00144f04027804e00f60028a58804f02cc0678ab90212009c01e8175156900f61d08b1b0a720e1c24e86b504ee206a013c027022e05d40fc82650cae198c32f82a30316042456f839b03f61ffc2a3849d163a060401e803f0442064a08bcad115a60f24368402787420e3458d8b9d0a72099432f818b070e2c742728a9f0246009a067c54f16c20e340678117000a29ba08bc50114d6045c0d28b6514d9033e5b0838d0a9e099432e8b19019e2b845bf823596ca2b92067c2650cba2c64084854f16c20e345d58b65036a2ba40678ade836b099432e8b1916fe2ad2067c3c90fad02ce11a80b31332033c50b8391161a2cdc50981ed01e600145cd816d160a14e400a81b504ba27940d989e884bb2cdc5868b3f0de628120dacaa9141606ce24e825c819f2664059823503662b8458680f3072200145cd816d14de2b545728aed029e033c5bf41b3933202cc11a81b5052a0f2459b81ed072200145cd816d14c629b40d98a70852b001452d41b5956a2cdc0f6839107422c141d7853908c21274371836b036902ce0598b89000a25fa059cb8912ba153c11a8b65076a11844dc89b5136e0434203849d01650a46002895a851b00144bd42358742140a0e6c16904e1042e0a78b8481bb042c06e41a5880e12740d282d10dfa13e41a886ac804f009c288865d07e2197c0c581f9046a28bc0a481cd06d62c7a11ac651029e)) (q (ReplayFast.packedGroup 6 0x1a402a89da80d3081408b89dc80cf016c0a78173008a003a032c20513ed010e00981f7001e0e6c005806513c2045c245813313e606640a3804280cb004c0fb839b0016053c0218a02801f000c4f68003001628741028a09044601dc007405b8006016c032800513c50176005805d000a279a02ec05d0736004c02c805516661eec50f406580ba004c0d0844309ee01dc02a8b33094605a40cb835f11f50176000829080b7004c0fe800100b601744af80010006258c24181a1002613dc5d5896906be127c233895080bb0174030c00313f9017600984a3029e05cc0d0844309ee01dc1af88fb166605a202dc14f0736002c000804312ce002c1cd814f0086000c50e8173008b110c03b8b3302d22162021c013044625c2009c0430906004c0138ab9008615bc02d8173166e29741da85510a1603fc1ad804480b7010c013805514b1010e001829502e62ae401380130086154c2a88b37161a1c1c59f850b01fe011625088a6808705cc0058ab9004e000c03b8a5d0e721c1c11880ff06b6221c1278aa0804b09540278053008a037c02182c08043000c000899a8027004c01386f5157100760018ac0802700044c48b9b002600044c44013800600840098a93003a015452a401d8042004c0058a99152e000c5498a85038e199433b8b33005a289c3bf89f08027000c03b800b00262a045488a95044600143838a53151208c40a7832d10ae19d44434013802601545284013890601dc0b98b330e0e05a41da855101fe0d6c53e814f10b1000e009801d004e000c102802194ba29fa009c0271736004c273801d004e000c102806d007a016401089ef0f62016c364822914ed0086012801d004e000c1028013073a016402d802114ed016e0138099000500960138003040a29f400ec0271736016c00e802515c9016e02e801d004e000c0368013007a127c02889ff021a02241e4811900b62abc0398a4c80bb00940138003040a004c2aa835f093a14ec461401d880e01740138003013200940368013073a0164500801d13f1017601e8039821a00e2012c02714ba000e00180250077154439c402580a2004c01d8223007a0094005802700ee05cc5748b37161a0cd459f800f8462221a001c05100060094562400380a200f4009803b000609bc0128027155e003c517405b84f21f5a028cb9b004d00ee0138b9b1546009601e8a9f0026053c3ac866707e2088c2328443001605cc0138077166e2c3401781ed01e60614061804d00a600ec0ec807b0a721ce40128231025205a442b401d89ce16dc00e4039880e11940df4029882e168c062402780022662012c223073a044c0a780ff00ba2aca010c40709ce008200ec6b70039000e20484e7073a016c05880030cf62eba010c36d085500760fe8504800f19640c840018016000401280051756001c241802d0fce286401289e11436026c50a400780262ad4000801d122e2d9423b838f000e079459e825500022eac002800b174e296443d84690071007655b800514b200a401340198f9a015a000c001001629e454f81db157500060008007804a27ea000c001071e001c0028a9f0026088c55581f5159e195c52c866302fa071c29c8561156d004e0058aba800f0004019820f001609a40dd817901b200140318013078611dc066801d078a0f5c0108019000e1e840798250803b03643588b81031e080420184a70f7e04c2009ca9f000201dc005823101b21ac45c0820f000a018c00983c5031e08042538131002e0ffc1fe848d0f7d004e019800b0376036435882691702004c3d0849b0d6a1e7c52c401380ee05a406c800b003a004c060877901e607644e686b50cbe0a8c12684d50986090c46f88f702f62962010c38f073e055c2b34001953e0004002802100a2036403181f904d6296409b8a311702032a000c0050042014406c800b00ee01841118acf0cbe195c15186630fde1d6401d877903b2000411e823f0a8629bc576817b02fe123411888dc80c32a942f0802180c2008400580ec80c3002c5758acf0cbe062c0058ad7026a2c7a028c02513ee00a4012806100160142030c067142d00b659e848307aa2e5c1da8171082200b202ec5431009015e2038a3880a300945014027904e009c32b40438f8e0fe401640358016297a016c38d086d0096002802514b1009e35d8663073a009a012c02d004a2a7a016c02d0fce2adc01a81fb00762c2201ac02d071a120c5d98bab122e154c1af800b021200e401a8ae515ce015c5464039951e2bb42e58aee806b119c04d837f117100b60168ab500ca127455c402d836a009455b847b153d00960058abb04ca195c3318759028e04dc0e38223004a00b40338ab8805b0e74132865f0de20e3c55b8a2b08ee0e7c20c856100c2082422e853909ca1482013c465080e053c1a8851b0ffd00860058aa680230b94008813e802b0e9c18e400f82522c32005c005002a003c013854f0a9a152c0318077005a002c5768ad514de2b840288335022211a432f865d0d420fc40c3810b028e05245728a4308320df437582b304a60534558400b80ee152c2a6802d01b200c42a783a10052018c01c849d08ee0eac59e804d001606c438f8107007600840fc8b0f0466197c1e2818b014e2c7c09782a109ca0ffc0f580c50172106c100402194c62b4c0108ad0805b00b423b83d50ee2) (ReplayFast.packedGroup 6 0x21243028852812f084c0394095805603cc073404d81b200c4026408d80920abc057806c807300e4442808d10ea183c30286110c1621fc441887b110210441fd8052811b001400e85fd002701dc0468012807300742fe8039001b003400b4039800a00742fe8095007221d204ac02b012a21fc1d5887b071e188430e8096812b00ac1c7809510ea187c30d8097910202f44414095800a00742fe8039814a01dc009c2a900a5003600e8013007217cc05c800d0a561154034404b803a0e3c0098039092d00460158005002101162e98045009a014c019859e801700740328067005e2bec57e800b0096025c07480aa80ef028403b408d81420232039c07300e302545cd8391003a0104017806701222bec038804b16f502561c8809480e70e440178071015e01ca051c0a303da2cda051c0a3015f00740208089006602b4033409f803a0104044803301660724027404b850202dc05a809f009606b405740c1807e020c144407f84fe09f403f4089803a010404440ad809e03f4026401180220512009c013015900e61cf8038817b189c18940b9803a0eca058c01d07610136020804c809f0104027404b8082012a052c31b011b0a9c03b4085814a02c40848084805301e404e40138052004a01cc45108a602340344027921a2d5c034401b8a96077a00ac0390029002e01c800b004e006a009c013001502ce01c8189001500a601380288023004400540b180720a4a057c0270072067a056c027029502ae0b5800a815300e407f40a7807218a2052c03902b5028e01c80ca801b009c00640a182aa002a04fc0270241026e0138114813300e425f40978206002a04aca490015024e01c8aa881231b4c005408f96e6002a046c02701c1020e041800a81171a940054089964a002a023c0470015021e01c89a6810b00e450440818072283203fc039045d01f601c896e80f708ac005407980720d6a03bc03906b901d601c821880e700e410a406f807227da036c03903d50106020800a80d700e45434069810a002a033c0810015019638b800a80c30584005405f807226a202ec0391359016e01c895e80b300e44bd405783da0c0401c81ee8093002c02481c90e2d005e013800b038a005c0424055807209ec55440518072085a022c2810f09010e1af8340807f002c023815d010100661cc80190ad500e60ff800a806f2b244c989bd007225a2016c005173603d409f835f109a00b41314035893a2ed2016c005173603d409f802d00162ce41f384c3109d00b62a68b64802b0054005402b96d6002a013c05f0015009600e83ae80470a045cc863280430e6402b401f884611140dc86d708d5004e2fb8165002500761d1800a80371f4403f816b031203940e78022802f0c9404840038006002a009c3250109003e35d8712800300040b3400b8002272a001c02f0e1900060138003004e2e6c000800b158e00040078067155d003e007801303ee003c0098223073a139c58f86df0d7a0a3c37486370a7e134411f400f801e00040288ad2801f004c27b800f002e009c102835f09060e4c005802f0eaa2cdc5d58bb3085e009200bc051001e009c1c9800b00ee00bc02a80ad00e21f640b4848317562ecc02e8171050e092c12a843701a212dc194400f8042000e000800317362afa000c001001e04e4000800f00da005c0018ad08003000c00089b5005a003a00bc01b001600044d08021001e03645a180050886005c09d80368037003c096801b032e01dc2218169046e004c0058003003a007c24e8b37167a21840a9885e803b04e4007401b801e0e4423f400f803a0184013800f0736110c009800b00ee006c0028b0d02d2065c079802b026a1d22015c00b148a002c03b8231146a088c42b401b803a006c24485550769006e00e80270886004c27b80770086006c102802b02d20672015c48300b5006e007802b0026010c00e8027073600d4273804509060164554853d00ca065c50f803f0e922dd454e80f30dbe1ab4106801b04c101660228013006a139c021801d004e0e6c02c853f044601a438586ed0d72102c5998a1e80d30114009803509ce010c00e8027001e0e6c0338ab300ca065c01f4065803a01865998026806b00d4022c043008a00740338026806b010c01a404586b603fc0a78043003a0114013405b882a025a021c01d00aa009a00ec01d00060a5200ec01d1756003c013801d00860814009800b00062a54578809915ba15140954043966e02640f680031586004c23385e50a7a117c0018aac803b000c568801d038e199415a801309ce009c59b81ed163d0076005801c807f287c06e8748806f00044bf80130a7e088c00081c70cd20a8c32489ae801f010c0078065007e0184221814f02e601dc5998169002613dc138400f80c2003c0058037000a2c344f3813d065a284201bc06100aa018400980371666089a01bc013038e19a4378822307360a3c0a7853f166e07b42688808801f0184021800b1406003c1028a07001e045c01b400f93d6003c02d805d966e095c5d9405b8886004c00584f700ee016c506805d02e6053c59981cc80b7281c00981f300b500de01b820d00b6004c00581ed03ee1d3450889df13a6102c105400f80022574007806100cf04f4586400f93f2003c021405b802614fc12082030d09010e000895c801f016c007804300ce))) (q (q (ReplayFast.packedGroup 5 0x56006802b0002010404780cd005a033c04f400d8056000401e8173015200340208071001e004404780af0059003e0158001003a01040338089015a00cc01b400d800200f40b9800f15920034008c041011e005a006c001007a003c006811100c601540158001159205cc020808f027e013c423400f807a0034220800114090036000802b158500260158ab4800f0004020800b019a2982000c01d001207b400080a3071e006c02080890122029c003805307f60092003c0050112000400481ed003a17f4051838f0036003403f807701390006057802b000a002400e800301320104033814714b200040078111000e2732007c02b000200240018099000a296423480a30b5e00742fe8013160e003c4d0400180560014004800314b2028c04c85af00022c1c008400188d200240518111003200740208067028e0e3c0268b07122e00540004019894208b4026806e802f0074020809100ce02241c78917008a02c200ac407003202040df806a801f00740208067028e013419a86cd002a04344b2828b001e008200ac01d0082019c0a3804d0032263c4b284a10459004601580050b5e007402e8059010e0104026846900ce021402d81470032099c02f801500f9003600e800c8013013400880390052025c00e85fd00ea005c0048005003a17f4009809c802f002401c8029000a00742fe802f00f201ec00b80a501420fec01380410121009e015801d012e04fc01f82890092014a00bc02b00f601e42fe801d000a00bc0088009007200a404b8017004e0e3c041806900a20304144813f008e012c0328067036e06bc04d407b805601e400880390052025c002801d0bfa03d403d802700d2030203dc01d000a01e42fe802f001202941fd80af00a601b6024806c80f30ac4157805280eb005c1c7804e809717f417f8177014100be1558076802300ac00480390052025c002801d0bfa11dc008808b01ea00bc42580770556075a004c02b007200a404b80050bfa0bc417d800908ee022c07a884910961844310885510a2012c05e4009805200e417382fb05e2025c002801d0bfa02ac03a8373003a01040448067012202b4004809501de074c2e9808d00a501d601c8029012e02c4286804f815e0142014c02b007217f401487eb0bba0e3c0584029803a17f4014804f07222e6c00b404f805600a42fe800500f200e400e80bb028a00bc00b838f00e900be23b81dc805300ac2fe800500f200a405d8145014100a6014808d005d00a62fe8005005100be017804e80d30c9c03d806881572d440d38068814b029445888af0c062292052c0a511ae187446040a58c0a184445f40a190aa) (ReplayFast.packedGroup 4 0x2007c00100c2006a000c0210112006c0048007009a001439c80af00020112006c0090145002e02080090016023c016803300620002005c003133a02bc003800900a2028c0028015091a0d7c4c8897f08ca24aa004c03b000f0014004800b004e001c039400b80820024002804d001a0e3c48b800b001d0036004807300310026057800514b2018c0028013001a00440048036801b0144051800c80130134004801d0882007a00ec02d0062002401781f1004a030c02981d9005200bc00e8ace804b00bc0f88005007a1b74012403d80562b3c0888659004500b604480ad003500ae0a3801a8053087c0444021808200a200dc041003500763438020802700740094001800200ac0164039803a00fa01bc001159100d60158034805f00040494029803a0242013c001130d00360068874804b00044f44023801a060a010c00d0479007e00089f48037007403340198002268a006c04d00190056015899a801b00f40b98041002a00340058072801b003401d8001015e005400e804100ce0244044800d007a05cc195848d076a011400b801907e60fe405f86390c5e015c028887b10f2221443b801f11050066044801d001a00f40b980410122019c00a848d076a011401f80af002e037c06d859f0085005e1da808900a6167c15780230805)) (q (ReplayFast.packedGroup 2 0x3400084d1000d002600480af006900160028009015e091a005caf50015001e003800f1201004e088800a80030004007892c802300ac0088022800702bc004800300a1001e00380af00d9000600380210002036c044400781be001a008c0c3000d003e057800906bd001e057800f002e123400340018072) (ReplayFast.packedGroup 0 0x20024002800b0026196400840018006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15864 : (runProg 6 (evenMask 217) (s15864,get4 s15864 0) p15864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6415 := (m.poolC false [20, 34] [58] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h52 h72 h85 h98 h99 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u52 (R u36 (R u34 Z1821 34) 36) 52)
  have u40 := (R u52 (R u36 (R u34 Z1830 34) 36) 52)
  have u44 := (R u52 (R u36 (R u34 Z1832 34) 36) 52)
  have u4 := (R u52 (R u36 (R u34 Z1834 34) 36) 52)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6413 u21 21) u35 35) u85 85) u99 99)
  have u89 := (R (R (R (R Z6414 u21 21) u35 35) u85 85) u99 99)
  have u59 := (R (R (R (R Z6415 u21 21) u35 35) u85 85) u99 99)
  have u123 := (R (R (R (R Z6416 u21 21) u35 35) u85 85) u99 99)
  have u68 := (R (R (R (R (R Z6809 u4 4) u21 21) u35 35) u85 85) u99 99)
  have u104 := (R (R (R (R (R Z7597 u21 21) u35 35) u40 40) u85 85) u99 99)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s15864 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4634,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1115,(R (R Z7224 u21 21) u85 85),Z1115,Z1115⟩,(R u108 (R Z2274 u100 100) 108),Z3266⟩,⟨⟨(R Z348 u72 72),(R (R Z4810 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u91 Z1381 91),Z7506,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2471,Z3472⟩,⟨⟨Z678,Z5321,Z678,Z678⟩,Z1552,(R Z2776 u38 38),Z3866⟩,⟨⟨Z796,Z6940,Z796,Z796⟩,(R u101 Z1898 101),(R u121 Z2976 121),Z4232⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4680,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1156,Z7296,Z1156,Z1156⟩,Z2329,Z3283⟩,⟨⟨Z506,(R (R Z4845 u8 8) u72 72),Z506,Z506⟩,⟨(R u91 Z1422 91),(R (R Z7572 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u52 (R u34 Z2557 34) 52),Z3603⟩,⟨⟨Z700,Z5461,Z700,Z700⟩,(R u91 Z1592 91),Z2830,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z883,(R (R Z6969 u21 21) u85 85),Z883,Z883⟩,(R u104 (R u101 Z1987 101) 104),(R u121 Z3138 121),Z4320⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4730,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1225 u8 8),(R (R Z7365 u35 35) u99 99),(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2381,Z3306⟩,⟨⟨Z560,(R (R Z4888 u8 8) u72 72),Z560,Z560⟩,⟨(R Z1496 u89 89),(R (R Z7621 u21 21) u85 85),(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u52 Z2649 52),Z3708⟩,⟨⟨Z721,Z5597,Z721,Z721⟩,Z1640,(R u52 Z2866 52),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨(R u27 Z941 27),Z7037,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u121 Z2106 121),Z3188,Z4468⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4780 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1324,(R (R Z7422 u21 21) u85 85),Z1324,Z1324⟩,Z2435,Z3380⟩,⟨⟨Z621,Z4979,Z621,Z621⟩,⟨Z1530,(R (R Z7784 u35 35) u99 99),Z1530,Z1530⟩,(R u52 Z2665 52),Z3811⟩,⟨⟨Z765,Z6906,Z765,Z765⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2939 121),Z4100⟩,⟨⟨(R u68 Z1018 68),(R (R Z7193 u35 35) u99 99),(R u68 Z1018 68),(R u68 Z1018 68)⟩,(R (R (R Z2194 u35 35) u44 44) u59 59),Z3210,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4646,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1136,Z7232,Z1136,Z1136⟩,(R u37 Z2285 37),Z3270⟩,⟨⟨(R u1 Z411 1),(R (R Z4820 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7516,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R u104 Z2475 104),Z3550⟩,⟨⟨Z682,Z5419,Z682,Z682⟩,(R u27 Z1559 27),Z2790,Z3880⟩,⟨⟨Z806,(R (R Z6946 u21 21) u85 85),Z806,Z806⟩,(R u101 Z1903 101),(R u121 Z2982 121),Z4250⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4688,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1193,(R (R Z7321 u21 21) u85 85),Z1193,Z1193⟩,(R Z2353 u38 38),Z3292⟩,⟨⟨Z510,(R (R Z4854 u8 8) u72 72),Z510,Z510⟩,⟨(R u91 Z1426 91),(R (R Z7577 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R (R Z2588 u98 98) u116 116),Z3615⟩,⟨⟨Z705,Z5479,Z705,Z705⟩,Z1603,Z2840,(R (R Z3992 u8 8) u72 72)⟩,⟨⟨Z901,Z6977,Z901,Z901⟩,(R u101 Z2000 101),(R u121 Z3149 121),Z4360⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4757 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1229,Z7383,Z1229,Z1229⟩,Z2392,Z3310⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R (R Z4893 u8 8) u72 72),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1504,(R (R Z7626 u21 21) u85 85),Z1504,Z1504⟩,(R u52 (R u36 Z2653 36) 52),Z3742⟩,⟨⟨Z726,Z5656,Z726,Z726⟩,Z1646,Z2874,(R (R Z4030 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),Z7090,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u34 Z2135 34),Z3195,Z4518⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4787 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1350,Z7438,Z1350,Z1350⟩,Z2451,Z3388⟩,⟨⟨Z648,Z5069,Z648,Z648⟩,⟨Z1536,(R (R Z7790 u35 35) u99 99),Z1536,Z1536⟩,(R u37 Z2706 37),Z3817⟩,⟨⟨Z772,Z6916,Z772,Z772⟩,(R u37 Z1880 37),Z2946,Z4120⟩,⟨⟨(R u68 Z1032 68),Z7201,(R u68 Z1032 68),(R u68 Z1032 68)⟩,(R (R Z2222 u99 99) u123 123),(R Z3234 u59 59),Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,Z7246,Z1140,Z1140⟩,(R u101 Z2310 101),Z3274⟩,⟨⟨Z471,(R (R Z4827 u8 8) u72 72),Z471,Z471⟩,⟨(R u27 Z1397 27),Z7552,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u108 Z2480 108),Z3566⟩,⟨⟨Z686,Z5436,Z686,Z686⟩,(R u27 Z1571 27),Z2802,Z3885⟩,⟨⟨Z816,Z6956,Z816,Z816⟩,(R u104 (R u101 Z1935 101) 104),(R u108 Z3097 108),Z4288⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4698,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1197 u85 85),(R (R Z7329 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2367,Z3297⟩,⟨⟨(R u27 Z531 27),(R (R Z4858 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1430 91),(R (R Z7585 u21 21) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2592 u98 98),Z3637⟩,⟨⟨Z711,Z5498,Z711,Z711⟩,Z1622,Z2853,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z920,Z6986,Z920,Z920⟩,(R u104 (R (R Z2060 u72 72) u100 100) 104),Z3172,Z4426⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),(R (R Z4765 u8 8) u72 72),(R (R u68 Z191 68) u100 100),(R (R u68 Z191 68) u100 100)⟩,⟨Z1236,(R (R Z7402 u35 35) u99 99),Z1236,Z1236⟩,Z2411,Z3331⟩,⟨⟨(R u108 (R u68 Z600 68) 108),(R (R Z4900 u8 8) u72 72),(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1508,(R (R Z7654 u35 35) u99 99),Z1508,Z1508⟩,(R u52 (R u36 Z2657 36) 52),Z3749⟩,⟨⟨Z739,Z5732,Z739,Z739⟩,Z1651,(R u104 Z2899 104),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),Z7173,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u108 Z2147 108),Z3202,Z4530⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R Z4796 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1356 u89 89),(R (R Z7460 u35 35) u99 99),(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u108 Z2462 108),Z3434⟩,⟨⟨Z670,Z5097,Z670,Z670⟩,⟨Z1541,Z7842,Z1541,Z1541⟩,(R u101 Z2734 101),Z3824⟩,⟨⟨Z776,Z6921,Z776,Z776⟩,(R u101 Z1890 101),(R u57 Z2950 57),Z4158⟩,⟨⟨Z1107,Z7212,Z1107,Z1107⟩,(R u108 Z2256 108),Z3252,Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4672,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1145 u85 85),(R (R Z7263 u35 35) u99 99),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u101 Z2317 101),Z3278⟩,⟨⟨Z497,(R (R Z4835 u8 8) u72 72),Z497,Z497⟩,⟨(R u27 Z1401 27),Z7564,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2537,Z3578⟩,⟨⟨Z690,Z5448,Z690,Z690⟩,(R u91 Z1585 91),Z2815,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),(R (R (R (R Z6962 u21 21) u35 35) u85 85) u99 99),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u37 Z1972 37),(R u57 Z3118 57),Z4304⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1206,Z7338,Z1206,Z1206⟩,Z2377,Z3301⟩,⟨⟨(R u91 Z554 91),(R (R Z4883 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1476,(R (R (R (R Z7602 u21 21) u35 35) u85 85) u99 99),Z1476,Z1476⟩,(R (R (R Z2644 u99 99) u116 116) u123 123),Z3663⟩,⟨⟨Z715,Z5521,Z715,Z715⟩,Z1628,Z2859,(R (R Z4014 u8 8) u72 72)⟩,⟨⟨Z930,(R (R Z7006 u35 35) u99 99),Z930,Z930⟩,Z2064,Z3180,Z4456⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4773 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1245,(R (R (R (R Z7414 u21 21) u35 35) u85 85) u99 99),Z1245,Z1245⟩,Z2429,Z3373⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4955,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1524,Z7676,Z1524,Z1524⟩,(R u52 (R u36 Z2661 36) 52),Z3760⟩,⟨⟨Z759,Z6901,Z759,Z759⟩,Z1655,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4046 u8 8) u72 72)⟩,⟨⟨Z989,Z7183,Z989,Z989⟩,Z2162,Z3206,Z4546⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R Z4805 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1372 27),(R (R (R (R Z7492 u21 21) u35 35) u85 85) u99 99),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u108 Z2467 108),Z3446⟩,⟨⟨Z674,Z5259,Z674,Z674⟩,Z1545,Z2762,Z3859⟩,⟨⟨Z781,(R (R Z6933 u21 21) u85 85),Z781,Z781⟩,(R u101 Z1894 101),(R u57 Z2956 57),Z4186⟩,⟨⟨Z1111,(R (R Z7216 u21 21) u85 85),Z1111,Z1111⟩,(R u108 Z2265 108),(R Z3260 u123 123),Z4622⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4636,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1132,(R (R Z7225 u21 21) u85 85),Z1132,Z1132⟩,(R u108 (R Z2275 u100 100) 108),Z3267⟩,⟨⟨(R Z349 u72 72),(R (R Z4811 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u91 Z1387 91),Z7507,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u108 (R u104 Z2472 104) 108),Z3488⟩,⟨⟨Z679,Z5403,Z679,Z679⟩,Z1553,(R Z2777 u38 38),Z3868⟩,⟨⟨(R Z798 u8 8),Z6941,(R Z798 u8 8),(R Z798 u8 8)⟩,(R u101 Z1899 101),(R u121 Z2977 121),Z4240⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4682,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1158,Z7301,Z1158,Z1158⟩,Z2341,Z3284⟩,⟨⟨Z507,(R (R Z4846 u8 8) u72 72),Z507,Z507⟩,⟨(R u91 Z1423 91),(R (R Z7573 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u34 Z2560 34),Z3604⟩,⟨⟨Z702,Z5462,Z702,Z702⟩,(R u91 Z1596 91),Z2834,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z894,(R (R Z6970 u21 21) u85 85),Z894,Z894⟩,(R u104 (R u101 Z1988 101) 104),(R u121 Z3142 121),Z4346⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4732,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1226 u8 8),(R (R Z7367 u35 35) u99 99),(R Z1226 u8 8),(R Z1226 u8 8)⟩,Z2382,Z3307⟩,⟨⟨Z565,(R (R Z4890 u8 8) u72 72),Z565,Z565⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7622 u21 21) u85 85),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R u52 (R u36 Z2650 36) 52),Z3716⟩,⟨⟨Z722,Z5602,Z722,Z722⟩,Z1642,Z2868,(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),Z7038,(R u27 Z945 27),(R u27 Z945 27)⟩,Z2112,Z3192,Z4470⟩⟩,⟨⟨⟨Z247,(R (R Z4781 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1330 u25 25),(R (R Z7425 u35 35) u99 99),(R Z1330 u25 25),(R Z1330 u25 25)⟩,Z2438,Z3382⟩,⟨⟨Z640,Z5000,Z640,Z640⟩,⟨Z1533,(R (R Z7786 u35 35) u99 99),Z1533,Z1533⟩,(R u52 (R u36 Z2667 36) 52),Z3813⟩,⟨⟨Z766,Z6911,Z766,Z766⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2940 121),Z4108⟩,⟨⟨(R u68 Z1021 68),Z7196,(R u68 Z1021 68),(R u68 Z1021 68)⟩,(R (R (R Z2195 u35 35) u44 44) u59 59),Z3211,Z4598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4648,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1137,Z7233,Z1137,Z1137⟩,(R u37 Z2291 37),Z3271⟩,⟨⟨(R u65 Z437 65),(R (R Z4821 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,Z7519,Z1394,Z1394⟩,(R u104 Z2476 104),Z3551⟩,⟨⟨Z683,Z5431,Z683,Z683⟩,(R u27 Z1560 27),Z2792,Z3881⟩,⟨⟨Z809,Z6947,Z809,Z809⟩,(R u101 Z1904 101),Z3052,Z4256⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4690,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1194,(R (R (R (R Z7323 u21 21) u35 35) u85 85) u99 99),Z1194,Z1194⟩,(R Z2354 u38 38),Z3293⟩,⟨⟨Z511,(R (R Z4855 u8 8) u72 72),Z511,Z511⟩,⟨(R u91 Z1427 91),(R (R (R (R Z7579 u21 21) u35 35) u85 85) u99 99),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2589 u116 116),Z3620⟩,⟨⟨Z706,Z5488,Z706,Z706⟩,Z1606,Z2841,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z909,Z6979,Z909,Z909⟩,(R u104 Z2051 104),(R u121 Z3150 121),Z4366⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),(R (R Z4761 u8 8) u72 72),(R (R u68 Z188 68) u72 72),(R (R u68 Z188 68) u72 72)⟩,⟨Z1231,Z7390,Z1231,Z1231⟩,Z2398,Z3313⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z4897 u8 8) u72 72),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1505,(R (R Z7630 u21 21) u85 85),Z1505,Z1505⟩,(R u52 Z2654 52),Z3743⟩,⟨⟨Z728,Z5658,Z728,Z728⟩,Z1647,(R u104 Z2888 104),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),(R (R (R (R Z7098 u21 21) u35 35) u85 85) u99 99),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u34 Z2137 34),Z3197,Z4520⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z4788 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1352,(R (R Z7455 u35 35) u99 99),Z1352,Z1352⟩,(R (R Z2456 u40 40) u44 44),Z3390⟩,⟨⟨Z665,Z5089,Z665,Z665⟩,⟨Z1538,(R (R Z7794 u35 35) u99 99),Z1538,Z1538⟩,(R u37 Z2708 37),Z3818⟩,⟨⟨Z773,Z6917,Z773,Z773⟩,(R u37 Z1885 37),(R u57 Z2947 57),Z4122⟩,⟨⟨(R Z1037 u116 116),(R (R Z7202 u21 21) u85 85),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u108 Z2250 108),(R Z3237 u59 59),Z4606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4660,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1141,(R (R Z7259 u35 35) u99 99),Z1141,Z1141⟩,(R u101 Z2311 101),Z3275⟩,⟨⟨Z475,(R (R Z4832 u8 8) u72 72),Z475,Z475⟩,⟨(R u27 Z1398 27),Z7554,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u104 Z2481 104),Z3572⟩,⟨⟨Z687,Z5437,Z687,Z687⟩,(R u27 Z1572 27),Z2803,Z3887⟩,⟨⟨Z819,Z6958,Z819,Z819⟩,(R u101 Z1940 101),(R (R Z3100 u116 116) u123 123),Z4292⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4700,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1198 u85 85),(R (R Z7331 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2371,Z3298⟩,⟨⟨(R u91 Z541 91),(R (R Z4872 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1447,(R (R Z7587 u21 21) u85 85),Z1447,Z1447⟩,(R (R Z2593 u98 98) u116 116),Z3639⟩,⟨⟨Z712,Z5506,Z712,Z712⟩,Z1623,Z2855,(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z922,Z6989,Z922,Z922⟩,(R u104 (R Z2061 u72 72) 104),Z3173,Z4446⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u100 100),(R (R Z4766 u8 8) u72 72),(R (R (R u68 Z192 68) u72 72) u100 100),(R (R (R u68 Z192 68) u72 72) u100 100)⟩,⟨Z1238,Z7405,Z1238,Z1238⟩,Z2418,Z3333⟩,⟨⟨(R u68 Z602 68),(R (R Z4901 u8 8) u72 72),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1510,(R (R Z7655 u35 35) u99 99),Z1510,Z1510⟩,(R u52 Z2658 52),Z3750⟩,⟨⟨Z753,Z5741,Z753,Z753⟩,Z1652,(R u104 Z2901 104),(R (R Z4040 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),Z7177,(R u91 Z980 91),(R u91 Z980 91)⟩,Z2150,Z3203,Z4532⟩⟩,⟨⟨⟨(R Z297 u72 72),(R (R Z4797 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1357 u89 89),Z7481,(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u104 Z2463 104),Z3439⟩,⟨⟨Z671,Z5099,Z671,Z671⟩,⟨Z1542,Z7846,Z1542,Z1542⟩,(R u101 Z2738 101),Z3835⟩,⟨⟨Z777,Z6926,Z777,Z777⟩,(R u101 Z1891 101),(R u57 Z2952 57),Z4164⟩,⟨⟨Z1108,Z7213,Z1108,Z1108⟩,(R u108 Z2259 108),Z3257,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4674,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1146 u85 85),(R (R Z7264 u35 35) u99 99),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u101 Z2320 101),Z3279⟩,⟨⟨Z498,(R (R Z4836 u8 8) u72 72),Z498,Z498⟩,⟨(R u27 Z1403 27),Z7565,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2541,Z3589⟩,⟨⟨Z691,Z5452,Z691,Z691⟩,(R u91 Z1586 91),Z2821,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),(R (R Z6965 u21 21) u85 85),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u37 Z1973 37),(R u121 Z3132 121),Z4308⟩⟩,⟨⟨⟨Z88,Z4720,Z88,Z88⟩,⟨Z1219,(R (R Z7344 u35 35) u99 99),Z1219,Z1219⟩,Z2378,Z3302⟩,⟨⟨(R u91 Z555 91),(R (R Z4885 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1483,(R (R (R (R Z7603 u21 21) u35 35) u85 85) u99 99),Z1483,Z1483⟩,(R (R (R Z2645 u99 99) u116 116) u123 123),Z3666⟩,⟨⟨Z716,Z5587,Z716,Z716⟩,Z1629,(R u52 Z2860 52),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z932,Z7022,Z932,Z932⟩,(R u57 Z2067 57),Z3181,Z4458⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4776 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1251 u72 72),(R (R Z7417 u21 21) u85 85),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2430,Z3375⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z4959,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1526,(R (R Z7699 u35 35) u99 99),Z1526,Z1526⟩,(R u52 Z2662 52),Z3762⟩,⟨⟨Z760,Z6902,Z760,Z760⟩,Z1656,(R u121 Z2931 121),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨(R u52 Z1002 52),Z7188,(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R Z2168 u98 98),Z3207,Z4548⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z4806 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7495 u21 21) u85 85),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u108 Z2468 108),Z3449⟩,⟨⟨Z675,Z5262,Z675,Z675⟩,Z1546,Z2768,Z3860⟩,⟨⟨Z783,Z6934,Z783,Z783⟩,(R u101 Z1895 101),(R u121 Z2973 121),Z4210⟩,⟨⟨Z1112,(R (R (R (R Z7218 u21 21) u35 35) u85 85) u99 99),Z1112,Z1112⟩,(R u108 Z2268 108),(R Z3262 u123 123),Z4626⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1133,(R (R Z7226 u21 21) u85 85),Z1133,Z1133⟩,Z2276,Z3268⟩,⟨⟨(R Z350 u72 72),(R (R Z4812 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u91 Z1388 91),Z7509,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u108 Z2473 108),Z3545⟩,⟨⟨Z680,Z5405,Z680,Z680⟩,(R u27 Z1554 27),(R Z2778 u38 38),Z3873⟩,⟨⟨(R Z799 u8 8),Z6943,(R Z799 u8 8),(R Z799 u8 8)⟩,(R u101 Z1901 101),(R u121 Z2978 121),Z4242⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4684,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1181,Z7314,Z1181,Z1181⟩,(R Z2350 u38 38),Z3288⟩,⟨⟨Z508,(R (R Z4852 u8 8) u72 72),Z508,Z508⟩,⟨(R u91 Z1424 91),(R (R Z7575 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2574,Z3613⟩,⟨⟨Z703,Z5463,Z703,Z703⟩,(R u91 Z1597 91),Z2837,(R (R Z3988 u8 8) u72 72)⟩,⟨⟨Z896,Z6971,Z896,Z896⟩,(R u101 Z1998 101),(R u121 Z3143 121),Z4348⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4747 u8 8) u72 72),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1227 u8 8),(R (R Z7368 u35 35) u99 99),(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2388,Z3308⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R Z4891 u8 8) u72 72),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1500,(R (R Z7624 u21 21) u85 85),Z1500,Z1500⟩,(R u52 Z2651 52),Z3718⟩,⟨⟨Z723,Z5603,Z723,Z723⟩,Z1643,(R u52 Z2870 52),(R (R Z4026 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),Z7056,(R u27 Z954 27),(R u27 Z954 27)⟩,Z2117,Z3193,Z4500⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4783 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1331 u25 25),Z7428,(R Z1331 u25 25),(R Z1331 u25 25)⟩,Z2439,Z3384⟩,⟨⟨Z645,Z5058,Z645,Z645⟩,⟨Z1534,(R (R Z7788 u35 35) u99 99),Z1534,Z1534⟩,Z2700,Z3814⟩,⟨⟨Z770,Z6912,Z770,Z770⟩,(R u36 (R u34 Z1726 34) 36),(R u121 Z2942 121),Z4114⟩,⟨⟨(R u68 Z1027 68),Z7197,(R u68 Z1027 68),(R u68 Z1027 68)⟩,(R u108 Z2197 108),Z3219,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4650,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1138,Z7236,Z1138,Z1138⟩,(R u101 Z2304 101),Z3272⟩,⟨⟨(R u65 Z441 65),(R (R Z4822 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1395 27),(R (R Z7534 u35 35) u99 99),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u108 (R u104 Z2478 104) 108),Z3563⟩,⟨⟨Z684,Z5432,Z684,Z684⟩,(R u27 Z1564 27),Z2794,Z3882⟩,⟨⟨Z813,Z6948,Z813,Z813⟩,(R u104 (R u101 Z1933 101) 104),(R (R Z3075 u44 44) u59 59),Z4264⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4692,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1195 u85 85),(R (R Z7326 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R Z2355 u38 38),Z3294⟩,⟨⟨(R u27 Z518 27),(R (R Z4856 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1428 91),(R (R Z7582 u21 21) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R (R Z2590 u98 98) u116 116),Z3632⟩,⟨⟨Z708,Z5494,Z708,Z708⟩,Z1620,Z2847,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z910,Z6980,Z910,Z910⟩,(R u104 (R Z2058 u100 100) 104),Z3155,Z4400⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u100 100),(R (R Z4762 u8 8) u72 72),(R (R (R u68 Z189 68) u72 72) u100 100),(R (R (R u68 Z189 68) u72 72) u100 100)⟩,⟨Z1232,Z7391,Z1232,Z1232⟩,Z2401,Z3314⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R Z4898 u8 8) u72 72),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1506,(R (R Z7631 u21 21) u85 85),Z1506,Z1506⟩,(R u52 (R u36 Z2655 36) 52),Z3746⟩,⟨⟨Z729,Z5662,Z729,Z729⟩,Z1648,(R u104 Z2893 104),(R (R Z4034 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),Z7113,(R u91 Z971 91),(R u91 Z971 91)⟩,(R Z2140 u44 44),Z3200,Z4522⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z4793 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1353,(R (R Z7456 u35 35) u99 99),Z1353,Z1353⟩,(R Z2458 u44 44),Z3417⟩,⟨⟨Z666,Z5090,Z666,Z666⟩,⟨Z1539,(R (R Z7795 u35 35) u99 99),Z1539,Z1539⟩,(R u101 Z2729 101),Z3820⟩,⟨⟨Z774,(R (R Z6919 u21 21) u85 85),Z774,Z774⟩,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R u57 Z2948 57),Z4138⟩,⟨⟨Z1095,Z7209,Z1095,Z1095⟩,(R u108 Z2252 108),Z3245,Z4608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4666,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1143 u85 85),(R (R Z7260 u35 35) u99 99),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u101 Z2313 101),Z3276⟩,⟨⟨Z478,(R (R Z4833 u8 8) u72 72),Z478,Z478⟩,⟨(R u27 Z1399 27),Z7555,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u121 Z2516 121),Z3574⟩,⟨⟨Z688,Z5441,Z688,Z688⟩,(R u91 Z1580 91),Z2804,Z3890⟩,⟨⟨Z822,(R (R Z6959 u21 21) u85 85),Z822,Z822⟩,(R u101 Z1941 101),Z3105,Z4296⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4708,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1200 u85 85),(R (R Z7334 u35 35) u99 99),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2374,Z3299⟩,⟨⟨(R u91 Z544 91),(R (R Z4876 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R (R (R Z7599 u21 21) u35 35) u85 85) u99 99),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R (R (R Z2641 u99 99) u116 116) u123 123),Z3641⟩,⟨⟨Z713,Z5507,Z713,Z713⟩,Z1626,Z2856,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z924,(R (R Z7003 u35 35) u99 99),Z924,Z924⟩,(R u104 (R (R Z2062 u72 72) u100 100) 104),Z3174,Z4448⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u100 100),(R (R Z4767 u8 8) u72 72),(R (R (R u68 Z193 68) u72 72) u100 100),(R (R (R u68 Z193 68) u72 72) u100 100)⟩,⟨Z1240,Z7408,Z1240,Z1240⟩,Z2424,Z3341⟩,⟨⟨(R u108 Z604 108),(R (R Z4902 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1513,(R (R Z7657 u35 35) u99 99),Z1513,Z1513⟩,(R u52 (R u36 Z2659 36) 52),Z3756⟩,⟨⟨Z754,Z5745,Z754,Z754⟩,Z1653,(R u104 Z2905 104),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R u91 Z982 91),(R (R Z7179 u35 35) u99 99),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u108 Z2156 108),Z3204,Z4540⟩⟩,⟨⟨⟨Z298,(R (R Z4802 u8 8) u72 72),Z298,Z298⟩,⟨(R u27 Z1363 27),(R (R Z7489 u21 21) u85 85),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2464,Z3441⟩,⟨⟨Z672,Z5100,Z672,Z672⟩,Z1543,(R u101 Z2740 101),Z3854⟩,⟨⟨Z778,Z6927,Z778,Z778⟩,(R u101 Z1892 101),(R u57 Z2953 57),Z4176⟩,⟨⟨Z1109,Z7214,Z1109,Z1109⟩,(R u108 Z2261 108),(R Z3258 u123 123),Z4618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4676,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1147,Z7281,Z1147,Z1147⟩,(R u101 Z2322 101),Z3280⟩,⟨⟨Z501,(R (R Z4843 u8 8) u72 72),Z501,Z501⟩,⟨(R u27 Z1404 27),(R (R Z7567 u21 21) u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u52 (R u34 Z2553 34) 52),Z3591⟩,⟨⟨Z698,Z5457,Z698,Z698⟩,(R u91 Z1590 91),Z2824,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),(R (R Z6966 u21 21) u85 85),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u37 Z1974 37),(R u121 Z3136 121),Z4312⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4724,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1222 u8 8),Z7347,(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2379,Z3303⟩,⟨⟨(R u91 Z557 91),(R (R Z4886 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R (R (R Z7604 u21 21) u35 35) u85 85) u99 99),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R (R Z2646 u99 99) u123 123),Z3668⟩,⟨⟨Z717,Z5590,Z717,Z717⟩,Z1634,Z2861,(R (R Z4018 u8 8) u72 72)⟩,⟨⟨Z933,Z7026,Z933,Z933⟩,(R u121 Z2093 121),Z3186,Z4464⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4777 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1252 u72 72),(R (R Z7418 u21 21) u85 85),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2432,Z3376⟩,⟨⟨(R u108 Z610 108),Z4972,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1527,Z7721,Z1527,Z1527⟩,(R u52 (R u36 Z2663 36) 52),Z3763⟩,⟨⟨Z761,(R (R Z6904 u21 21) u85 85),Z761,Z761⟩,Z1657,(R u121 Z2932 121),Z4088⟩,⟨⟨(R u52 Z1007 52),Z7190,(R u52 Z1007 52),(R u52 Z1007 52)⟩,Z2170,Z3208,Z4552⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (R Z4807 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1379 91),(R (R Z7496 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u104 Z2469 104),Z3469⟩,⟨⟨Z676,Z5266,Z676,Z676⟩,Z1548,Z2771,Z3861⟩,⟨⟨Z784,Z6935,Z784,Z784⟩,(R u101 Z1896 101),(R u121 Z2974 121),Z4220⟩,⟨⟨Z1113,(R (R Z7221 u21 21) u85 85),Z1113,Z1113⟩,(R u108 (R Z2271 u100 100) 108),Z3264,Z4628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1135,(R (R Z7229 u35 35) u99 99),Z1135,Z1135⟩,(R u37 Z2278 37),Z3269⟩,⟨⟨Z406,(R (R Z4815 u8 8) u72 72),Z406,Z406⟩,⟨(R u91 Z1390 91),Z7510,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u108 Z2474 108),Z3546⟩,⟨⟨Z681,Z5409,Z681,Z681⟩,(R u27 Z1558 27),(R Z2779 u38 38),Z3875⟩,⟨⟨(R Z801 u8 8),Z6945,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u101 Z1902 101),(R u121 Z2979 121),Z4246⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4686,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1183,Z7317,Z1183,Z1183⟩,(R Z2351 u38 38),Z3291⟩,⟨⟨Z509,(R (R Z4853 u8 8) u72 72),Z509,Z509⟩,⟨(R u91 Z1425 91),(R (R Z7576 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2585,Z3614⟩,⟨⟨Z704,Z5474,Z704,Z704⟩,(R u91 Z1598 91),Z2839,(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z898,Z6976,Z898,Z898⟩,(R u101 Z1999 101),(R u121 Z3144 121),Z4352⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4753 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1228,(R (R Z7369 u35 35) u99 99),Z1228,Z1228⟩,Z2389,Z3309⟩,⟨⟨(R Z588 u44 44),(R (R Z4892 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1501,(R (R Z7625 u21 21) u85 85),Z1501,Z1501⟩,(R u52 Z2652 52),Z3722⟩,⟨⟨Z724,Z5655,Z724,Z724⟩,Z1644,(R u52 Z2872 52),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),(R (R Z7059 u35 35) u99 99),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u34 Z2126 34),Z3194,Z4510⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4786 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1345,(R (R Z7435 u35 35) u99 99),Z1345,Z1345⟩,Z2445,Z3386⟩,⟨⟨Z647,Z5062,Z647,Z647⟩,⟨Z1535,(R (R Z7789 u35 35) u99 99),Z1535,Z1535⟩,(R u37 Z2703 37),Z3816⟩,⟨⟨Z771,Z6915,Z771,Z771⟩,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4116⟩,⟨⟨(R u68 Z1029 68),Z7200,(R u68 Z1029 68),(R u68 Z1029 68)⟩,(R u108 Z2203 108),(R Z3233 u59 59),Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4652,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1139,Z7242,Z1139,Z1139⟩,(R u101 Z2307 101),Z3273⟩,⟨⟨Z459,(R (R Z4823 u8 8) u72 72),Z459,Z459⟩,⟨(R u27 Z1396 27),(R (R Z7538 u35 35) u99 99),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u108 (R u104 Z2479 104) 108),Z3564⟩,⟨⟨Z685,Z5434,Z685,Z685⟩,(R u27 Z1566 27),Z2800,Z3883⟩,⟨⟨Z815,Z6954,Z815,Z815⟩,(R u104 (R u101 Z1934 101) 104),(R u108 Z3090 108),Z4280⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4696,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1196 u85 85),(R (R Z7327 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2362,Z3295⟩,⟨⟨(R u27 Z522 27),(R (R Z4857 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1429 91),(R (R Z7583 u21 21) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R Z2591 u98 98) u116 116),Z3635⟩,⟨⟨Z709,Z5496,Z709,Z709⟩,Z1621,Z2852,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨Z914,(R (R Z6983 u35 35) u99 99),Z914,Z914⟩,(R u104 (R (R Z2059 u72 72) u100 100) 104),Z3158,Z4408⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u100 100),(R (R Z4763 u8 8) u72 72),(R (R (R u68 Z190 68) u72 72) u100 100),(R (R (R u68 Z190 68) u72 72) u100 100)⟩,⟨Z1234,Z7399,Z1234,Z1234⟩,Z2406,Z3315⟩,⟨⟨(R u108 Z595 108),(R (R Z4899 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1507,Z7640,Z1507,Z1507⟩,(R u52 Z2656 52),Z3747⟩,⟨⟨Z733,Z5685,Z733,Z733⟩,Z1649,(R u104 Z2895 104),(R (R Z4036 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),Z7165,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u108 Z2144 108),Z3201,Z4528⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R Z4795 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1355 u89 89),(R (R Z7458 u35 35) u99 99),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R (R Z2460 u40 40) u44 44),Z3432⟩,⟨⟨Z669,Z5096,Z669,Z669⟩,⟨Z1540,(R (R Z7796 u35 35) u99 99),Z1540,Z1540⟩,(R u101 Z2732 101),Z3823⟩,⟨⟨Z775,Z6920,Z775,Z775⟩,(R u101 Z1889 101),(R u57 Z2949 57),Z4146⟩,⟨⟨Z1106,Z7210,Z1106,Z1106⟩,(R u108 Z2255 108),Z3247,Z4610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4668,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1144 u85 85),(R (R Z7262 u35 35) u99 99),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u101 Z2316 101),Z3277⟩,⟨⟨Z481,(R (R Z4834 u8 8) u72 72),Z481,Z481⟩,⟨(R u27 Z1400 27),Z7558,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u121 Z2529 121),Z3575⟩,⟨⟨Z689,Z5443,Z689,Z689⟩,(R u91 Z1584 91),Z2806,(R (R Z3974 u8 8) u72 72)⟩,⟨⟨(R Z825 u72 72),(R (R Z6960 u21 21) u85 85),(R Z825 u72 72),(R Z825 u72 72)⟩,Z1958,(R u57 Z3106 57),Z4300⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4712,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1201,Z7337,Z1201,Z1201⟩,Z2376,Z3300⟩,⟨⟨(R u91 Z550 91),(R (R Z4882 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1470 u25 25),(R (R (R (R Z7600 u21 21) u35 35) u85 85) u99 99),(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R (R Z2642 u116 116) u123 123),Z3661⟩,⟨⟨Z714,Z5508,Z714,Z714⟩,Z1627,Z2858,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z926,(R (R Z7004 u35 35) u99 99),Z926,Z926⟩,(R u104 (R (R Z2063 u72 72) u100 100) 104),Z3178,Z4450⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4770 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1242,(R (R Z7412 u21 21) u85 85),Z1242,Z1242⟩,Z2427,Z3372⟩,⟨⟨(R u68 Z605 68),(R (R Z4903 u8 8) u72 72),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1515,(R (R Z7658 u35 35) u99 99),Z1515,Z1515⟩,(R u52 Z2660 52),Z3758⟩,⟨⟨Z757,Z5854,Z757,Z757⟩,Z1654,(R Z2907 u116 116),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z985,Z7182,Z985,Z985⟩,(R u108 Z2159 108),Z3205,Z4542⟩⟩,⟨⟨⟨Z300,(R (R Z4804 u8 8) u72 72),Z300,Z300⟩,⟨(R u27 Z1365 27),(R (R Z7490 u21 21) u85 85),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u108 (R u104 Z2466 104) 108),Z3443⟩,⟨⟨Z673,Z5230,Z673,Z673⟩,Z1544,Z2753,Z3858⟩,⟨⟨Z780,Z6931,Z780,Z780⟩,(R u101 Z1893 101),(R u57 Z2955 57),Z4178⟩,⟨⟨Z1110,(R (R Z7215 u21 21) u85 85),Z1110,Z1110⟩,(R u108 Z2262 108),(R Z3259 u123 123),Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4678,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,(R (R Z7294 u21 21) u85 85),Z1148,Z1148⟩,Z2325,Z3282⟩,⟨⟨Z504,(R (R Z4844 u8 8) u72 72),Z504,Z504⟩,⟨(R u91 Z1421 91),(R (R (R (R Z7569 u21 21) u35 35) u85 85) u99 99),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u52 Z2554 52),Z3593⟩,⟨⟨Z699,Z5458,Z699,Z699⟩,(R u91 Z1591 91),Z2829,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),(R (R Z6968 u21 21) u85 85),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u104 (R u101 Z1986 101) 104),(R u121 Z3137 121),Z4318⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4728,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1224 u8 8),(R (R Z7364 u35 35) u99 99),(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z2380,Z3305⟩,⟨⟨(R u91 Z558 91),(R (R Z4887 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7618 u21 21) u85 85),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u52 Z2648 52),Z3670⟩,⟨⟨Z719,Z5591,Z719,Z719⟩,Z1636,Z2863,(R (R Z4020 u8 8) u72 72)⟩,⟨⟨Z934,Z7030,Z934,Z934⟩,(R u121 Z2096 121),Z3187,Z4466⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4778 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1307,(R (R Z7421 u21 21) u85 85),Z1307,Z1307⟩,Z2434,Z3378⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4974,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1528,(R (R Z7782 u35 35) u99 99),Z1528,Z1528⟩,(R u52 (R u36 Z2664 36) 52),Z3810⟩,⟨⟨Z763,Z6905,Z763,Z763⟩,Z1658,(R u121 Z2933 121),Z4098⟩,⟨⟨Z1016,Z7191,Z1016,Z1016⟩,(R (R Z2193 u44 44) u59 59),Z3209,Z4592⟩⟩,⟨⟨⟨Z343,(R (R Z4809 u8 8) u72 72),Z343,Z343⟩,⟨(R u91 Z1380 91),(R (R Z7498 u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u104 Z2470 104),Z3470⟩,⟨⟨Z677,Z5292,Z677,Z677⟩,Z1549,(R Z2774 u38 38),Z3864⟩,⟨⟨Z787,(R (R Z6937 u35 35) u99 99),Z787,Z787⟩,(R u101 Z1897 101),(R u121 Z2975 121),Z4226⟩,⟨⟨Z1114,(R (R Z7222 u21 21) u85 85),Z1114,Z1114⟩,(R u108 (R Z2273 u100 100) 108),Z3265,Z4630⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15864 ok15864)
