import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s35169 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9372081034554964132026) (lf 720657308803399700) (lf 90117)) (node (lf 88255274378863047984037892) (lf 107212584452107) (lf 990888681219326000) (lf 88255274378863047984037892)) (node (lf 96718788228421268019740704) (lf 8265105201110486532124) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010329681) (lf 135804450734160) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 113261375897743) (lf 70927023743041) (lf 108861986488346) (lf 113261375897743)) (node (lf 12684992677) (lf 1135014319756378152) (lf 1071986461069115460) (lf 12684992677)) (node (lf 15570903238) (lf 9150593959243499175976) (lf 15570903238) (lf 15570903238)) (node (lf 131407143297191) (lf 87966299193352) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 84628054252200188107210772) (lf 3424553) (lf 87966299488288) (lf 84628054252200188107210772)) (node (lf 9002857885867424759972) (lf 1035937878545055816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 8412670170690432434248) (lf 14295916691) (lf 14295916691)) (node (lf 110016824881924623227781164) (lf 129749620490248) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 86441664369572614550798350) (lf 3178845) (lf 9445732855025110859812) (lf 86441664369572614550798350)) (node (lf 68723570860085) (lf 1116976278525575192) (lf 68723570860085) (lf 68723570860085)) (node (lf 14967070931) (lf 1112492471583473678) (lf 14967070931) (lf 14967070931)) (node (lf 2056403) (lf 8707601871202370748430) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1335443) (lf 141304224768189) (lf 122055723565076) (lf 1335443)) (node (lf 8412526040113757855876) (lf 107212585173016) (lf 1071953475720052784) (lf 8412526040113757855876)) (node (lf 9445602264933595545760) (lf 9298194926834138529820) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 106390194929469984315408416) (lf 738668406630367240) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 10134659219) (lf 141304358969569) (lf 8117414153830718210074) (lf 10134659219)) (node (lf 1071961176731410598) (lf 900827139535339566) (lf 8781650087062056714310) (lf 1071961176731410598)) (node (lf 1794253) (lf 9298113870836938735660) (lf 1794253) (lf 1794253)) (node (lf 66528037642341) (lf 999889283538255880) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 85232590831888008332066826) (lf 3408183) (lf 1062937480238137376) (lf 85232590831888008332066826)) (node (lf 1466535) (lf 117660831318102) (lf 1466535) (lf 1466535)) (node (lf 134155184283858) (lf 1117002666804641864) (lf 134155184283858) (lf 134155184283858)) (node (lf 69826438291503) (lf 1071978764487606280) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8191075032088930599054) (lf 3539301) (lf 108864268189756) (lf 8191075032088930599054)) (node (lf 139100906021045) (lf 6641584557038233780252) (lf 139100906021045) (lf 139100906021045)) (node (lf 105181121531399715726983196) (lf 98417028759584) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 7852433461) (lf 792711605648752654) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4764803079) (lf 9445872513900345000124) (lf 990873288056537108) (lf 4764803079)) (node (lf 26940786647049) (lf 107212853608476) (lf 8191246184813662093372) (lf 26940786647049)) (node (lf 1630279) (lf 837756399626174494) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 792714901499052040) (lf 1876069) (lf 1876069))) (node (node (lf 99516339658901) (lf 3514795) (lf 9445795899922336022554) (lf 99516339658901)) (node (lf 7583703085) (lf 1026927929504596020) (lf 1062971565098647632) (lf 7583703085)) (node (lf 15906611405) (lf 1026919678603984948) (lf 15906611405) (lf 15906611405)) (node (lf 128108608430249) (lf 96761587040264) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 51129237069845) (lf 3506497) (lf 11006509092) (lf 51129237069845)) (node (lf 8120705081) (lf 1117019164512288870) (lf 8120705081) (lf 8120705081)) (node (lf 1108003719927611542) (lf 1135030259722092640) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 62129856946225) (lf 84671925010446) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6509830169) (lf 3375473) (lf 15972810820) (lf 6509830169)) (node (lf 9298023808194401697948) (lf 8412499009715336232988) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9298167940976408625308) (lf 16577790056) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2089207) (lf 1062927584633323534) (lf 2089207) (lf 2089207)))) (node (node (node (lf 221195) (lf 140204578824415) (lf 8707863083279293595668) (lf 221195)) (node (lf 8560118009301034123428) (lf 1116999920575774750) (lf 127550328799300) (lf 8560118009301034123428)) (node (lf 48933703852103) (lf 6862972514117985091624) (lf 48933703852103) (lf 48933703852103)) (node (lf 134706081079461) (lf 84666958954504) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 14429659287) (lf 3424537) (lf 120957017227296) (lf 14429659287)) (node (lf 483379) (lf 1144021520219095098) (lf 9445795937305731367006) (lf 483379)) (node (lf 13893165199) (lf 1144016568390123578) (lf 13893165199) (lf 13893165199)) (node (lf 16040943843) (lf 122052099473416) (lf 16040943843) (lf 16040943843))) (node (node (lf 121506840682645) (lf 3260747) (lf 90165859614756) (lf 121506840682645)) (node (lf 67624059232283) (lf 7822320290746845429784) (lf 67624059232283) (lf 67624059232283)) (node (lf 48933972287513) (lf 417800) (lf 48933972287513) (lf 48933972287513)) (node (lf 111225898279995991999184976) (lf 720654011073822734) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 2617548835) (lf 3539321) (lf 127558113624156) (lf 2617548835)) (node (lf 12819325103) (lf 9150422815860589019164) (lf 12819325103) (lf 12819325103)) (node (lf 140202699612375) (lf 1112497972228702268) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153058410315186360) (lf 8191345238716696985614) (lf 1153058410315186360) (lf 1153058410315186360))))) (node (node (node (node (lf 286727) (lf 70926889492541) (lf 6493992585651732906004) (lf 286727)) (node (lf 99517413499043) (lf 878294296514854936) (lf 1071953475719954480) (lf 99517413499043)) (node (lf 141300197744801) (lf 8412724189696705167388) (lf 141300197744801) (lf 141300197744801)) (node (lf 70925010313305) (lf 129754385449040) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 5435940873) (lf 70926889590849) (lf 127553684439066) (lf 5435940873)) (node (lf 1433647) (lf 878307491996762156) (lf 999907975236288582) (lf 1433647)) (node (lf 15570903238) (lf 1026913081534218280) (lf 15570903238) (lf 15570903238)) (node (lf 9076870067985174806694) (lf 1044923081459761160) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 88520954929301) (lf 3408175) (lf 1062937480237973536) (lf 88520954929301)) (node (lf 516153) (lf 1144024269602144328) (lf 516153) (lf 516153)) (node (lf 1744981) (lf 8412679177889687191624) (lf 1744981) (lf 1744981)) (node (lf 1067481769849749676) (lf 122052099637256) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 105014166282395) (lf 3342685) (lf 103365904662576) (lf 105014166282395)) (node (lf 35738221977645) (lf 6420178592157042720796) (lf 35738221977645) (lf 35738221977645)) (node (lf 16846119067) (lf 135799618797588) (lf 16846119067) (lf 16846119067)) (node (lf 1728691) (lf 9530015758) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1089541) (lf 141304224719085) (lf 792714902841458708) (lf 1089541)) (node (lf 6912598055) (lf 878288799225069596) (lf 8191345257408394657840) (lf 6912598055)) (node (lf 1597507) (lf 1144000075715706908) (lf 1597507) (lf 1597507)) (node (lf 141302345474209) (lf 78069889089544) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 14161240211) (lf 141304224751809) (lf 891797393983979546) (lf 14161240211)) (node (lf 1071961176664227982) (lf 1026927929101942830) (lf 120952453791824) (lf 1071961176664227982)) (node (lf 1925327) (lf 1116987273641852972) (lf 1925327) (lf 1925327)) (node (lf 66527500738601) (lf 11811553288) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 120407194837147) (lf 3522871) (lf 8781641058972081029152) (lf 120407194837147)) (node (lf 2023615) (lf 1026943873429831776) (lf 2023615) (lf 2023615)) (node (lf 1098999269653364884) (lf 9150548947436481200212) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 110621361578709332299202606) (lf 5682263785514463297550) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 8191210140077751713934) (lf 3539303) (lf 122058407919676) (lf 8191210140077751713934)) (node (lf 106115557138605) (lf 8264898035527627112476) (lf 106115557138605) (lf 106115557138605)) (node (lf 139103322218715) (lf 12013830180) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712114357) (lf 8707655914397899292686) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 11208351879) (lf 2089087) (lf 8117459186528457113620) (lf 11208351879)) (node (lf 57727649128457) (lf 1144021518205829148) (lf 990895278289256508) (lf 57727649128457)) (node (lf 98531217785703672605851654) (lf 8265096195010743402526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 81369229328392) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 117110136348821) (lf 3326217) (lf 738678304382681120) (lf 117110136348821)) (node (lf 7583834161) (lf 1135014320561684532) (lf 1071984262045827152) (lf 7583834161)) (node (lf 5436465223) (lf 900822187572265018) (lf 5436465223) (lf 5436465223)) (node (lf 136904835670185) (lf 990888681219162120) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 51131384602653) (lf 3195205) (lf 130852890460196) (lf 51131384602653)) (node (lf 12953526453) (lf 138551552344176) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603593) (lf 1035953266137808996) (lf 48934106603593) (lf 48934106603593)) (node (lf 70926084202545) (lf 693632413846421518) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 123705863954589) (lf 3539313) (lf 122059079008326) (lf 123705863954589)) (node (lf 4362592303) (lf 9371729701549977747484) (lf 4362592303) (lf 4362592303)) (node (lf 69825498701855) (lf 17181335680) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926621024345) (lf 8191246159524894654478) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 13691486340) (lf 9445881521099733975230) (lf 87971265249306) (lf 13691486340)) (node (lf 1044936280432255140) (lf 878297596123529256) (lf 122052099637316) (lf 1044936280432255140)) (node (lf 48933166964745) (lf 7822257249148155150376) (lf 48933166964745) (lf 48933166964745)) (node (lf 1099008066820260004) (lf 990876586591076360) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 14429708439) (lf 3244315) (lf 130852622024736) (lf 14429708439)) (node (lf 1466531) (lf 1008913531800387648) (lf 1466531) (lf 1466531)) (node (lf 1071978770998018190) (lf 900825486107148352) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727060930667) (lf 140746078846984) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12684861589) (lf 3211601) (lf 8117459195324550135844) (lf 12684861589)) (node (lf 855787295844221082) (lf 9150485864056349065240) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526963769369) (lf 103366105989128) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007733) (lf 8560009904213916385294) (lf 1007733) (lf 1007733))) (node (node (lf 15235080355) (lf 3391869) (lf 127558247841886) (lf 15235080355)) (node (lf 17114325167) (lf 7822320292945868685340) (lf 17114325167) (lf 17114325167)) (node (lf 8265145767599913156766) (lf 16576544836) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8389615675) (lf 8707908115977032499214) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 68726792364093) (lf 8117306064141126238228) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 878304192119652376) (lf 8117459201921619902512) (lf 125906229469349)) (node (lf 141300197728433) (lf 9298167905236374257692) (lf 141300197728433) (lf 141300197728433)) (node (lf 70925010313249) (lf 140754065293392) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 3288604681) (lf 70926621089889) (lf 7305703371390492999706) (lf 3288604681)) (node (lf 97318524477583) (lf 1026927928967725100) (lf 1153030364848586822) (lf 97318524477583)) (node (lf 876621) (lf 1116985074618597416) (lf 876621) (lf 876621)) (node (lf 57731273498697) (lf 11006148616) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 828750302635278484) (lf 3211569) (lf 87966836457504) (lf 828750302635278484)) (node (lf 319511) (lf 1026937276360065108) (lf 319511) (lf 319511)) (node (lf 51133264076821) (lf 8412724213885960978504) (lf 51133264076821) (lf 51133264076821)) (node (lf 1957999) (lf 140746079010824) (lf 1957999) (lf 1957999))) (node (node (lf 122606352326799) (lf 3342687) (lf 11811881008) (lf 122606352326799)) (node (lf 68723839311917) (lf 8264852999531353325596) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725718605909) (lf 1112485875318915098) (lf 68725718605909) (lf 68725718605909)) (node (lf 8121131109) (lf 120955809267726) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 2483200005) (lf 141304224653501) (lf 8117360107336654782484) (lf 2483200005)) (node (lf 15503532199) (lf 878304192388087836) (lf 8707908134668730171440) (lf 15503532199)) (node (lf 1728707) (lf 6420223629252828135454) (lf 1728707) (lf 1728707)) (node (lf 140752589668512) (lf 990869989521211400) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 46731190542357) (lf 1157564759124410560) (lf 1044919782925271066) (lf 46731190542357)) (node (lf 35737416622121) (lf 1135014320159031342) (lf 130849266401360) (lf 35737416622121)) (node (lf 1053962173398220994) (lf 864786793483468846) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 62129453998121) (lf 655368) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 981886983952629915) (lf 3522875) (lf 9445732852826087604256) (lf 981886983952629915)) (node (lf 9076653869361316282518) (lf 1135030264486920288) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 103367511432038939215151174) (lf 9298185950421209350228) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144045712696983726) (lf 6936642382528994508814) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 2214846489) (lf 3244397) (lf 140750105870396) (lf 2214846489)) (node (lf 139101174472877) (lf 9150341751067296202780) (lf 139101174472877) (lf 139101174472877)) (node (lf 123709890863261) (lf 12617932860) (lf 123709890863261) (lf 123709890863261)) (node (lf 16443547861) (lf 846754801177296910) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 891803995751956615) (lf 115457138711704186634616894) (lf 1044916484390387732) (lf 891803995751956615)) (node (lf 89464347826477860678582280) (lf 878304192522305566) (lf 990900775847247940) (lf 89464347826477860678582280)) (node (lf 7896134315035445444742) (lf 9298167906335885885470) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598382910851810972958756) (lf 1044916484389896200) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 7822230218758660702340) (lf 3178773) (lf 8191093047033168429088) (lf 7822230218758660702340)) (node (lf 106114751783081) (lf 954870335869190202) (lf 1153042459476590680) (lf 106114751783081)) (node (lf 6375989319) (lf 8486457139288823463994) (lf 6375989319) (lf 6375989319)) (node (lf 9150634525732254580904) (lf 103358656905224) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10805813403) (lf 3342661) (lf 792723699739787300) (lf 10805813403)) (node (lf 12953526441) (lf 1144050657881211000) (lf 12953526441) (lf 12953526441)) (node (lf 66526963769431) (lf 1135043453861691504) (lf 66526963769431) (lf 66526963769431)) (node (lf 62129722695729) (lf 8707556835206096961550) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 106113677893785) (lf 3539315) (lf 14898937936) (lf 106113677893785)) (node (lf 4228341791) (lf 9150395794262824747036) (lf 4228341791) (lf 4228341791)) (node (lf 105785658228184424664121374) (lf 135801497845808) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 113643491687329514818043960) (lf 999877188910710798) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1171471) (lf 70927023841401) (lf 720660608680460314) (lf 1171471)) (node (lf 59927477755949) (lf 900827139132686376) (lf 999920069864292420) (lf 59927477755949)) (node (lf 44535120437257) (lf 9297996775047603634216) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029808136231) (lf 1071941381091704840) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 48929945346057) (lf 3359007) (lf 792721501253402656) (lf 48929945346057)) (node (lf 93091568025198314593337380) (lf 1116999922857476160) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223433) (lf 9371954901322555981888) (lf 6510223433) (lf 6510223433)) (node (lf 68727060930637) (lf 999907975236206600) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 8117414157133615939732) (lf 3342673) (lf 1062939679261327396) (lf 8117414157133615939732)) (node (lf 1126004372998078618) (lf 954846691403137048) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6376104027) (lf 108863664209928) (lf 6376104027) (lf 6376104027)) (node (lf 2056437) (lf 90169483231246) (lf 2056437) (lf 2056437))) (node (node (lf 29139809902627) (lf 3359103) (lf 130857722298476) (lf 29139809902627)) (node (lf 35738221944865) (lf 900805694897848348) (lf 35738221944865) (lf 35738221944865)) (node (lf 9371950412022486253726) (lf 135805524607044) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16980599019) (lf 9445795893325266255886) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1597573) (lf 114852675792889672121417788) (lf 108861583835156) (lf 1597573)) (node (lf 8412526040113757855906) (lf 963877532842246168) (lf 990888681219424304) (lf 8412526040113757855906)) (node (lf 141300197695649) (lf 9298185919634883772444) (lf 141300197695649) (lf 141300197695649)) (node (lf 70925010214945) (lf 1112516666208354398) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 1225023082331373582) (lf 116061638510497148122693696) (lf 8191147086930162090010) (lf 1225023082331373582)) (node (lf 131403519221903) (lf 1144021519279570988) (lf 8707854103567829532742) (lf 131403519221903)) (node (lf 876635) (lf 9372080988917983051816) (lf 876635) (lf 876635)) (node (lf 62129454243881) (lf 891802890870751240) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1269787) (lf 3473717) (lf 1062937480238071840) (lf 1269787)) (node (lf 1515687) (lf 1135023667417153620) (lf 1515687) (lf 1515687)) (node (lf 102762974726248130400632900) (lf 9150611991234194735176) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856897103) (lf 1071977664975962120) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 122606218076303) (lf 3539297) (lf 129754184122416) (lf 122606218076303)) (node (lf 95507501207548606221221916) (lf 9297870667660967264284) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 68725987057693) (lf 1112519960179884058) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389566549) (lf 130851414065166) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1351813) (lf 139104664395965) (lf 846758098370002964) (lf 1351813)) (node (lf 15503581351) (lf 963877533110681628) (lf 990895278289092668) (lf 15503581351)) (node (lf 97926090784102505085681668) (lf 9150341752166807830558) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772475619) (lf 693635708220506120) (lf 15772475619) (lf 15772475619))) (node (node (lf 83418980732527781374738436) (lf 1157563659344150720) (lf 990876586591584282) (lf 83418980732527781374738436)) (node (lf 62126769446959) (lf 900827139937992756) (lf 1062970465587003472) (lf 62126769446959)) (node (lf 7315529805) (lf 7379535397975390371892) (lf 7315529805) (lf 7315529805)) (node (lf 128108608659657) (lf 15570108424) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 18143888236565) (lf 3375425) (lf 9445804910420125663264) (lf 18143888236565)) (node (lf 3825639449) (lf 1117018065000661092) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631447) (lf 9298167937122211463254) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372022478413690945710) (lf 8191020979543525720078) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6509830175) (lf 3211631) (lf 14764703812) (lf 6509830175)) (node (lf 139100905971869) (lf 774704905331245084) (lf 139100905971869) (lf 139100905971869)) (node (lf 8265136760400524181660) (lf 974928) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1040503) (lf 891790796243107854) (lf 1040503) (lf 1040503)))) (node (node (node (lf 4899282953) (lf 141304358985919) (lf 990873288056700948) (lf 4899282953)) (node (lf 101716705222821) (lf 1008913529518686238) (lf 1153030364848504900) (lf 101716705222821)) (node (lf 44535120453701) (lf 6641602578033813061672) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497681061) (lf 738675003700232200) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 2080579607) (lf 3293461) (lf 10737975328) (lf 2080579607)) (node (lf 105564995961004) (lf 1035935129162006586) (lf 1071986461069115480) (lf 105564995961004)) (node (lf 6375989263) (lf 963872582355566650) (lf 6375989263) (lf 6375989263)) (node (lf 7449976939) (lf 108856349327368) (lf 7449976939) (lf 7449976939))) (node (node (lf 12684861595) (lf 3260743) (lf 8707655926492527198244) (lf 12684861595)) (node (lf 16711622825) (lf 8264925054926368129048) (lf 16711622825) (lf 16711622825)) (node (lf 66526426882073) (lf 98415820259336) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926084153425) (lf 87970459942926) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 864779649745649816) (lf 3424633) (lf 17180917840) (lf 864779649745649816)) (node (lf 12953575611) (lf 8264979100320919928860) (lf 12953575611) (lf 12953575611)) (node (lf 123710025162911) (lf 1112511165563125808) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153058410315284712) (lf 1152999578523009038) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 113811198828687) (lf 70927023808625) (lf 738675007189975066) (lf 113811198828687)) (node (lf 130304007577765) (lf 1026927928699289640) (lf 1071978764487606340) (lf 130304007577765)) (node (lf 57730333810761) (lf 9150485872852442087464) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407277777095) (lf 792721498568917000) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 48929945329673) (lf 3326241) (lf 8781442900588476366880) (lf 48929945329673)) (node (lf 101716973625493) (lf 954873085252239432) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 9298276011418640646208) (lf 5839167571) (lf 5839167571)) (node (lf 110016824881924623630630956) (lf 5906235400) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 52229017165851) (lf 3359063) (lf 1062939679261392932) (lf 52229017165851)) (node (lf 35738222026781) (lf 9150548914451132366872) (lf 35738222026781) (lf 35738222026781)) (node (lf 14967087323) (lf 135804450734088) (lf 14967087323) (lf 14967087323)) (node (lf 2056439) (lf 738668409583337486) (lf 2056439) (lf 2056439))) (node (node (lf 29139809902597) (lf 3473791) (lf 8191201142220318539824) (lf 29139809902597)) (node (lf 96716463925156082222497824) (lf 954848890426392604) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 70925010329693) (lf 1112510067527876678) (lf 70925010329693) (lf 70925010329693)) (node (lf 17114816731) (lf 6051252713483388846100) (lf 17114816731) (lf 17114816731)))))) (node (node (node (node (node (lf 155653) (lf 2072701) (lf 720657309608706068) (lf 155653)) (node (lf 88255274414894044026257412) (lf 107215269134347) (lf 999895880608284720) (lf 88255274414894044026257412)) (node (lf 96718788228420168508112928) (lf 963856089681149980) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 53332689952801) (lf 135804584968272) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 927837191354310790) (lf 70927023611969) (lf 10335420442) (lf 927837191354310790)) (node (lf 15906218149) (lf 1144021519011135528) (lf 1153051255569743940) (lf 15906218149)) (node (lf 1646790) (lf 9298167911833444024360) (lf 1646790) (lf 1646790)) (node (lf 9076870068535266394310) (lf 87966836064264) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 84628054252196339615170568) (lf 3457321) (lf 990879885126303776) (lf 84628054252196339615170568)) (node (lf 9002857885867424759956) (lf 109964249923656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698602707) (lf 9298113886230101524552) (lf 14698602707) (lf 14698602707)) (node (lf 139104127590573) (lf 130849266335752) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86441664369572614550765582) (lf 3195229) (lf 9445777891021384646692) (lf 86441664369572614550765582)) (node (lf 33539064438813) (lf 1134990677303492632) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846151899) (lf 98415820800014) (lf 16846151899) (lf 16846151899)) (node (lf 2056371) (lf 8781388847497343172622) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1597587) (lf 139105067180253) (lf 127553281785876) (lf 1597587)) (node (lf 1368103) (lf 1116999920173121560) (lf 990888681219489840) (lf 1368103)) (node (lf 9445602264933595480224) (lf 9371981903129110954012) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141302345490653) (lf 9529573384) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 10403094675) (lf 141304358969537) (lf 84667764604954) (lf 10403094675)) (node (lf 1071953480082833550) (lf 954870335063883822) (lf 8707908146763358076998) (lf 1071953480082833550)) (node (lf 1925325) (lf 1008900882047959084) (lf 1925325) (lf 1925325)) (node (lf 62129454227529) (lf 1062939679260966920) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 85232590957989897477251082) (lf 3424567) (lf 8191345248612301635616) (lf 85232590957989897477251082)) (node (lf 1466519) (lf 1117010368419266646) (lf 1466519) (lf 1466519)) (node (lf 120960574963860) (lf 1135017065582559304) (lf 120960574963860) (lf 120960574963860)) (node (lf 110621361578709332567834702) (lf 1062977062656868360) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 8191210140627843104918) (lf 3359079) (lf 12617121852) (lf 8191210140627843104918)) (node (lf 103916399599773) (lf 6862945485923151052828) (lf 103916399599773) (lf 103916399599773)) (node (lf 105181121531399715726917660) (lf 87968916832288) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16980582645) (lf 8117360104038119899150) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 4764852231) (lf 9445872513899808129212) (lf 1044916484390289428) (lf 4764852231)) (node (lf 57727649128485) (lf 1116999920441557020) (lf 8707755018878469062716) (lf 57727649128485)) (node (lf 56630687899719) (lf 9297996769550045495326) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930162520101) (lf 846758097832804360) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 117108525703317) (lf 3547567) (lf 90170691190816) (lf 117108525703317)) (node (lf 4362477609) (lf 1035935128759353396) (lf 1071978764487606352) (lf 4362477609)) (node (lf 1810637) (lf 1144013269855240244) (lf 1810637) (lf 1810637)) (node (lf 136904835899593) (lf 891809487940616200) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 51131384569883) (lf 3522881) (lf 11006574628) (lf 51131384569883)) (node (lf 3825541145) (lf 1135033563021803622) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568553853078) (lf 1144037459111051360) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926084202601) (lf 6493947546356924235790) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 6510092321) (lf 3441009) (lf 17180917828) (lf 6510092321)) (node (lf 9298023808193998979228) (lf 783712104586002460) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1826911) (lf 15839158380) (lf 1826911) (lf 1826911)) (node (lf 2023655) (lf 1071934784022282254) (lf 2023655) (lf 2023655)))) (node (node (node (lf 11611119749) (lf 140203773386943) (lf 8781650059574266019860) (lf 11611119749)) (node (lf 1044931881915957412) (lf 1135014319085289502) (lf 129749620490308) (lf 1044931881915957412)) (node (lf 57729796874311) (lf 7379481348182792060968) (lf 57729796874311) (lf 57729796874311)) (node (lf 1099008067021611234) (lf 891797393312530440) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 10671546515) (lf 3490073) (lf 122056528871456) (lf 10671546515)) (node (lf 417827) (lf 900827140743299136) (lf 8781713156148537688168) (lf 417827)) (node (lf 16040845519) (lf 9298276008120105762874) (lf 16040845519) (lf 16040845519)) (node (lf 16846282987) (lf 127550328700936) (lf 16846282987) (lf 16846282987))) (node (node (lf 12684894365) (lf 3293515) (lf 990882084149559332) (lf 12684894365)) (node (lf 11585104751533025091634) (lf 7896107267041817853976) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 66526426865689) (lf 1466376) (lf 66526426865689) (lf 66526426865689)) (node (lf 111225898279995991999184944) (lf 720654011610693646) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 6644080675) (lf 3187075) (lf 129757136912476) (lf 6644080675)) (node (lf 12819325087) (lf 9297996768450533867548) (lf 12819325087) (lf 12819325087)) (node (lf 122610245099679) (lf 1112519962461585468) (lf 122610245099679) (lf 122610245099679)) (node (lf 2056315) (lf 8560280120191559106574) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 155659) (lf 70926889361469) (lf 738671707312914452) (lf 155659)) (node (lf 125906229436579) (lf 878296495538143256) (lf 1153018270220582960) (lf 125906229436579)) (node (lf 106115557171377) (lf 8486511165991677591580) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332555800609) (lf 135805524607056) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 3288604687) (lf 70926889525345) (lf 129752707727386) (lf 3288604687)) (node (lf 61026184060943) (lf 900827139401121836) (lf 1044943972181082182) (lf 61026184060943)) (node (lf 1900745) (lf 9150611973642008690728) (lf 1900745) (lf 1900745)) (node (lf 1908841) (lf 1062937480237678600) (lf 1908841) (lf 1908841))) (node (node (lf 101715631349909) (lf 3440943) (lf 1071944679626932256) (lf 101715631349909)) (node (lf 466983) (lf 963886881576763476) (lf 466983) (lf 466983)) (node (lf 46734814781461) (lf 8486466154184659615816) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135037413930401964) (lf 127550328864776) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 122606352326811) (lf 3162463) (lf 11811717168) (lf 122606352326811)) (node (lf 35738221977629) (lf 6862900449926877265948) (lf 35738221977629) (lf 35738221977629)) (node (lf 9224371956933029675162) (lf 98416223518740) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9224480056518695862450) (lf 108861181181966) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1409359877) (lf 141304224719069) (lf 7305703368091958116372) (lf 1409359877)) (node (lf 11342766243) (lf 878294296783290396) (lf 8560280138883256778800) (lf 11342766243)) (node (lf 565315) (lf 9298275991627431346204) (lf 565315) (lf 565315)) (node (lf 140752589668572) (lf 891790796242665480) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 7748434236364146507923) (lf 141304224555201) (lf 84668301574170) (lf 7748434236364146507923)) (node (lf 1450033) (lf 1035935128356700206) (lf 122052099637328) (lf 1450033)) (node (lf 1794243) (lf 1135001672419770412) (lf 1794243) (lf 1794243)) (node (lf 57731139051561) (lf 12616957960) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 102814874558611) (lf 3359035) (lf 9445723845626832846880) (lf 102814874558611)) (node (lf 1368215) (lf 1035951072684589152) (lf 1368215) (lf 1368215)) (node (lf 134155184283796) (lf 8412724220483030745172) (lf 134155184283796) (lf 134155184283796)) (node (lf 131407411994799) (lf 5903624714399380570126) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1318945) (lf 3309929) (lf 127555966140476) (lf 1318945)) (node (lf 106115557138589) (lf 8412471988117571960860) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103053766813) (lf 98417297096740) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549861) (lf 8781442890692871716878) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13355835527) (lf 70927023726687) (lf 81369766690836) (lf 13355835527)) (node (lf 89464347826477860678582308) (lf 878294296917508126) (lf 8781695117560772362300) (lf 89464347826477860678582308)) (node (lf 127008023060679) (lf 9150539910550412492830) (lf 127008023060679) (lf 127008023060679)) (node (lf 59930162274341) (lf 81369766199304) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 6641530511650192507012) (lf 3162383) (lf 738678305187987488) (lf 6641530511650192507012)) (node (lf 91882494649641645491191848) (lf 1144021519816441908) (lf 1071986461069115472) (lf 91882494649641645491191848)) (node (lf 6376005711) (lf 9298059835337991585850) (lf 6376005711) (lf 6376005711)) (node (lf 1117020816129425608) (lf 1044931877552914440) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 51131384569877) (lf 3227973) (lf 140748495257636) (lf 51131384569877)) (node (lf 12416622761) (lf 139646433361931) (lf 12416622761) (lf 12416622761)) (node (lf 66526426882133) (lf 9150621013826612281444) (lf 66526426882133) (lf 66526426882133)) (node (lf 62129856716849) (lf 8117261024846317568014) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 106113677910169) (lf 3359091) (lf 129755660517446) (lf 106113677910169)) (node (lf 4362592287) (lf 7379508363183486566428) (lf 4362592287) (lf 4362592287)) (node (lf 69825364418591) (lf 17181892736) (lf 69825364418591) (lf 69825364418591)) (node (lf 113643749955258445950943320) (lf 8707754993589701623822) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 13691617412) (lf 9445881518900173848766) (lf 6936696432321592819738) (lf 13691617412)) (node (lf 1417261) (lf 878300894658461736) (lf 127550328864836) (lf 1417261)) (node (lf 57729259986953) (lf 8264979106917989695528) (lf 57729259986953) (lf 57729259986953)) (node (lf 1099008067021611172) (lf 999883785980035080) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 7895918115861830975622) (lf 3277083) (lf 140748226822176) (lf 7895918115861830975622)) (node (lf 1466515) (lf 1026927930309902400) (lf 1466515) (lf 1466515)) (node (lf 6510223439) (lf 1008911877164236864) (lf 6510223439) (lf 6510223439)) (node (lf 68726792478821) (lf 108857020432392) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14832345237) (lf 3244369) (lf 90165859713060) (lf 14832345237)) (node (lf 1126004373065261234) (lf 7896161310237346398232) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 66526426767385) (lf 135802302988296) (lf 66526426767385) (lf 66526426767385)) (node (lf 958563) (lf 8707583856803861233678) (lf 958563) (lf 958563))) (node (node (lf 1017911383462019235) (lf 3416479) (lf 129757271130206) (lf 1017911383462019235)) (node (lf 17114325151) (lf 8265042150715703230492) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918371161194654) (lf 12013207620) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 8523833451) (lf 8781695092272004923406) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 1106053) (lf 114852675792889672658419804) (lf 8781388850795878055956) (lf 1106053)) (node (lf 125906229502117) (lf 878307490654584856) (lf 8781541988576371720240) (lf 125906229502117)) (node (lf 141300197728417) (lf 9371954881531346681884) (lf 141300197728417) (lf 141300197728417)) (node (lf 70925010280529) (lf 120958292295768) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 5436088329) (lf 70926621089857) (lf 792718202181648410) (lf 5436088329)) (node (lf 131403519221927) (lf 107213927350316) (lf 1044943972181147718) (lf 131403519221927)) (node (lf 630795) (lf 1134999473396514856) (lf 630795) (lf 630795)) (node (lf 57731273498665) (lf 792723697592205320) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 101165338640532) (lf 3375413) (lf 990879885126402080) (lf 101165338640532)) (node (lf 93696104730989123072213014) (lf 1035944475614822484) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 48933972254741) (lf 9150593976835685220424) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856929895) (lf 999920069864292360) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 122608365609119) (lf 3440993) (lf 120958090969136) (lf 122608365609119)) (node (lf 68723839311901) (lf 8412426952121298173980) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555767885) (lf 135800021352474) (lf 53332555767885) (lf 53332555767885)) (node (lf 8121131093) (lf 122055320911886) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 4630683653) (lf 141304224522429) (lf 8191147083631627206676) (lf 4630683653)) (node (lf 11745419427) (lf 878307490923020316) (lf 8781695110963702595632) (lf 11745419427)) (node (lf 1859779) (lf 7822176178857304195102) (lf 1859779) (lf 1859779)) (node (lf 140752589652128) (lf 999877188910170120) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 46732801155093) (lf 9482770506747171569856) (lf 1062934181703188506) (lf 46732801155093)) (node (lf 3288719401) (lf 1144021519413788718) (lf 140746079010896) (lf 3288719401)) (node (lf 1679437) (lf 9150593962542034059310) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 720904) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 981886983818403986) (lf 3309885) (lf 8707908125872637149216) (lf 981886983818403986)) (node (lf 1515577) (lf 1144037463741677664) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 1135023662652325972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1076488969238724782) (lf 666610815545278478) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 35736342749209) (lf 3260781) (lf 13288128580) (lf 35736342749209)) (node (lf 139101174472861) (lf 9297915703657241051164) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103322218653) (lf 1466436) (lf 139103322218653) (lf 139103322218653)) (node (lf 16443547829) (lf 8117414147233648443406) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2751537159) (lf 115457138711701987074490430) (lf 1062930883168305172) (lf 2751537159)) (node (lf 89464347826477860678565896) (lf 878307491057238046) (lf 1044943972181000260) (lf 89464347826477860678565896)) (node (lf 8486430125394151096454) (lf 1116979577060458526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304034852) (lf 1062930883167813640) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 7822230220957683957892) (lf 3195157) (lf 9445471644047699640352) (lf 7822230220957683957892)) (node (lf 106114751766697) (lf 963877535123947578) (lf 1062971565098647640) (lf 106114751766697)) (node (lf 7449731143) (lf 954865383100809274) (lf 7449731143) (lf 7449731143)) (node (lf 1117020816129196200) (lf 891816085010481160) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 103914654638235) (lf 3162439) (lf 792723700276658212) (lf 103914654638235)) (node (lf 12953526425) (lf 1144052856904466556) (lf 12953526425) (lf 12953526425)) (node (lf 53332287348761) (lf 1144050653250650224) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926084186193) (lf 8781343811501069385742) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 123705863938201) (lf 3252619) (lf 15570108496) (lf 123705863938201)) (node (lf 8523341883) (lf 9297969746852769595420) (lf 8523341883) (lf 8523341883)) (node (lf 105785658228184424395685918) (lf 990890336124108848) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 113643749955258445145505848) (lf 1044913185855504398) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 3154370575) (lf 70927023841393) (lf 9445453626350655242266) (lf 3154370575)) (node (lf 59927477723173) (lf 954870334661230632) (lf 1044956066809086020) (lf 59927477723173)) (node (lf 57730333745221) (lf 8412616109902717845544) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798886) (lf 1153006175592333320) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 18143619751945) (lf 3440927) (lf 8117360113933724549152) (lf 18143619751945)) (node (lf 93091568025198314593337364) (lf 1135014321366990912) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965257) (lf 1116998268758130752) (lf 7583965257) (lf 7583965257)) (node (lf 68727060930605) (lf 1062958370958917640) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1302559) (lf 3391829) (lf 1071946878650286116) (lf 1302559)) (node (lf 1548349) (lf 9150539907251877609496) (lf 1548349) (lf 1548349)) (node (lf 6241869851) (lf 135802974158856) (lf 6241869851) (lf 6241869851)) (node (lf 2007267) (lf 6493992582353198022670) (lf 2007267) (lf 2007267))) (node (node (lf 55528088969251) (lf 3383707) (lf 140753327095916) (lf 55528088969251)) (node (lf 70922862567473) (lf 9298059818845317169180) (lf 70922862567473) (lf 70922862567473)) (node (lf 1843297) (lf 135805658841156) (lf 1843297) (lf 1843297)) (node (lf 16980599003) (lf 84672327663636) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 1204359) (lf 114852675792886373586534460) (lf 9932767252) (lf 1204359)) (node (lf 8412490009117514285188) (lf 1008913529116033048) (lf 999895880608383024) (lf 8412490009117514285188)) (node (lf 141300197630113) (lf 9371972895929856196636) (lf 141300197630113) (lf 141300197630113)) (node (lf 106390194929471084095537232) (lf 666610811518697480) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1204243) (lf 141304359002361) (lf 8707655920994969059354) (lf 1204243)) (node (lf 131403384938639) (lf 878300895061114926) (lf 8781641079862801956934) (lf 131403384938639)) (node (lf 99740291233317385855844362) (lf 7379508371979579588652) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 66527500755017) (lf 90165322481672) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 32437673631771) (lf 3506485) (lf 1071944679627030560) (lf 32437673631771)) (node (lf 1515671) (lf 1144030866671910996) (lf 1515671) (lf 1515671)) (node (lf 102762974726248130400632852) (lf 9298185943824139583560) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856897071) (lf 1153042459476590600) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 122606218043535) (lf 3375461) (lf 130853695766576) (lf 122606218043535)) (node (lf 95509714830349899516968988) (lf 9371657643955939688476) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 68725718556701) (lf 12013797408) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389566517) (lf 792711604306575374) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 11074183301) (lf 139104127525053) (lf 8560136008302017871892) (lf 11074183301)) (node (lf 15503515783) (lf 1008913529384468508) (lf 1153024867290349628) (lf 15503515783)) (node (lf 97926681079912863791333380) (lf 9297915704756752678942) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007331) (lf 720657306387382280) (lf 15504007331) (lf 15504007331))) (node (node (lf 83418980840616371454885892) (lf 3162371) (lf 999883785980543002) (lf 83418980840616371454885892)) (node (lf 7583703087) (lf 954870335466537012) (lf 1071977664975962192) (lf 7583703087)) (node (lf 6241755205) (lf 7822320306140008218676) (lf 6241755205) (lf 6241755205)) (node (lf 128108608659625) (lf 15838576648) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 33537319477275) (lf 3408193) (lf 96768029491236) (lf 33537319477275)) (node (lf 8120639541) (lf 1135032463510175844) (lf 8120639541) (lf 8120639541)) (node (lf 122609976533143) (lf 9298185957018279116896) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129856946281) (lf 8707529813608332689422) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 35736342732825) (lf 3260783) (lf 14898937924) (lf 35736342732825)) (node (lf 139100905906333) (lf 6862972507520915324956) (lf 139100905906333) (lf 139100905906333)) (node (lf 9298167940976811344028) (lf 2023504) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 974951) (lf 78070694838286) (lf 974951) (lf 974951)))) (node (node (node (lf 40134926082057) (lf 141304358887647) (lf 1062930883168370708) (lf 40134926082057)) (node (lf 128104984289445) (lf 1026927928028200990) (lf 5906235460) (lf 128104984289445)) (node (lf 48933166964805) (lf 6862963506918730334248) (lf 48933166964805) (lf 48933166964805)) (node (lf 134706081112293) (lf 10334978056) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 5838675991) (lf 3326229) (lf 108862389141536) (lf 5838675991)) (node (lf 105564995961000) (lf 107214866874426) (lf 8781650099156684619868) (lf 105564995961000)) (node (lf 7449731087) (lf 1008908578629353530) (lf 7449731087) (lf 7449731087)) (node (lf 16040960235) (lf 5369266184) (lf 16040960235) (lf 16040960235))) (node (node (lf 14832345243) (lf 3162443) (lf 8781442902787499622436) (lf 14832345243)) (node (lf 16711622809) (lf 8264952076524132401176) (lf 16711622809) (lf 16711622809)) (node (lf 53332287332425) (lf 98416222961672) (lf 53332287332425) (lf 53332287332425)) (node (lf 70926084153393) (lf 6493974567954688507918) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1008911880453079196) (lf 3449251) (lf 14764703832) (lf 1008911880453079196)) (node (lf 12953575599) (lf 8412553052910864777244) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862863) (lf 1071955129416925232) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445854497302812360888) (lf 990869989521817614) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 95668115988614) (lf 70927023808609) (lf 9445471640749164757018) (lf 95668115988614)) (node (lf 12685025453) (lf 1035935127954047016) (lf 1062977062656868420) (lf 12685025453)) (node (lf 48933703852041) (lf 9298059825442386935848) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407277777063) (lf 846764694902669320) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 48930482233353) (lf 3309861) (lf 846764695439769632) (lf 48930482233353)) (node (lf 134702859460773) (lf 963880284506996808) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839151123) (lf 9372062987713613070400) (lf 5839151123) (lf 5839151123)) (node (lf 110016382146554406048989228) (lf 120952453726216) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 52229017165839) (lf 3490135) (lf 1071946878650351652) (lf 52229017165839)) (node (lf 68723839311931) (lf 1008889886931681304) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832853203) (lf 135805524606984) (lf 14832853203) (lf 14832853203)) (node (lf 2023651) (lf 738668410120208398) (lf 2023651) (lf 2023651))) (node (node (lf 55528894308389) (lf 3539327) (lf 891809487940780080) (lf 55528894308389)) (node (lf 96718788228421268288241712) (lf 9150539909450900865052) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 53332690051105) (lf 1062958375723958342) (lf 53332690051105) (lf 53332690051105)) (node (lf 17114816699) (lf 87970862596116) (lf 17114816699) (lf 17114816699)))))) (node (node (node (node (node (lf 286725) (lf 70926889607277) (lf 8560009907512451268628) (lf 286725)) (node (lf 88255274414894044227608580) (lf 878287699444989976) (lf 1044931877553078320) (lf 88255274414894044227608580)) (node (lf 106115691323553) (lf 9150548916650155622428) (lf 106115691323553) (lf 106115691323553)) (node (lf 70925010329633) (lf 127555362160720) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 2214715401) (lf 70926889590897) (lf 120956614574106) (lf 2214715401)) (node (lf 15906349229) (lf 878297596391964716) (lf 108857557385286) (lf 15906349229)) (node (lf 15570903238) (lf 9371954888128416448552) (lf 15570903238) (lf 15570903238)) (node (lf 9076870068535266394278) (lf 990879885126008840) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 84628054252200188107210760) (lf 3522857) (lf 999887084515262496) (lf 84628054252200188107210760)) (node (lf 9002839869819446395028) (lf 1117002671837872200) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 9371900862525073948744) (lf 14430134419) (lf 14430134419)) (node (lf 1135037413930598604) (lf 140746078945288) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 88521357615255) (lf 3244381) (lf 8781713118765142343716) (lf 88521357615255)) (node (lf 68723570860077) (lf 1143997876692451352) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967070875) (lf 1112510063769780238) (lf 14967070875) (lf 14967070875)) (node (lf 1859795) (lf 96766553096206) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597603) (lf 139105067180221) (lf 129752305074196) (lf 1597603)) (node (lf 3154452519) (lf 1135014318682636312) (lf 999895880608448560) (lf 3154452519)) (node (lf 9445602264933327044768) (lf 1116978477548830748) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 123710025212065) (lf 792711602964119560) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 10403111059) (lf 141304358772929) (lf 990876586591420442) (lf 10403111059)) (node (lf 1071961176731410574) (lf 963877534318641198) (lf 8781713137456840015942) (lf 1071961176731410574)) (node (lf 1695939) (lf 9150593961442522431532) (lf 1695939) (lf 1695939)) (node (lf 62129454227497) (lf 1071946878649925640) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 85232590957988797898440714) (lf 3473719) (lf 8560280130087163756576) (lf 85232590957988797898440714)) (node (lf 1564839) (lf 1135024766928781398) (lf 1564839) (lf 1564839)) (node (lf 1098999269653364884) (lf 1144024264971518024) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 110620845065368920025317422) (lf 1071986461069115400) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 8191210140627843104910) (lf 3408231) (lf 12617187388) (lf 8191210140627843104910)) (node (lf 139100906021037) (lf 7379454319987958022172) (lf 139100906021037) (lf 139100906021037)) (node (lf 105181121517887267174711324) (lf 135800424103968) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16712114405) (lf 8191147080333092323342) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 4764917767) (lf 9335178535360133824700) (lf 1062930883168206868) (lf 4764917767)) (node (lf 31338833158153) (lf 1134992876326060043) (lf 8781541995173441486908) (lf 31338833158153)) (node (lf 98531217821735768226848834) (lf 7822320294045380313118) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 59930430971973) (lf 81368424022024) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 99516071190661) (lf 3383707) (lf 6493992592248802672672) (lf 99516071190661)) (node (lf 62126769446953) (lf 107214464221236) (lf 1153043558988234832) (lf 62126769446953)) (node (lf 1941709) (lf 7822320309438543102010) (lf 1941709) (lf 1941709)) (node (lf 136904835899561) (lf 96762392346632) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 33537319477269) (lf 3547567) (lf 120957285662756) (lf 33537319477269)) (node (lf 8120639529) (lf 1144040762276560998) (lf 8120639529) (lf 8120639529)) (node (lf 9076798001593970114710) (lf 9298276029010826690656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129856913489) (lf 6936669404126758780942) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 87046201075363972919820312) (lf 3457393) (lf 13288210502) (lf 87046201075363972919820312)) (node (lf 1564735) (lf 9150368772665060474908) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 16577822828) (lf 69825498701911) (lf 69825498701911)) (node (lf 2023639) (lf 891790796914212878) (lf 2023639) (lf 2023639)))) (node (node (node (lf 13758734493) (lf 9445881521099734106334) (lf 8781713109969049321492) (lf 13758734493)) (node (lf 1044936279962468516) (lf 1144021518340046878) (lf 130849266335812) (lf 1044936279962468516)) (node (lf 44535120453641) (lf 7379508369780556333096) (lf 44535120453641) (lf 44535120453641)) (node (lf 1062977070778040484) (lf 84667764260872) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 14429642899) (lf 3522841) (lf 127554087092256) (lf 14429642899)) (node (lf 1482931) (lf 954870336271843392) (lf 9445795942803289505896) (lf 1482931)) (node (lf 14966972559) (lf 7822320312737077985344) (lf 14966972559) (lf 14966972559)) (node (lf 1126030764565946594) (lf 129749620391944) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14832378013) (lf 3342667) (lf 1062939679261229092) (lf 14832378013)) (node (lf 94905178124558541550665754) (lf 8265042148516679974936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769417) (lf 974856) (lf 66526963769417) (lf 66526963769417)) (node (lf 111225898279995991730552880) (lf 8117288046444081840142) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 11208532131) (lf 3219847) (lf 130856648556636) (lf 11208532131)) (node (lf 17114325179) (lf 9371783744745506291740) (lf 17114325179) (lf 17114325179)) (node (lf 140202699579551) (lf 135802974158916) (lf 140202699579551) (lf 140202699579551)) (node (lf 8523849851) (lf 8781641049076476379150) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 286739) (lf 68727329366109) (lf 738671708118220820) (lf 286739)) (node (lf 99517413531813) (lf 878297595049787416) (lf 891809488611885104) (lf 99517413531813)) (node (lf 106115557171361) (lf 1008892085954936860) (lf 106115557171361) (lf 106115557171361)) (node (lf 70925010313297) (lf 130853897093200) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 5436088335) (lf 70926889525313) (lf 130852219371546) (lf 5436088335)) (node (lf 11142328850567662002214) (lf 963877534184423468) (lf 1062958370958999622) (lf 11142328850567662002214)) (node (lf 647245) (lf 1035920280788975656) (lf 647245) (lf 647245)) (node (lf 62129454243941) (lf 1071944679626637320) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 828750302635278484) (lf 3457327) (lf 8117459193125526880288) (lf 828750302635278484)) (node (lf 466967) (lf 1008922871206674443) (lf 466967) (lf 466967)) (node (lf 51133264076869) (lf 963880278936961096) (lf 51133264076869) (lf 51133264076869)) (node (lf 9298226494919463764140) (lf 129749620555784) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 88521357582479) (lf 3277151) (lf 108863462883376) (lf 88521357582479)) (node (lf 68723839311925) (lf 7822131141761518780444) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810525) (lf 990890334245060628) (lf 1810525) (lf 1810525)) (node (lf 2007157) (lf 9530114062) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483101701) (lf 141304224719037) (lf 792714903646765076) (lf 2483101701)) (node (lf 11745435815) (lf 878297595318222876) (lf 8781641067768174051376) (lf 11745435815)) (node (lf 581699) (lf 9372062967922403770396) (lf 581699) (lf 581699)) (node (lf 123709958095008) (lf 78070694395912) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1220629) (lf 141303956119745) (lf 990876586591518746) (lf 1220629)) (node (lf 26941189365801) (lf 107214061568046) (lf 127550328864848) (lf 26941189365801)) (node (lf 1925315) (lf 1144008871808729132) (lf 1925315) (lf 1925315)) (node (lf 66528037642313) (lf 557064) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 837756402579759250) (lf 3391803) (lf 8707863089876363362336) (lf 837756402579759250)) (node (lf 2023591) (lf 123158389456992) (lf 2023591) (lf 2023591)) (node (lf 1761367) (lf 9150593983432754987092) (lf 1761367) (lf 1761367)) (node (lf 140203773452463) (lf 81373390077966) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214846493) (lf 3178861) (lf 129754989428796) (lf 2214846493)) (node (lf 139101174472885) (lf 8486258964412544385052) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103322218709) (lf 98417297195044) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549845) (lf 846754799835119630) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13355901063) (lf 70927023726655) (lf 990873288056635412) (lf 13355901063)) (node (lf 89464347790445215167578120) (lf 878297595452440606) (lf 108857020432452) (lf 89464347790445215167578120)) (node (lf 127007083520135) (lf 9298113863140357341214) (lf 127007083520135) (lf 127007083520135)) (node (lf 107598678076773038304280644) (lf 990873288056143880) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7822122132367603810436) (lf 3244303) (lf 738678305724858400) (lf 7822122132367603810436)) (node (lf 97318524526761) (lf 878307492936286266) (lf 1153051255569743952) (lf 97318524526761)) (node (lf 7449747535) (lf 8265096210403906191418) (lf 7449747535) (lf 7449747535)) (node (lf 1117020816129425576) (lf 1062946276330831880) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10478164998020239958036) (lf 3260741) (lf 792723698934480932) (lf 10478164998020239958036)) (node (lf 12416622745) (lf 139651063988336) (lf 12416622745) (lf 12416622745)) (node (lf 48934106603545) (lf 1117018059967430756) (lf 48934106603545) (lf 48934106603545)) (node (lf 70926084186217) (lf 8191048001141289992206) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 123705863954585) (lf 3391859) (lf 720976) (lf 123705863954585)) (node (lf 8523358271) (lf 8412526031313100505116) (lf 8523358271) (lf 8523358271)) (node (lf 105785658228184424664186958) (lf 98418102403120) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 113643749955258445950943288) (lf 78071231807502) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 13691617436) (lf 9408965512754617893054) (lf 720660607338283034) (lf 13691617436)) (node (lf 33538393350181) (lf 878304193193394216) (lf 129749620555844) (lf 33538393350181)) (node (lf 48933703852101) (lf 837761897184313384) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 1044919782924828680) (lf 1892455) (lf 1892455))) (node (node (lf 1253401) (lf 3326235) (lf 792721499911225376) (lf 1253401)) (node (lf 1482805) (lf 1035935129564659776) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 9150593972437638709312) (lf 7583965263) (lf 7583965263)) (node (lf 68727060930661) (lf 108857557303304) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 121508719730837) (lf 3260753) (lf 990882084149657636) (lf 121508719730837)) (node (lf 9224227824150620029082) (lf 8265096191712208519192) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103971162662587912732344344) (lf 4563820552) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 111830139851395718072385586) (lf 8781370833098833657870) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1351717) (lf 3441021) (lf 130856782774366) (lf 1351717)) (node (lf 9371810785588751483038) (lf 8412616103305648078876) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9371954918371161129118) (lf 135804450734148) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8523833403) (lf 9445777878926756741134) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1204357) (lf 114852675792889672658419772) (lf 96766955749396) (lf 1204357)) (node (lf 125906229436549) (lf 900827138058944536) (lf 9445624775231123537968) (lf 125906229436549)) (node (lf 106115288670369) (lf 8486529180390187106332) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332287299617) (lf 135805658841176) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 5436219401) (lf 70926620958785) (lf 792718202718519322) (lf 5436219401)) (node (lf 105015240155279) (lf 1116999921515298860) (lf 1153030364848652358) (lf 105015240155279)) (node (lf 745551) (lf 1144006672785473576) (lf 745551) (lf 745551)) (node (lf 66528037642343) (lf 846766893925957640) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 101165808427158) (lf 3391797) (lf 999887084515360800) (lf 101165808427158)) (node (lf 1515699) (lf 116561319690324) (lf 1515699) (lf 1515699)) (node (lf 51132995510293) (lf 8486529204579442917448) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826572574827) (lf 1044956066809085960) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 87421577519247) (lf 3490145) (lf 122057602613296) (lf 87421577519247)) (node (lf 68723570810925) (lf 711654510547943452) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725987057749) (lf 98416626106394) (lf 68725987057749) (lf 68725987057749)) (node (lf 8121131061) (lf 127552879132686) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 4630814725) (lf 139104664527069) (lf 8781442893991406600212) (lf 4630814725)) (node (lf 15503515811) (lf 900827138327379996) (lf 8781713125362212110384) (lf 15503515811)) (node (lf 55531042054213) (lf 8264898036627138740254) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 1062927584632881160) (lf 6913040483) (lf 6913040483))) (node (node (lf 46732801187861) (lf 1157564759124213952) (lf 1071941381092147226) (lf 46732801187861)) (node (lf 62125695688745) (lf 878304193998700596) (lf 999920069864292432) (lf 62125695688745)) (node (lf 5436448837) (lf 9298167915131978907694) (lf 5436448837) (lf 5436448837)) (node (lf 108807456308923179341512744) (lf 14764703752) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 981886983952621714) (lf 3326269) (lf 8781713116566119088160) (lf 981886983952621714)) (node (lf 4362543157) (lf 1035953271707844708) (lf 4362543157) (lf 4362543157)) (node (lf 103367511405016791359471638) (lf 9298276022413756923988) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1144045712696787118) (lf 666610816082149390) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 53328528793625) (lf 3309933) (lf 655428) (lf 53328528793625)) (node (lf 103915996946589) (lf 7822194192156302082076) (lf 103915996946589) (lf 103915996946589)) (node (lf 139103053717661) (lf 2023492) (lf 139103053717661) (lf 139103053717661)) (node (lf 16443416757) (lf 8560136005003482988558) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2751668233) (lf 141304358985967) (lf 1071938082557263892) (lf 2751668233)) (node (lf 97318121824421) (lf 900827138461597726) (lf 1062958370958917700) (lf 97318121824421)) (node (lf 8486466157489704943750) (lf 1134993975838375966) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307766132963) (lf 1071938082556772360) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 7822230220957885309060) (lf 3227925) (lf 96767761055776) (lf 7822230220957885309060)) (node (lf 864788446912544936) (lf 1008913531397734458) (lf 1153043558988234840) (lf 864788446912544936)) (node (lf 5302181903) (lf 9150539925943575281722) (lf 5302181903) (lf 5302181903)) (node (lf 1117020815994978472) (lf 990895278289027080) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 121506840682651) (lf 3211591) (lf 8117360116132747804708) (lf 121506840682651)) (node (lf 16711688377) (lf 7379400274593406222360) (lf 16711688377) (lf 16711688377)) (node (lf 66526426882121) (lf 1144052852273938544) (lf 66526426882121) (lf 66526426882121)) (node (lf 70926084186161) (lf 9445426598155821203470) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 123708011454621) (lf 3375481) (lf 15838576720) (lf 123708011454621)) (node (lf 8523341871) (lf 7379535384781250838556) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862875) (lf 1112510066051481648) (lf 140202833862875) (lf 140202833862875)) (node (lf 141303956283625) (lf 1062927584633421838) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 81605370723245044522893318) (lf 70927023841377) (lf 6493992588950267789338) (lf 81605370723245044522893318)) (node (lf 103915728511141) (lf 963877533915988008) (lf 1062970465587003460) (lf 103915728511141)) (node (lf 48933166948361) (lf 8486403086197690269736) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214755541699262988326) (lf 738678302235164680) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 31338296188949) (lf 3490079) (lf 8560081971703559094304) (lf 31338296188949)) (node (lf 93091568007182266614972436) (lf 1144021520621748288) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 7584096337) (lf 1135012667536048192) (lf 7584096337) (lf 7584096337)) (node (lf 68726792429613) (lf 1071965570347876360) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 18144022454295) (lf 3490133) (lf 990882084149723172) (lf 18144022454295)) (node (lf 35738222026805) (lf 9371900836136794882072) (lf 35738222026805) (lf 35738222026805)) (node (lf 6376087579) (lf 12013142024) (lf 6376087579) (lf 6376087579)) (node (lf 2007251) (lf 738668408778031118) (lf 2007251) (lf 2007251))) (node (node (lf 29140078370853) (lf 3408255) (lf 140753461313646) (lf 29140078370853)) (node (lf 70922862567457) (lf 8265096193911231774748) (lf 70922862567457) (lf 70922862567457)) (node (lf 53332690051161) (lf 135802974240838) (lf 53332690051161) (lf 53332690051161)) (node (lf 16980598971) (lf 6493947549655459119124) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1335431) (lf 141304224768237) (lf 9932832788) (lf 1335431)) (node (lf 8412526037914533249156) (lf 1026927927625547800) (lf 1044931877553176624) (lf 8412526037914533249156)) (node (lf 7121298999747529801888) (lf 1035913683719208988) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 106390194929471084095537184) (lf 693632409685573640) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 1812111379) (lf 141304359002337) (lf 8781442897289941483546) (lf 1812111379)) (node (lf 131404458745999) (lf 878304193596047406) (lf 9445723866517553774662) (lf 131404458745999)) (node (lf 1695949) (lf 864785693971841068) (lf 1695949) (lf 1695949)) (node (lf 66527500754985) (lf 90165859352584) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 50029859676187) (lf 3522869) (lf 1153009474127659040) (lf 50029859676187)) (node (lf 2023609) (lf 1008923977362178134) (lf 2023609) (lf 2023609)) (node (lf 121510330785941) (lf 1035937872975020104) (lf 121510330785941) (lf 121510330785941)) (node (lf 69826572574767) (lf 1044957166320730120) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 122608365592719) (lf 3391845) (lf 140749300564016) (lf 122608365592719)) (node (lf 139101174472891) (lf 6346436651858344083484) (lf 139101174472891) (lf 139101174472891)) (node (lf 105181121531399715726983244) (lf 16577200160) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 7852564565) (lf 7305703364793423233038) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1105927) (lf 9445872513900345131228) (lf 81369229721620) (lf 1105927)) (node (lf 1384489) (lf 1026927927893983260) (lf 891816085681651772) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 783713204097630238) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772442787) (lf 738671705165299720) (lf 15772442787) (lf 15772442787))) (node (node (lf 83418980840616371656237060) (lf 3260675) (lf 8781650062872800903194) (lf 83418980840616371656237060)) (node (lf 3288703017) (lf 963877534721294388) (lf 1153042459476590672) (lf 3288703017)) (node (lf 7315497029) (lf 8412616116499787612212) (lf 7315497029) (lf 7315497029)) (node (lf 136904835915977) (lf 15972810760) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 51129505521691) (lf 3440961) (lf 103365099356196) (lf 51129505521691)) (node (lf 4362543145) (lf 1144039662764933220) (lf 4362543145) (lf 4362543145)) (node (lf 1108007568553951430) (lf 9298194964217533874272) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926084202605) (lf 8781316789903305113614) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 4362346525) (lf 3285391) (lf 15570108484) (lf 4362346525)) (node (lf 7084401006900703232156) (lf 7822203199355556839452) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9298167940976811278492) (lf 14765416540) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 974935) (lf 999877188910612494) (lf 974935) (lf 974935)))) (node (node (node (lf 79791760605869319544422404) (lf 141304358887615) (lf 8560280123490093989908) (lf 79791760605869319544422404)) (node (lf 128105521225897) (lf 1035935127282958366) (lf 120952453726276) (lf 128105521225897)) (node (lf 57729259987013) (lf 7084324435803647606824) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307766132901) (lf 792718200033984520) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5838725143) (lf 3375385) (lf 10738073632) (lf 5838725143)) (node (lf 105564995944616) (lf 1116999922454822970) (lf 9445732885811436437596) (lf 105564995944616)) (node (lf 14966972615) (lf 9298167921729048674362) (lf 14966972615) (lf 14966972615)) (node (lf 15906726115) (lf 5906137096) (lf 15906726115) (lf 15906726115))) (node (node (lf 121508719730843) (lf 3195211) (lf 846766894463025188) (lf 121508719730843)) (node (lf 9150449853405299277976) (lf 9150395792063801491480) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 66526963769429) (lf 135800021008392) (lf 66526963769429) (lf 66526963769429)) (node (lf 62129454063665) (lf 6936696425724523053070) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1008911880453079192) (lf 3473785) (lf 15838576728) (lf 1008911880453079192)) (node (lf 12953575583) (lf 8486340029205837201436) (lf 12953575583) (lf 12953575583)) (node (lf 123710025097375) (lf 1112519961656279088) (lf 123710025097375) (lf 123710025097375)) (node (lf 1153058410315284664) (lf 999877188910776334) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 113260302033030) (lf 70927023808577) (lf 96767358402586) (lf 113260302033030)) (node (lf 130304812916909) (lf 107213658914856) (lf 1071984262045827140) (lf 130304812916909)) (node (lf 57729796874249) (lf 8265096200508301541416) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608413863) (lf 87965493886984) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 48932092846089) (lf 3375401) (lf 7305757417884556427296) (lf 48932092846089)) (node (lf 134702322458773) (lf 1008916280780783688) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 9372081002112122585152) (lf 14430150867) (lf 14430150867)) (node (lf 110016824881924623630434348) (lf 122052099571720) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 52228882915351) (lf 3211609) (lf 8191345250811324891172) (lf 52228882915351)) (node (lf 33539064504365) (lf 9150593950447406153752) (lf 33539064504365) (lf 33539064504365)) (node (lf 16846135515) (lf 12013649934) (lf 16846135515) (lf 16846135515)) (node (lf 2023635) (lf 8117306060842591354894) (lf 2023635) (lf 2023635))) (node (node (lf 55528894341157) (lf 3211649) (lf 96762392510512) (lf 55528894341157)) (node (lf 96718788228421268288241696) (lf 9298113862040845713436) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 53332690018385) (lf 1112518863621029958) (lf 53332690018385) (lf 53332690018385)) (node (lf 16846250171) (lf 6493974571253223391252) (lf 16846250171) (lf 16846250171)))))) (node (node (node (node (node (lf 155655) (lf 70926889492573) (lf 8707583860102396117012) (lf 155655)) (node (lf 99517145063587) (lf 878288798956634136) (lf 1062946276330995760) (lf 99517145063587)) (node (lf 141300197744817) (lf 9371909845535072895004) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332555800657) (lf 135805256138832) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 3288457225) (lf 70926889590881) (lf 122056126218266) (lf 3288457225)) (node (lf 1062952877965025444) (lf 878300894926897196) (lf 990900775847329862) (lf 1062952877965025444)) (node (lf 15570903238) (lf 8486529186987256873000) (lf 15570903238) (lf 15570903238)) (node (lf 9076843046387410583718) (lf 999887084514967560) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 84628054252200188107194376) (lf 3359023) (lf 1044923081460056096) (lf 84628054252200188107194376)) (node (lf 9002857884217955877012) (lf 1135017070347386952) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8043744303020015894674) (lf 8265105225299742343240) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135037413930598572) (lf 120952453791752) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 88521357615247) (lf 3277149) (lf 9445795905419894161444) (lf 88521357615247)) (node (lf 68723570860061) (lf 6198817663272125448220) (lf 68723570860061) (lf 68723570860061)) (node (lf 14698569883) (lf 12013699092) (lf 14698569883) (lf 14698569883)) (node (lf 1859763) (lf 103363622961166) (lf 1859763) (lf 1859763)))) (node (node (node (lf 873787397950718084) (lf 139105067049149) (lf 130851816718356) (lf 873787397950718084)) (node (lf 6912548903) (lf 1144021517937393688) (lf 1071953475720118320) (lf 6912548903)) (node (lf 9445602263833815416992) (lf 1134992876326748188) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345490593) (lf 846754799297871880) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 14161207443) (lf 141304224751841) (lf 1062934181703090202) (lf 14161207443)) (node (lf 8781505959783715618958) (lf 1008913530592428078) (lf 9445795924111591833670) (lf 8781505959783715618958)) (node (lf 1794255) (lf 9371954890327439704108) (lf 1794255) (lf 1794255)) (node (lf 66527500738633) (lf 1153011673150554120) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 102815008792731) (lf 3506487) (lf 8707854082677108604960) (lf 102815008792731)) (node (lf 1564823) (lf 1144031966183538774) (lf 1564823) (lf 1564823)) (node (lf 134154714497172) (lf 8265105231896812109908) (lf 134154714497172) (lf 134154714497172)) (node (lf 110621361578709332567638062) (lf 1153051255569743880) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 8191210140627843072142) (lf 3424615) (lf 120958896275516) (lf 8191210140627843072142)) (node (lf 139100906021021) (lf 7822176177757792567324) (lf 139100906021021) (lf 139100906021021)) (node (lf 105181121531399715324264476) (lf 1112518861070893088) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16712114389) (lf 8560081961807954444302) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 10134610055) (lf 9445872510601273245884) (lf 891794095449096212) (lf 10134610055)) (node (lf 57727112224777) (lf 1135014318951071772) (lf 9445624781828193304636) (lf 57727112224777)) (node (lf 98530627489893313900199942) (lf 900806794409476126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930430971941) (lf 891794094777597960) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 117110136316053) (lf 3211529) (lf 6936714450018637217824) (lf 117110136316053)) (node (lf 7583703081) (lf 1116999922052169780) (lf 1062977062656868432) (lf 7583703081)) (node (lf 1695823) (lf 8412616119798322495546) (lf 1695823) (lf 1695823)) (node (lf 128108474212521) (lf 96762929217544) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 51129505521685) (lf 3178821) (lf 127554355527716) (lf 51129505521685)) (node (lf 8120639513) (lf 136352529055856) (lf 8120639513) (lf 8120639513)) (node (lf 53332287348821) (lf 9372063005305799114848) (lf 53332287348821) (lf 53332287348821)) (node (lf 70926084202577) (lf 693632413309550606) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 106113677910173) (lf 3482023) (lf 120959567364166) (lf 106113677910173)) (node (lf 4362592315) (lf 9297942725255005323292) (lf 4362592315) (lf 4362592315)) (node (lf 53332690001951) (lf 15973376110) (lf 53332690001951) (lf 53332690001951)) (node (lf 2039929) (lf 8117459183229922230286) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11544002692) (lf 9445881521099734106302) (lf 6051252716781923729434) (lf 11544002692)) (node (lf 1044936280432255142) (lf 878296496611885096) (lf 140746078945348) (lf 1044936280432255142)) (node (lf 57730333745223) (lf 7379535391378320605224) (lf 57730333745223) (lf 57730333745223)) (node (lf 1099005867797004452) (lf 84668301131784) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 10671546503) (lf 3162395) (lf 129753110380576) (lf 10671546503)) (node (lf 1532083) (lf 963877535526600768) (lf 1532083) (lf 1532083)) (node (lf 16040714383) (lf 8412616123096857378880) (lf 16040714383) (lf 16040714383)) (node (lf 1941613) (lf 130849266237448) (lf 1941613) (lf 1941613))) (node (node (lf 121508719763613) (lf 3178833) (lf 891802891542118436) (lf 121508719763613)) (node (lf 105016045559963) (lf 8412616101106624823320) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287234073) (lf 2023432) (lf 53332287234073) (lf 53332287234073)) (node (lf 111225898279994892218925104) (lf 8191075022739054264334) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 15235063971) (lf 3375485) (lf 140752253354076) (lf 15235063971)) (node (lf 12819226783) (lf 864776897878818844) (lf 12819226783) (lf 12819226783)) (node (lf 9371954918371161194702) (lf 12013142084) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8389615707) (lf 9445723835731228196878) (lf 8389615707) (lf 8389615707))))) (node (node (node (node (lf 548883) (lf 68727329366077) (lf 738671708655091732) (lf 548883)) (node (lf 125905692598437) (lf 878300893584719896) (lf 891809489148756016) (lf 125905692598437)) (node (lf 106115557105825) (lf 9150593952646429409308) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332555735073) (lf 135805658841168) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 5436219407) (lf 70926889394241) (lf 792718201376342042) (lf 5436219407)) (node (lf 91277957943850287122137102) (lf 1008913530458210348) (lf 1071965570347958342) (lf 91277957943850287122137102)) (node (lf 745549) (lf 9150620980841263448104) (lf 745549) (lf 745549)) (node (lf 66527500755045) (lf 1153009474127265800) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 87971199107220) (lf 3522863) (lf 8707755003485306273824) (lf 87971199107220)) (node (lf 516135) (lf 1008922877850550356) (lf 516135) (lf 516135)) (node (lf 64327672078421) (lf 9150548940839411433544) (lf 64327672078421) (lf 64327672078421)) (node (lf 1135037413527748780) (lf 130849266401288) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 105014166282383) (lf 3318163) (lf 11811815472) (lf 105014166282383)) (node (lf 35738221912093) (lf 7895918118056491204636) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332555817045) (lf 12013748250) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389599349) (lf 9530179598) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 4630585349) (lf 141304224653533) (lf 792714904183635988) (lf 4630585349)) (node (lf 11342766215) (lf 878300893853155356) (lf 8781650074967428808752) (lf 11342766215)) (node (lf 1630403) (lf 9372080982320913285148) (lf 1630403) (lf 1630403)) (node (lf 1153045214564941984) (lf 78071231266824) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 29139004497941) (lf 1157564759124410592) (lf 999883785980477466) (lf 29139004497941)) (node (lf 3288719405) (lf 1116999921649516590) (lf 129749620555856) (lf 3288719405)) (node (lf 1925339) (lf 9372062976718496792620) (lf 1925339) (lf 1925339)) (node (lf 66528037642281) (lf 13288128520) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 981871590655615122) (lf 3440955) (lf 8781650066171335786528) (lf 981871590655615122)) (node (lf 2023575) (lf 1117015865977405536) (lf 2023575) (lf 2023575)) (node (lf 52232775721031) (lf 9298167936022699835476) (lf 52232775721031) (lf 52232775721031)) (node (lf 1144045712696983758) (lf 6493920524759159963662) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 35736342749213) (lf 3195245) (lf 130854501072956) (lf 35736342749213)) (node (lf 106115557073053) (lf 756690506821730332) (lf 106115557073053) (lf 106115557073053)) (node (lf 123709890928797) (lf 12013928496) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980549813) (lf 7305757407988951777294) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 13356032135) (lf 115457138711704186634747966) (lf 999880487445594132) (lf 13356032135)) (node (lf 89464347826474012186542088) (lf 878300893987373086) (lf 108857557303364) (lf 89464347826474012186542088)) (node (lf 8486466157489772093634) (lf 8412724190796216795166) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 107598678076773038304280612) (lf 999880487445102600) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7822230220957885309074) (lf 3490065) (lf 8117306070738196004896) (lf 7822230220957885309074)) (node (lf 106114751783085) (lf 900827140340645946) (lf 1062970465587003480) (lf 106114751783085)) (node (lf 5436465167) (lf 8412670162993851039802) (lf 5436465167) (lf 5436465167)) (node (lf 1049465172316979368) (lf 1071953475719790600) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 88521223397525) (lf 3293509) (lf 7305703376888051138596) (lf 88521223397525)) (node (lf 16711622837) (lf 1135043458626453624) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348809) (lf 1117019159479058534) (lf 53332287348809) (lf 53332287348809)) (node (lf 62129722695761) (lf 8559982882616152113166) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 123708011454623) (lf 3506547) (lf 14764703824) (lf 123708011454623)) (node (lf 4228341807) (lf 810733702350274588) (lf 4228341807) (lf 4228341807)) (node (lf 105784551419033653416149022) (lf 135801497747504) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 113643749955258445950812216) (lf 990869989521752078) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 112161730035844) (lf 2105473) (lf 720660608143589402) (lf 112161730035844)) (node (lf 59926672416805) (lf 878307491728326696) (lf 140746079010884) (lf 59926672416805)) (node (lf 57729796874309) (lf 9150422822457658785832) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616135) (lf 1062934181702746120) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 18143619768341) (lf 3522845) (lf 792721500716531744) (lf 18143619768341)) (node (lf 33538661720085) (lf 107215269527616) (lf 33538661720085) (lf 33538661720085)) (node (lf 7583965261) (lf 9298167925027583557696) (lf 7583965261) (lf 7583965261)) (node (lf 62129722662957) (lf 990900775847247880) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14832607389) (lf 3293521) (lf 999889283538616356) (lf 14832607389)) (node (lf 1126003273486450842) (lf 8486457120597125791768) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1794139) (lf 7986511880) (lf 1794139) (lf 1794139)) (node (lf 2023669) (lf 9445453619753585475598) (lf 2023669) (lf 2023669))) (node (node (lf 24741763391523) (lf 3539325) (lf 129757942218856) (lf 24741763391523)) (node (lf 1581121) (lf 8486403079600620503068) (lf 1581121) (lf 1581121)) (node (lf 9371954918370892693662) (lf 135805256138820) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 17114833147) (lf 8781713106670514438158) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1335429) (lf 114852675792889672658288700) (lf 9932668948) (lf 1335429)) (node (lf 6641602578041397330052) (lf 954870333587488792) (lf 96762929479728) (lf 6641602578041397330052)) (node (lf 141300197695665) (lf 9150611967044938924060) (lf 141300197695665) (lf 141300197695665)) (node (lf 70925010280481) (lf 1112519964609069148) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 5436219425) (lf 70926084087873) (lf 8117360110635189665818) (lf 5436219425)) (node (lf 131404458762415) (lf 1135014320024813612) (lf 8191345269503022563398) (lf 131404458762415)) (node (lf 876623) (lf 9298275998224501112872) (lf 876623) (lf 876623)) (node (lf 62129454243913) (lf 90164517175304) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 101165808427156) (lf 3424565) (lf 1044923081460154400) (lf 101165808427156)) (node (lf 1564857) (lf 1117009268907638868) (lf 1564857) (lf 1564857)) (node (lf 64327135043605) (lf 1026930673720262728) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826572574823) (lf 1062970465587003400) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 105014032031887) (lf 3514795) (lf 127555160834096) (lf 105014032031887)) (node (lf 68723570810909) (lf 9150296715071022415900) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555767837) (lf 135800021450778) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389566565) (lf 129751902421006) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1220741) (lf 139104664527037) (lf 9445525680646158417940) (lf 1220741)) (node (lf 11745419399) (lf 954870333855924252) (lf 9445804919216218685488) (lf 11745419399)) (node (lf 97926681115943860034904130) (lf 756691606333358110) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15504023779) (lf 1071934784021839880) (lf 15504023779) (lf 15504023779))) (node (node (lf 83417800140907063963435012) (lf 1157564758855778496) (lf 1153006175592775706) (lf 83417800140907063963435012)) (node (lf 4362477615) (lf 878307492533633076) (lf 1044956066809086032) (lf 4362477615)) (node (lf 6241787981) (lf 1144009971320356910) (lf 6241787981) (lf 6241787981)) (node (lf 136904835916005) (lf 14898937864) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1286173) (lf 3350935) (lf 9445795903220870905888) (lf 1286173)) (node (lf 3825639465) (lf 125357412712548) (lf 3825639465) (lf 3825639465)) (node (lf 122609976631495) (lf 9150593984532266614870) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144045712428351662) (lf 8117234003248553295886) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 4362346527) (lf 3162479) (lf 720964) (lf 4362346527)) (node (lf 139100905971885) (lf 8264916049926136627228) (lf 139100905971885) (lf 139100905971885)) (node (lf 9298167940976811344076) (lf 1466448) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 991351) (lf 8781496933888400261134) (lf 991351) (lf 991351)))) (node (node (node (lf 4899151881) (lf 141304358985951) (lf 1153002877057892372) (lf 4899151881)) (node (lf 128104984289447) (lf 954870333990141982) (lf 1071965570347876420) (lf 128104984289447)) (node (lf 1646665) (lf 9298275992726942973982) (lf 1646665) (lf 1646665)) (node (lf 128108474425509) (lf 1153002877057400840) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1237015) (lf 3277077) (lf 103364830920736) (lf 1237015)) (node (lf 97318457409704) (lf 1026927929907249210) (lf 1062977062656868440) (lf 97318457409704)) (node (lf 7449862223) (lf 9298113878533520130106) (lf 7449862223) (lf 7449862223)) (node (lf 1925227) (lf 1044938474622779400) (lf 1925227) (lf 1925227))) (node (node (lf 10537361557) (lf 3227975) (lf 8191147092427720228900) (lf 10537361557)) (node (lf 12416524441) (lf 7822194189957278826520) (lf 12416524441) (lf 12416524441)) (node (lf 48934106505241) (lf 9372081032898448162936) (lf 48934106505241) (lf 48934106505241)) (node (lf 62129722499121) (lf 6051252710184853962766) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 123708011454617) (lf 3408249) (lf 15972810832) (lf 123708011454617)) (node (lf 8523341855) (lf 7822257242551085383708) (lf 8523341855) (lf 8523341855)) (node (lf 140202833862871) (lf 999897535378866224) (lf 140202833862871) (lf 140202833862871)) (node (lf 141303956185273) (lf 1071934784022380558) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 113811198697607) (lf 70927023841345) (lf 738675006653104154) (lf 113811198697607)) (node (lf 11879686309) (lf 1008913530189774888) (lf 1062971565098647620) (lf 11879686309)) (node (lf 57729259970569) (lf 900812291967615016) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407277777123) (lf 10737680392) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 48930482233365) (lf 3522847) (lf 8707655924293503942688) (lf 48930482233365)) (node (lf 103916265447573) (lf 954873077803057163) (lf 103916265447573) (lf 103916265447573)) (node (lf 101553901350691461298487368) (lf 1144019866925006912) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 110016824881924623630630988) (lf 1153030364848504840) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 18144022454287) (lf 3539285) (lf 999889283538681892) (lf 18144022454287)) (node (lf 35738222026797) (lf 8265105198911463276568) (lf 35738222026797) (lf 35738222026797)) (node (lf 104576584825608357357961242) (lf 16576544776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2007219) (lf 7305649321597894688782) (lf 2007219) (lf 2007219))) (node (node (lf 55528357437477) (lf 3441023) (lf 846773491532791856) (lf 55528357437477)) (node (lf 70922862469153) (lf 8412670146501176623132) (lf 70922862469153) (lf 70922862469153)) (node (lf 53332690051153) (lf 990900781685899334) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114816747) (lf 693635711844433940) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1597575) (lf 141304224768221) (lf 120956211920916) (lf 1597575)) (node (lf 8412526040113556504708) (lf 1035935126880305176) (lf 1062946276331094064) (lf 8412526040113556504708)) (node (lf 9445602264933595545776) (lf 9150620974244193681436) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 106390194929471083827036192) (lf 720654007852449800) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 5570207763) (lf 141304359002305) (lf 9445525683944693301274) (lf 5570207763)) (node (lf 855780697969049742) (lf 878307492130979886) (lf 8707863110767084290118) (lf 855780697969049742)) (node (lf 1679555) (lf 8265096202707324796972) (lf 1679555) (lf 1679555)) (node (lf 57731273269289) (lf 990882084149297160) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 50029859659795) (lf 3359031) (lf 999887084515426336) (lf 50029859659795)) (node (lf 1564851) (lf 1026938375871692886) (lf 1564851) (lf 1564851)) (node (lf 134705007206549) (lf 9150620998433449492552) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826438324327) (lf 1062971565098647560) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7010483411371519295630) (lf 3457381) (lf 12617023548) (lf 7010483411371519295630)) (node (lf 103916399665325) (lf 6420223628153316507676) (lf 103916399665325) (lf 103916399665325)) (node (lf 105180088500219139439820828) (lf 87966299349024) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 7852564533) (lf 792711605111881742) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1006706695) (lf 9445872513900345131196) (lf 81369766592532) (lf 1006706695)) (node (lf 22542605918217) (lf 1035935127148740636) (lf 8117459208518689669180) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 8264979101420431556638) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8634112179769926238370) (lf 9932275720) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 99516071190675) (lf 3318163) (lf 8781713113267584204826) (lf 99516071190675)) (node (lf 4362477613) (lf 1008913530995081268) (lf 1044957166320730192) (lf 4362477613)) (node (lf 7315628109) (lf 9298059832039456702516) (lf 7315628109) (lf 7315628109)) (node (lf 136904835915945) (lf 17180917768) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 33537051025429) (lf 3473729) (lf 11006410788) (lf 33537051025429)) (node (lf 4362543129) (lf 126456924340326) (lf 4362543129) (lf 4362543129)) (node (lf 1108007568553951382) (lf 1117015860944175200) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 62129856946257) (lf 9445399576558056931342) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 4362346521) (lf 3309935) (lf 15838576708) (lf 4362346521)) (node (lf 9298023808194401697964) (lf 8264925057125391384604) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9298154428528259072156) (lf 16577708126) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2040055) (lf 1044913185855406094) (lf 2040055) (lf 2040055)))) (node (node (node (lf 122891) (lf 141304358756543) (lf 8707854076080038838292) (lf 122891)) (node (lf 828759099802173604) (lf 107212987826206) (lf 122052099571780) (lf 828759099802173604)) (node (lf 40136939708425) (lf 9297933724652820332584) (lf 40136939708425) (lf 40136939708425)) (node (lf 134705812644005) (lf 846761396367736840) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10671562903) (lf 3408153) (lf 10738139168) (lf 10671562903)) (node (lf 434227) (lf 1135014320964337722) (lf 8781713150650979549278) (lf 434227)) (node (lf 16040714439) (lf 1116994970223247418) (lf 16040714439) (lf 16040714439)) (node (lf 16846266603) (lf 120952453627912) (lf 16846266603) (lf 16846266603))) (node (node (lf 10805813397) (lf 3244363) (lf 90165322743844) (lf 10805813397)) (node (lf 34638710399003) (lf 8265006119719660945432) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287332377) (lf 135800692178952) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926083956785) (lf 720654010268516366) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1008911880453062808) (lf 3506553) (lf 122060555403356) (lf 1008911880453062808)) (node (lf 17114341567) (lf 837755300114546716) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862815) (lf 135802303053884) (lf 140202833862815) (lf 140202833862815)) (node (lf 1121531563521933496) (lf 1152999578523074574) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 113261375774854) (lf 70927023743073) (lf 10335322138) (lf 113261375774854)) (node (lf 15906250925) (lf 1116999921246863400) (lf 1153049056546455620) (lf 15906250925)) (node (lf 57730333745161) (lf 9298113868637915480104) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407143526599) (lf 891800691847462920) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 84628054144109948558278664) (lf 3408169) (lf 8781496943784004911136) (lf 84628054144109948558278664)) (node (lf 6936804533563976614036) (lf 1026930679290298440) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698586323) (lf 8265096218100487585864) (lf 14698586323) (lf 14698586323)) (node (lf 110016824868412175078228012) (lf 127550328799240) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 52228882915343) (lf 3490139) (lf 8781641061171104284708) (lf 52228882915343)) (node (lf 33539064504349) (lf 9298167903037351002136) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832853147) (lf 806241099852414990) (lf 14832853147) (lf 14832853147)) (node (lf 2056419) (lf 8560027918612425900046) (lf 2056419) (lf 2056419))) (node (node (lf 88255274414894044227608610) (lf 3309953) (lf 96762929381424) (lf 88255274414894044227608610)) (node (lf 96718788228421268288176160) (lf 9371900838335818137628) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 70925010329689) (lf 12013207632) (lf 70925010329689) (lf 70925010329689)) (node (lf 16846119099) (lf 6936696429023057936404) (lf 16846119099) (lf 16846119099)))))))
set_option maxRecDepth 524288 in
private def p35169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20446fe8dfb254a4a5c9534df7832237dc6fc929b253a4a5e9eb829d0c4e216c45981dd06b60cc2887d29710224a7a886d10f102244326b9c2ab098635cc9fdc16527f64f9a9dec579277923e649b88f8a82f1b8c370878aa82b06449ed52999012202c94c4fcb9f9620447e35413a7ae0cc43eb88b8a543272c94784d72511272e26684cb254125ce4e58972a823027405b540f8c1216729edc62727b5503643185eca8171dcc3bf8844a81322d42f688b70fe6501e3d18844a80b1fd41b5540388661e2aa00c35308394ffe2fc85a29ae335c48e253fd87d20a829fdc06d00720a1a6b8c4cf1ae202547154d719ae2132c6b98191239135ce04b90da930727944c14d719ae635c29fcc0470a814fde9f3801300f94fbe4d991a1a64e168a73fc57910b6188c2f64d73a34209c48e54d71899a133c24b848d27de1bf44d989bd130e13ac04a80971cfe38ac2638495091a01f4040801b002601240238ef51ae23b4c6b993e7053a3bbc198859d0b46052c28481371c8e042c06653f58f5a20fa9f9c1490b454fc60518846a7df025477953ed81464fae2c2812ea7d3491c42d9244a7cf130c0b28068a7cb1f143e085f0a7c7128424e93e18f8a1f042f353df894612749eec6790e651ad60178649048e1ad421d48eb937a23aa9edc85b0bd92086410882d0f154f66251849d0cf21cba9ebc40908320cc29eac2eb05d2009a9e9c6071e114f469e893d30bfa181c96e53d3a7a24af42fa92c4a7a317fc309860925694f3e262806ea79b06340c78330a797089c97349b5931e26d22f7c357022917ae2f784a70bd54f2625484af0bd14f1e072853ea6e31f041f2937090d31f0443453c58fca1ee4439871d109d4f0e17280c1069a0c0a1b4c2e706d14f063c087710a4d4efe18d831703514ef631285bc92cb259424d53bb929225a21b4c3e306d14ee61ef841e8fbb1efc3ee53398f7e4ce23f0c7bf0fc14e560398f8493e34e544f853b793ca26ba98ac7bf26294ed61ad931486cb0b8408d8364a7670b841b2419f86360c5c0cf53b192724ebe4f989f0a75b1efc1ac87daa75715d40bf8120a7530754211494993ca252299cc6c9267113f607484fd0a8123364ab89d311994e9e4c589e312cd250e4a1894513dd245e4ed8916a74b02cc179492b93e624aa9d1c2310d0d24ee49d83f8a73b0f6c9ce53a18caa1e2a9cfc1a505e54d7e9af91b508be47129cec22d05a20a7a9cdc7bf0d8a1f6a9b5c7bf26d54df63db833b26f925e61f48732923b1edc3c985330fa24e544bc48c391862472179c2df05e54e663e087ef10c94e5e17283ad06921ebc181539593e627529c2c3450f6e4e12481c9c712054e4e17387fb06e14e4649e89d993b627629c7c7ab10814e36039890aa71704149c4c8c113bd0c1e1728306a70f1fbc41f538584a21f449c1c903138e27729c0c2e506920c0a9bfc3450f6e0b7c3ca81f526fb1f4417881a5922a275a0d0c1a1064e06929bdc8c3128523864ed88e0a6f302b408053778f7e1e949b983190fb54dd63df87a9069e1f6a4e5c9eb11bd231646289cb0ed923769ab88dca6e718dc343491593d624529b8c7fb10d1247e462891f06254dbe49e890193b624024d1c9f313454db647089db12794dae3d187da938b271c4e253698f060cc29b3c7ef0f154d9649c83f891c73b1476184591d8103ae07583309183230447153639d36116474b536185ce1f043fd878aa6bf11c423291b2a6bb3ac4756935b88b23aba180c2e506010c16172830486c70b841b15359934627cc47e535793e625e29aac7ef10cd0a9622c8f8885470a8c19282a4a6a7253446bc9bd11ad4d4627e8526908f15fc09742ff85ca0bfa421c8470ee2210a998c7bf0f4a4cba335c2e706d119963d68844884f1efc99841178cca1dcc335410f822e0c6c0874423884e0c5c211534f99e2350c4498d469aa333cc6a888771aa54d3645283df10d14d2e08a81132693057c9a3c03700d126ae1a981cb022922fe20b840706611ad64a786b5117e26aa9a2c283098a00e403549b19362252e4e9894aa6870c9420f5341898600dc99fc16b00d14cf61aa87e092fb25244f2897c92170a3c189890b13b6248a229c42f08a54cee3df933986b21f82295c35106ae0772291c5230eea14aa99bc7710f021482486c27700d509a64e3890c84c7098c18c8268a65f0d643ef4b73a65e2dcc5bc854716f94cd60638526a6670d6c3f0533186b61f7a997cb6b16ee152c5b64b6b8aa215745b5532d8f4a1f62995c42b097a1914017843aa6530d242105327937a261a992c42b097a192c01a843aa6471eac3c553218db612c298fc035085610ec101931d929e23ee4c788faa63716043c5531987ce0cc298bc58509614c563d187dca6270d4c212495393c6254a988c7410df54c3e189891313e6247a985c3eb0fde4c2a465c9e311954c364f188e6932b265c4ca453389f214ca985c7c10bbe2274434530989c61cda983c7c304620cc2982c79d0dde4bca981c4e701054c060708112a5ff0d4c0e88110a5fb1f0439692fb84721a2297cc71b04520a3297bd2f71a9e1a9464752f78d1a1a4c64852f58d1a1a4469052f38d1a18d432752f1866a0b7c0fe838905e14bbe070853ea5db097412b8330a5d7013422a52e9866a0dd41fd52e78c6a19ca3e5c7b70f952d7619a833f16b9) (ReplayFast.packedGroup 6 0x27ae2c289eaa82b145421f540d90b622d217cc03b05f150164df8724801f4c342b98121001e24929edc573024b027409253cb8cde11229d5c0a3025d4df6424852d0bd54cd614c807ea5eb4bb416d52e98212077a973c29901010426084810b0661195e32b86770c7d4a3e14c84e70101491e270804b010548ee36c828b0e4d39fe33c845296d71384025807c93ff096c16e46b588ee1ad24f9c79526f924762a5891c93d7138c9ed49e989ce50524f2c4e32819278e03093aa93b71eec9e549d38f6a4cd24e8c56916d5273e3dd92e68ceb1eec33a46738f7619ca21cc42b087110f6215843c887f10ac21f4437885610da21dc42b087514c63de85308a671ef429947cf8f6e1f3a3e9c7b70fa51f363db87cc8fa31edc3e845358f7a14d2428c7b910a1214e3dc8852909f1ee4427412580c20492091c061024511162168444889310b422449cd8d1e4bd2090c06102410bc616f82f085eb0b7c17a407580be01d2223c42d088d272e1e392e8938f053c92349b785ce50124a2c945251d265e272923a928b13244e5493789c639fa498c9451261243e4a2890e920b251448248f7928a23da477c94511dd23964a288e49243276c4904935926e24d2476c93711d9236e49b88da92b727944ad4577932e15da4bdc99712f525d64cb8974919f265c467499f938e267a4cec9eb1399263e4f589e8931727ac4ce492d93d624b2483c9f3120d23c64f988f092ff263c4ff4933931e24ca4abc9d312ad24964f189249177278c45d496393c626da4b0c9e313151db64e8876c92bf273c3b6457792fe15da24dc961093525764af849a92b7257424d492792c6126a492c95b09350c4e493831292472494189492192460c4a45ec9210625004645e8010917722ec008529f885611dc322802f097a4a7a9e3c15100d2128409753b58f7e4ed29e2c3d527894e8e3e193a2a73714149e353558f824d529bbc35927354dce35b9376a69b1f0c9b9533d8f824d32996c7bf26594cc63df933ca65f1efc997532b88ee4caa22ac42f08a9113e217844ea5d710bc97548658f8221925aec34116b90dc6173837086df0b9c1b7486d8f8221b2433c7c110cd141e21885068fbf1efc3ef47db8f7e1f6a3ecc7bf0fb121ae3e0886a81570bac055430385ca0c0a343c7c30d0d4bee3e192fa8d131f0c34446838f861a0a978c79f25e11a163e1868488a310bc228463f886618fa0f5c2e903d54bbe3e292ee8a7b1f1429e45458f8a151229fc7c50a7d150e3e285428537139c14d49bd8d8a4cc24c6c9bd13190be6198810b05f2032a94bc4df096115f62be9296a827127425385b8a8130a4419849bf931e26faa03c84b0e4d4fee27382990e654d6601d821aa5434d64125529f88764a664d886fa919324dc46442219022168a10cc221002e086214dc049053601fa706c7ab108926be0ca8330898f26bc2638e0d253213448e85299935e131c70691c4a52f15ec3c5528fa542134426992c29c1b13242658757253d131e4d79299098e501c0c8807d008e012404093fb28324a5c31389af098e4a3c2698e0d2596383c9eb87512592502431393d703ba217c42b8331282614ac1ad88450ee61eac97d86cca833131c953c19127ed4a6694c84c9254d505ea0b872ea80f4fec91ed23d21b924a6189894512514fee27689aea7f322d4a0388b6a0df4fe40a1814920dd4fe6889813b21594fc61a8841ca7df1b5436986370d114fa63ea88b8a667120c36752a7a3b21d548ea5299a5324a343af92a6a5331d543ab9290a51f4a3c94684cd25494a3e3a08757251d48ee2c28199253148e610782629e9710c42584f37a472201c91d4f299e6e050c0a58f289e6f3cdc09f8f4aa53b2ba457a887b15e1261e4c389bd12994a667e5812ea48f061c9f8523f8ff221a264cc8110df9325e64b8c8310f632626fecdfd02190db617383e306d9123624b8495091a204491f52458f7e4cca921c6110b453786173836c86d70b9c1b54d718f16505c21984b091cf239c05c89e311a126be6b884c9234635c426a84c91f1a37846b884d1099249146b884d10992474475884c71bc235c426484d323ae490c9fb8497091a491c4d786fd23a926be6b884c9098e3784040828909a6475c921929927ee491c14e82ab135e279448882cb00aa4a5c4218cf5083e0d4c5c15247a53a4ae44059246a53b2024408929725794a666f084c71ae213241f991d9252f01f4023862710b650542f585810a831f142a0524780fa011c70592cd0c4e216ca0a85eb0b0215024d3c9db134d49160c891d0a48709c48ea523fa7de1bf24e6c9cd0ed937866b8923f1bc1490640891cea47f132491ec0911d6143f600e821a9f97006c03e4de19bc235c247ac99711e9378626490dc9ae7182c2cf4d719ae6490c6b8923d0996490487e923f100e491c6f086271f95443e2cf8faf930625a26f0cd73247a13342659241248635c487e923f100e4fa492384cf1f5e49146f084c71f960644a0a807d0bd616049fc510d935e27944b450fd9ae648f41558df71f97025c87e48c7918e234e4f288d29bfb0c9c20e49ab81be26aa6fdc22d054113f63e284fc91ab274c46a499393b2264a6fcc8e713c6251a6b9cd73238937de26193fa9ae735c426384cf099a132c6b98fcb221e37dc04b910c9bef4a644018191010201f402480471bee)) (q (ReplayFast.packedGroup 6 0x311c233846b1df1311e5b9928508fe3baa5b9c46308fa11e477649d199922fc408d8c4681432dcc05089d10aa6153469649d19a52157c69b40a18ac627442ac8d26807700ec06780cd05ca0282ac6d58d2b1e1ac43518c8aab1f563464886ab1a99563635686b30d4e3222ac5d58b2b1a345c3548d20ab1b1a943578d18ab1731dc63c86a118e5562636c84cd1249561e3748924ab0b216c39a45d382e614b42e955838ae2132c4ad45c1808611222ddc5bb09421702ac0d3270b4d55fe2bf815b00d216f400a951b8266546c097557d90961742abdc16f04f601b2abcc35704c955de29795758086111a9edd3db01760e042d2557390221692a1dc573287555c64c385a4926b24d44c4556f91da2622ab6c10b082a077aab5c439130e167aab4c3190225559e2629346a86b50d40975565896a10e2ab1c041088d5586017847528d94dbe19e936ea9871314a61555f90d6219418b87710fb91c3e3c887ca8e0f1c1c251870eaabb116422f8ef8aab7016c359856b270955663f7933d8bae4cf24ccc1050c3e23944cc55578b0a04c29eac02727aa08cc198536f84a24c669b784008fe71e0c3bc823926311fc63f887f3096155561ad8114aaa70f5442755518d1e273aaa7c29d031e0202aa6c4c302ca16e2997c8b7116a1e8c997554b8fde227441e55498f2a1f426f0c3d91bc1551e0ea83ab084151c60259470aa8b1f9442755438f320cfc1c693a4aa830f341fe553f8a9614caa9ec76f0efa149aa9dc3b9278554e62ae87ceaa6f03642b19535816604021b6c12706d954ce26584f7274e1732a98c6db0e1554be3f78868a7ff15c49ff552d8af2138c258552b8bee13da984c85b261154a61f5886caa4f18343a384f6aa4b056c03655238b7217042b788032a4324944d686fc921b00e448653c989524f242f383eb10cd547e125951d92062462a63d4c72755545e12595170c9d546e1f189b6aa3312bc3845517931623faa8ac4af0b71544e02388beaa23188ca1e550f806e05ac037550d82ae4eaaa85c16511d154262bf8132a87b138ca1e550789364c9c2ce5505829e062c9d555038f7e1b32a45c70f0e121fc4a45550189ca064403e54ff905e18a42de84af0e0953f60c581daa9f703e405c54f988360b72a7bc92512cd53d64b384f6a9e7255c4b5547d8db60a64273829b28fa1c2216ad33500920b52a78c57312b5513604e944ca9df064494754ed92d613da16ad28f05324f3420a825905a953ae2618068a9d304dca1f54d78db61cd29f6c19927d950163d994d6814302841984927a80a249aa73c7f51bc125f613786d929be25f2100d31d0401539601784bb0a1a11d46b989870871538ea04819b833601f2a70c6370f15537e4da8926a9bb139403e443f806a192c21f54db92ae2572a6cc03702ae01a2a6bc2130601535642d872ea99f12eca678438a9a7130c0ad8068a9a312ec28a9465299f261ca2554cd86761f32a4cc09d00665264a5e88d1091e4c3409054cb897a10e2a64c5bd0b721eb43f8878aa9530274a5447fb8ff60f9443354c787c604caa32c03328c953164c78814a98709fc035455b8ab6151c2234d738a1a35ca4bec64b12f94c46074854292fb1b64988456d887225f42b654c189ae2492a04c07d281201faa5fc34d060552f6289949926a610e2a5dc8db131152e61f0836aa96f29c43548b04a96b066c0ce8330a8130f9ca0454b38a0a1502a25c5fb289552c60518132a95f12c409987fd06d514e629c8506a95b14dc283420b8416009aa55c317034552a60bc94a78aea0482a52c4e700f9528e023804906614f2e26993ca935f065c4d754a18266065c4db52a1844e4a844ed549f87ca1fec1b55491885e5242a4cc513293152760278330a937027405c549981ee02e2a4bc6db262d52561a681149cff137c73f5493898a0a0c01c806ea9231b6c94b48e9898a09fc03648d591aa23a29acc7a926b1523e31485bca66b139c99a548d8dbe522e36e878aa9131ecc183548790061672a42c52f088d520e2be878b0dbe12c2a40c641087551fe34287850a7d51162699444a8fb4d3439953dd8db6137c9ee5359869e1f72010c021043503569ac8302819f035400a80cea8f7161c3c55479a51e0a6414d818f031a4f34976841505b551de4d2898b0c9d51d626087051e9720d4411857d1e961e2aa39c3e1136d519625d9464a8e3138403f546f8a2a02e2a36c5130871508e0b99422a8d71304a34c82f0e09519e324843aa8cb145421c5463917222dca30c7ef10d9517e1f287fb10d94e8632d93a0a8bb18dc342545b91362102a2cd3cd00fa020402382950661515e03e80470661515640185a4a8a7253446b80ba91d723ac24d54518c821c22a27c6db0e1151362ba896511da0482a25c5710b3d5126a238438a88b192422e9444a88f254c4a35445887619bc4a389530891510e2e7898d12b151063d68840a84f509ca1d53d990b64f62a1fc03904ee019aa1ec85b0bcd50ee04e81410241038e07180e7004d50e622f8448a86f02740905435831204cc1b589b70f0250ce3b894318a4e16faa17c165098601b2a16c03700cd50ae3d88528a8531ec433454279bf25052227c679089d50964a3857312494c5e2719316a8470a2403d5421895e1cba32bc1e70cad507e3c08540a83b143421c541b83ca009aa0cc41b05b5) (q (ReplayFast.packedGroup 6 0xb72ac6c5132b19589606f9408840300d410054278066509aa5ec0332979003e030800eac3f2224b0f544389a2510aac4c4b92b1153fe26094feaa6f0ce4a9b5527899a549aa22c0352889526609c9498a4771d0491d55ed867658daabbc6272bd95576442962489ab1354abb541d805e5072683c4691a0d323e22d955c8e0311fc3804c75991e31d2aa3c3492a8d54e63c99538a82b00cca0a49f385be27cab2ac4c52ca951ce1ee9472820f151c08356318d1a58c2b0ec33b2c39170626a85c0a1770f4c85d55c98f2a572239cc4df0e7155ee261957a887f12f421f554986765522aa7c4e72a9d27ae0c589ea93b71a4c4ed5299897a4a6421d550f8986543aaf3c4c32bcd57de1d595f6ac370eb4b0d55f3914e4ed2a9dc7af2a75195e3708656a7371f149cd53778f4a4dda10cc4c12be5035606a8218a52f15fc94b53cb88ba4f2ab2ed3bb0875596e1ed82a68b9f15c42e756598f66198a4bcc9790e5d004646b801092e3236c4b854d189921194ad84367a77613da0c4c14729a1054e0a98367031204b2b2bc18b0b0a054c0975655850a01aab29c3e7054159461ad87dc9ae712ec6b9564f8a22167ab26c4592649592e09784a700f9592626b8926ac8f02fc0135645a5da0b72b21c5710b45500e2189402ac83005400c8847032e52baa54c139295158fe141870ca7db055c9f6549b8272526ab1ec42d0ae21344492563b8e661cc41f586e30bbe21a2a82c5852a090806100843a80df00dc03754c18ae25302b1cc46b279551ce0e5931c8e6f0e94a3947318e6e12a43985637ac3a0694a6642218bee56244c08220ac6b028c096541b885e013ca0d548589a2521240bc7e9102d20563cb87e90dda2052b19c79f05e5041e2e38106818f1ed406394beac6308a438d89ceac5f1e44354962d868a1f32b15c3450d5e1f4a07fc05501fd58a6388884eabff0f4caff562781d206a2b12c78f0d5e1f32b11c225049558863cd82f2ac3f0d043c7837b0fd20ff44a18814ac3b1e54178561b869258663d78300ac2f22a41aa9314ac2b01cc7ac561381820442b08c569293b1e54a4e560f8e3a22043f69552ac1b0fa4435560b8fca2142b04c3e10e69581e9ac933b0439581649c9603a75e213ab00c33f13f64dec200536da6da03fa85dc7ed10a105ee0bd90baabff1fb42e488508fbf1ea43ef55fd87ba108298cc33d2632092aafdc34f06051f7e1a787deabf30d3c3d48300abef1ed40649380abeb20c4385511f9202092a7eed3af11f905de0bb8f6302f23f720bbc17f02ee447aaf9c83b0e1557c64a5895cabdf10bc2189252a7730d5445193b89bfb0d4c0e88dfca78f061c0a893c700d2006c24e807cabdb217c0c985ecabd70cac15055e9875e108a44cc3f310162262af3c16f2bc520e641c878aabc700e4af155e580720a0403555e3850201baaf0c4e100962dac22881730a5a173a953c4e5254d577e1a682fe8e47025c88445d1809625bc2e889bf09321c8aac1c4b72b0557762968454abb73ebc2d155d9a4aa4a04aebc29928e153dea7b84f6abab004c03350fd802643f2ae9c6370d05231e02e88c7016d03b607685f303b9574607681d8ab9f0f24485418582c609ec03340a5814a061409755cd86960bfa394c16300cd19860258e7e8cb3198432c878a8ba313844b78967137e25842e885cd02e614b40418455051219b439455cb83922daa93cc4cd099649e2a8cc4a12a31572619d82f4ab8f133425a94652776549aae2cf012b87023471a55c185c20f4449446758c6a19d2adfc3b1108556f6273804b0cfe114aa0ec475283956ee36d84c12a5a48fc25855b985f61e2aadbc4c5050a01b2a21c469008214bca218446824315cc09e8120ab6b05242fd82218ae212fc11055b3805e11c4ab255b180821122ad7c439130e1672ad6c3db054156ae4a789b50ded56a6074853eab4f061c5b555a583222daaad1c94b086d54d6205825905b90c3619c9534820f037429940ff820e0c3407f549d86761f3a026c04d29395686125959fa7061f4228dc4f90a3556761ef931cab37092ca8e82f4ab330f740d1831b0841565e3549384ab2b565caca8f0108da3b92acbd2af27d249b2acac47508f6498a94bc42f252d55d602584e108a1113e26f844ea7d311c42368f0ca63b0d4c210525381c215027f4c327062e04527dfc98b13ad3e060d282f49eff0f8c1b54f7589aa55d2714c09d13c534a62ef83eb10d531e663c8f751efe19147c04c7998f219243258fe898f33f043238fbe98eb34a463c869518e935fe33c8733053e012c29f84549a6f36bc6db80951ac5344e41593e89a0f117c232925a96f3037448e4017802e01a2380c47508d2494a37cc6f909221c025bbc095011235fa5b9cb732b2a3b6a5b4c43b16c74c74102457d8caa15f239cc67f08a91ad621586b48aaf1f0c3e087388aab155471480951f35155604780891d8101d603a85550aae2d942a88b688aaf15642a98d128aab01d46838b630ad2343a03ac0750aaa2ddc2b28b788aab15ac2b38d3680eb153c2aa855716f9010e02184d500e9565623b846b2499332e1cb837f1995564e26585fd09ed56360199564ab175634ac554cd8f2a5332ac8c9d91385563e34e8c1ca50b24ac4f34d298d5e1a6468f4c8f8d2e1ab43588c8e9a4f1f0c3e0872e988f0134229446796e6) (ReplayFast.packedGroup 6 0x48b46ea90971ba64a6c39f86d9023a057c033826b2532192c8aa82f907c227424dcd095244e488c90780610ae61cfc26686d92dae5c244b38955137213dcab187270be64df224ac4b509ce125400980372a0246548c885fd202a15b4296852f2de6463224ac4b508564f1c24a89e9099646442fe91990ae20004a0e850d128e2534993859d0dd25b422b6c0f90ad927a69f393c709ce12d491492251bb2375c84c941d0a1a181c2b9894d264e5aec2ce859f2066200c4088137019e47e224ad3e7278e12d4ad2848323224664a0e850d0c0e25344a5932712d640dc9a484a113d2125427b8753233940de25a852319fe189c24a84f70ea640dcb5d909e892b1254264859d100e48528ccd3e723250476030802f0856148c818851301f2558404e8c45128e253449288d7023a02e217bc0952331033eaa7829b28ae042417b840d019e0f0499b8370ae5b42748ad90352e5a4c92b99c42b213a456cb3d9731928e4c92917c42b22ae48bc84c93250c961cfc36c894725325b5c135942f24515cbea32972d930e5aeab94c17316d5592e0098015030e0544b25572780fa006c065834903b15aee2b985150282167a263c4c72df5256ea7a895b2aca1cfc8cd5565896a10aca95800112ce4254b6b922692b7489484c922f0c0e5b5c39f895aa9eb488c9149683212e48b42fe80610aea1cfcb56495b899a53d2375d3bb2ac9131e75484b51d761d5c26380130072540475b8eb31d225aecac944c7ae4e012c26393c70eae5ca425a842b1d66396c303850d00c215cc27b89690dd6256ab95d10d09ed131e3ab8497099209bc2635729a7ce3ad2b93d3e70eae5c9c75a80011d655c9ea808eb6ae4b48ac908866f24591ca626684cb2d02569479044c7898e3a64140c2810e5153b62f994ec8bd71f143e085eaae4757c499257219022050c2d140018a1a181c25a842b2b2625a44a486eb2aca0004ac1552b899654aab8fc89f26a95c764b59592ae370d9ca325719818e0c0c3d785baae2f0f6c20f56fbadf65c5691e918e840300bc07982ef028a080498f5411827603cc1779410a9cb539490b46ff897a10ec4d886feae270104a42571187e64472100c00d016d0026120820100120172b87c6b908a95c3607d80f320955c2e36c84d312495c2636c84d312b55c1e25d941cae0b51949a9946eaa4309c44089520ae070f7c4354935926a0e6ab80c0931d51257e2bb895eadff45542869152adf75becb7696fd81264352b7dd6ed1d515be60a48beaadef519428a81472b0356044a656f58ffa0dbab79c4512de3115433c848aaddb0254b7656ef8916114ab76c0971ced5b5e03096d6add717dc74356e98cf21152b73c8112dcb1b6437e46eb893225244c184370dd61672430c861100152c60ab94b0a8ef18d4a3b8672adc7211445856e1858e2bbab6fd1d722825b7636c874104dd5b6e2178480adb306645b554bd813a04e4a5e4121876a0872001c003261a0482b6bc5732b115ab6b5684f6adab259cac955eb864e57aa37cc94f136a1be2a26c06128995b4e1ee83af08395b46b3d907cad9f0e34af656cd8c965ae2b65d3830f9909be01a864b04de4a62b64c2e505d20872b63c6d923355b163228b36ad8708341a583b505fd06960d295c88adb00cc289856cad83133426492a4a8cf00d4a3356bf82d2019ab5ec0df06615aee9dd9324ad731b6494c56b78e9e1cfc91956b5ab264eecac652e38e961d7497156b387c20a82b45c4e12d1551be09e802f01e60274a374c9984e232627e5c4e503323f2c09a5437827250da775d35f191e3baaa90c6d90e825482b58d28d08be3c02b57c0610aea25f6215897cad5b56244b356ab812e3b0aa54c4c302b615fc2df48e781e652a409c809d11cd5aa67628475242d5a9e4da86fead4b3c0c23a92b0ad4701842ba88eb29515a8677e84752555512e0a38515289559ee030967aad3f192c13786faaca72dacb299470a5174a2c22e84771dd54a2e945845f1dfd4a5e2619296842b0a5404083dd05b1082e10a820a80430054010569da1ba474480d8189239d5a6e17282e9043d066e023819aad3345b40c4916ead2f1f043e281910be15a5620783c2ad271284257870aa8b35164195969180925022b47c29501015a360258b6b031a5022b45c7c30f8a012c22a5689899a1d1c30984f6a867061c4e3857f02aa211c098801b01525a1c1b589b728655a1e14a818f00f55a162b985711cd537e6a328df928755a0e26684cb25b55a0626684c91de9384e207841b2361363620a825d05b9362e6c685150a1a362a6c6cd8d0a26384a89cc4c909963bc2073c2992cda553c36d84e70e6a039c16c8783083621a2897d1390c0244ba898c5f70c1a44c2b3fc7c308a9086613e8218a9071304a41567d89a6558aa50c0a329424eaab3dc575124959e6b3c847508e63bfab3cd2ad08ee3be29e5c04127954a6e26684c9253505e62b98571215d048e2ba8179024559de301861925b959d603e8195281159ce47e8907051d59c6272819900f959be3d88526a8f71624a3d566d89ca0644040566b8032009410b56698f660c02b33c7710efe199aa2bd3cd28ad039e14c84e70db64fec99a873505ae0b6404080e707d60d4498355038f86540ab32c6c705b9598e16b82d906a20992b30c96f09ed501e26b9406acbf1eac33356378816)))) (q (q (ReplayFast.packedGroup 6 0x25345b088d70a4655ec8d1814516aa02f40ad82ef20ed26466478d071db525c630a80f709ee25c4bab4713888a1c4cac948ed91da26424abc9572e392a1e54381fb15215d5e018814505de02da2a1c0e10a85080e1778202ac6f09f4b1b56bf84f65afabaad077297a45aa951d2a3258e117494652a388b211bc9515753a1ae43840ac96d720d1066e272819aa25b44b489385f70a2a5d3e2b8956a93a300d44e8477b8ef6199aa33c433093e12b4385965f0e11504e26b96a296c7519c3248b62a78337e4812470dae9e4f04a0945ab8b561c32ba8c41b0c52077a41cd6692c321c1a413c82710711b463df87c30ede1dec36856778c1e59da9b4c61125691de63bc9368ae9f129c24e941327ea16f263bcc751a42347434e8c76ae9b0ed4068505f8a26143482f52cf8a2a144c967425584b2095419840eda8ca253499388d70a2a37e404e96bb02e603b405c4f7f9efe211aba5d3d5046e0cc2ba4c0f90a262d82ba2c3192e895d1e9da961703bd5d1618b82a8ae871fbcba0c7a31081053e051814f0265184e309860d1e0d5cfe40593feae7b08e4366573b903a1e2aabec4db0aea05fcabe510da78e4434b445739a6b21f743d2821cae6f0f7c39a56f385265bca4b9c2eb12e55cd63e187bf0da55cce20882dcae5b0b941748216ae4710444ff56f3852e0cc2b12d62500f95b9697682d6adc74c543ee87a70b7d5b7e20582da823b0b9408e56dd914e4d62a40c94929010e6e40483f507355b1eb639678a5331dbc3bc87c12dc51cee36c86450e764a62b6ac58b09615b4624186d2ad9b120c9f756c788de11b42388f0aa78f20249e355a1868a5682b5cc64b0dfd5a96b52846d08e23c3a775cc8f26be3bac2368eecad435a84b57c46d08e23c229ddd6892776256a94fc60109ed460e325864523051bee32586fa9277245449d5293a5264a7c239845d1dd94a4e23b847508be4a4a26cc4d912495aa64a688d701791b4633486d0ac971ecca5f449b89364c9c2d256498f0220f2b21d6d713595096a129464aba3158c3e855738db21cf437b556f8f821cc2ab2c5710b3953d63258645228d521e40491a2a8db1bec24b84f6a84f3a742868e9e8df3192c37c9324a83b184c3a984f6a78f1cf4b72537d8e7a5ae296bd4470b814a7e945846d08b24a4a921c2ef234548de3df87c1116d48be0ef80df03b548b636c873b253d45be28685152095454e29785ce988f137c33c916f188e454c9765229814a4bb2912c6d90e7e1bf290ac6d90e7e1bea8fcc46d1c5d46662368eb2a2f326dca4f88b4a15742ac3d586d4a2df137c33c8e7f0da6311c02787d70662454e14b885d0e6142ae36a86d30c6e19a201dc1090075427e11b93d4a12b201c92150378bf6590a819d2d70c9245e26ecc5150ae255ca6e9c4d12cf527a63a087512591079e21981e7004d25ce17280d092bf1eac334472593e2213a263c4cd098d027e04f809d12bd146e08089730a3504761a48330801310acb7d811d0012115c06789e92b2a3bacb5284bd00961384ad2845328e21b6433682892d42374c39287412d51374e85584751cc927a60048457023a3bac0258e7f2cf11ca62b994268e4b01842ba9648850300e4140440d8096138422982f9a8e208e4b29400980120474b7d9083019f592c9e34009823a5bec0678013007200dca8089e900120be425e842b23ae406c8e686d90e82256c1378947137245ba004c9e92df6033c0098037007200a408e84e700fa406c0b98df9239e50bc135918f097a47344ad89511d62232407c91410c960022067d6fb00c204749f389e9019e2dac6e9840d0e4a15ccb6f8728881b4f9c8e7918f0ae612f48e6850d1bb225344a88eb1264e2324017840d2346376e0a19572881b139c03e803d0536553c0b18dbb1b6e4504a2b8241081a574402e4dd78a1a375a067c9e92df604740c88dd3019e5b7c17c40cfadf604744f481731ba647349f38191239e14346fc857309ce12f408c901b02be019c1438dd9129a4c9c6dd8db723a2033c2fa94869bb312f4992941d1d35374eb7d89e9023a0a048d184bd239a3ac46e9850d0ae6050c4088dd7aae25c1a6e9d3e7239d27a608e91d49373135cb3d495b806651b2493c0f9028202e2394c4bd08564544910920d264a5c2c4a34725a2da4aecb6e921885f312f4215921b22a2488426b82f8892b1d0436c94651362326217bc72d0d990476b7d811d08e211b4763845908da11c425a849505ee1c9401c964b2b2a399c3948f0f1e125abc74e472588e211b422c82f7092a115c25a842b278e56543ab8eed1cce1ca47878f0900961384a38845300c215d436c82890cda249a330d6bb2ade50ea263c6d90e49125622c846f08da11c422b8f0b0cc23bb217bd5a51dd90476b7d84b50856131c01782f7012a125408e8013007200dcb259501245e132c4ad85fd137250bca7a95650e7e5cb24dcc26b1372427483a89d18e7e5b324dcd6c7099612d421597332cf61cfcb6a495b88564254913915305f301842ba86d92e45047617b8095092a12d421593c727ce256c9f393c705ee025424a84b5085613940c895a52a02066cb3684830036012414489b9023a50742868607129a252c993896b206e4d240af84a12d2e0be427b84cd0992484a17cc7530e7e48dc6ed862727ae076a08ec42b096a0a244dc8483005e) (ReplayFast.packedGroup 6 0x4404f80bd08ca430c86c849389721cfc269842d13a24c941358273128e252c86b896b2af613dcba990e10bee019cb6b90e3002659c4834446b896e560c4b4952a813f004404f846a865f13940cd96711b2a0854976963702e105d60ac95b6813f0cbc71f832f0022116425a8175013e183c0c4972f1d763adc72d84c504fe59c4009806a813f027c1978eb4847f120c64d41758022027c235823f08b212e439f84d3012605d475a409f8022027c230846508b23b7204fc011013e12d4235c0931d59027e1978e3f065e3ab404f832f098611ac036827f1d7511ae197815b1cb652f4759409f865e55ec2c680bd002211ac74b8d6f1ada3b4404f8edc88d755ec21e8e9104e63aaa21ec9d11d210cbe0498010817b00449a2890d098602f4197846b087a11642328e7c88d740048038e3b2796401221ec46b224e4424745843d226511ae73b8463a1b24f2c872432f817a3fec05e8e7704ee00e412d972d017a243426184b3287e04dc9a2801108ca00ac1979127221244b46d395c7033636e489b432f802202f419790d90e7e119448684c3094212cc24e8277287e10b4a3295c7128e252c4a996d712d659f4a95852d08c605c4b91907288c74e04871432f817a243426190e0817b004405e823f812638fa05ec90d098612cc9a28011017a024c11f845908c63b8a11fc09312e2134c75a860f09ee25a44a494651d5902f60088093017a049622c8eac817b00449a28277121a130c01c825b2e5a024c0928ee51e2e35ecae381891e4e02f478f4125802209dc48684b30986024ca1f84d3085a1cfc09281712e4608fc27b896912ce252419794651d690cbe76f96d71cc108fe30c860f1e35049648684c3096650fc0ac81251da23b540bac60f2e35049648684c309663ab475a860f191d02f60cd8db8802300440ba90cb1b4a0492008c17500223624092900c802305d4008899102ea117c11f401182ea08fc0ba80110dfe02f2008c175132203cc00884c504fe01ac009846b024a1f0c197831d0ede1df43e08e01021a14a428a8b6f16ea1c5c5b8446ba2da5a64b82967120ed00460ba8011047f08fc8af4011aaf6468c261817513221bfc23580bd04fe01b40ad91410926123c0a280112105264674d8d77024911ae26181750dfe02f413f806d1b7605d40ad81252ea902f60ba91711c1602f20bad345287e243424e84a1098605d4235924113224404740911727964462920d03d1c9241449e5905288d711049458edb08d649824c8d1b513223c0495c92c7087b5194a23843c93233ac49e592b728ca5c140c4894721624afc4a99241270105d648684c3096609dca1f9345007258e4320865f248626448808e812226446422f9465129e26d4bad81752239490eb1c865f0c82243426184b304ee50fc9a28039207a3924826905308be00bc21d894f136a5d6c0ba905693232644b1c865f0c82243426184b304ee50fc9a2803924863c0476d8efb006610ec4a789b52eb605d4782524384b6243426184b3287e04dc13b9345007200ac07994092572498ca71970503120bb485992c12486085aa04d409236936e612d8db8a81303cc01580412c72197c320868b121a130c25084b3093a50fc09b8277007207b426982ab0876253c4a3894d12a226d44a988d7119256c4b3e805d0ce214b40ba969d270205c41b99409066e092c47f891505e21e843cd80b92ae6027485b5409a90a02dc28a809d21594e060ac819928123f2a0bac25b2e4627fc0b89381042e00740ba56398882096c01c8277004243f40f38711121a1274a93c07f25f64ccaa71d2b924c61454a42d6a9087150de1a69718a813527c2f85243803a59c26dcc9ff05ae0a4445f4d9589ca538a4b8c73f0e8a3c8a4abc2752e45203e25b95268edb11944ab97128c8720bc383443d808258e20f7c02d016e231c46881ef1175091618387b32bf20c1c17f834b0d9a1dcc18c8688813f09cc25c873f09a610b4230861512e213dc003800b12d2259c9db970912a6489490a87e7290a203c321809e847f37a409241f389a614bcb89884b12b226342e641258dfe46d405e80372986475205ed0dd024a3ac4020845f017a131413f806d00d6004c0f98159048a08fa171c4bb239d091622f901b2e0a473a11fd0ad1fee365425d8189288a42bc85884e503360854a0492ed2c6d07ce22f817102eb59c4b4e40bd806a414c95c80f3028e1454b829465031242cc4a692c111ae265c05e81592485049686e957b2346130c9a08eb12ebe123c24991d504fe01b409b815b2106406c008c04108be00d421680f305de504404e81f311a2235c4638011261a254c4a6823f048a0b8c0f18125286e59f421e8db906c205d4ae0851709f21db2bafd57b2346130c9a08eb10082117c01a842d23aa09fc036815b21065d7c21d894d11ae504480d575f826e468c80d81f380c203cc177809d118e07cc00852418a5a59f25aac585033204ba008c0112ead1bfe8a091b50c9600d45aa86d908823bac01b93412d7e468c13992410dfd536e216857129b65c4abaec2db009222fa9e5d32b288e4f2abadc8072ae5590626194d30afe056cb204b5596aa4372bacc34504955c760a58d079022169a5aad1b516aa4732100d325129a235c32584bd04e60802647c8112ded2d5680d8441090612f44c8810f01ee00cc4ad8513297a)) (q (ReplayFast.packedGroup 6 0x1d944e189a713b219cc3b587cc8c7708d431d81ea8d571aac0fd914680df05a403754af8cd60dac0518589295d5ad6192831704bd375e25d8dd6ad5320445f9569d82a201a2b4cd43b11da173aac2c09d0ae600acac25697813a04fc05c44d588b61352a30c38d24814c0e32587288a030a7498144ff8a0213fc099406f898a0a1403752e5934e270a4a1d5910ec92056446837b07f6250c40a5285a50a4eca93fc2250566016412851838696586240dd2e5230649fa40cc8190ed2206a387c6a10e1d51761f4946088071ae4a2e43ff841a57e2184c40306120ffa9cfc795273e5332920c3fb272253326a8ccf91aa2490467b568d8482440e12491468cc312ec3304cf9909233e25b8c4c122051bde25a8b7088f31bdc23c409f8356027a800c46d2001374e2168dd2ac9f12ecb5d5215897248524f4c75713d1489625c9224ac8712ecb9752e38eae4b8ab1cc7572d6d54ae25b952aac6f071cb6948e78056239a898c60f226154d613a95349b735a2c6dc561f878e587a394c4bb0e5148ee26d923aaae71894ab94d6d82c635b2a63c0a3298d0ba69a282e89a8f1e846a345db87a6176a836c4c520d95636236958cac4f004ca69555d89ca5a5aa59c3452ab9505625d941481cb0394a594da1991e3682704c7891c1135fe26f8d7e844312dc11045d189ae1742463c02b118d532625794c8ab6b1fdc2584d7388d25c4a001c60b0a1a12ec2b98d732ad6000c4c055858a22560ca5d8926ab0712dc303964eaae715e4aa648cd919a1702a1ec66d0a5a508642d943d09c65082ab4c4e70536553ca2b44c78e7e131aa6dc46929b5549e216970a90c7138cac243ed90c610141f6477d8caa1df2a91c43b130e168aa89c15f287d538e99a804705320854b72542d82be50b2a3ed335009651f2a70c089234552f699a829b2a25523e23889d0a9170a0c38454838e5e25e491f545387ee46c2a25c4a90e0950662849522a81b201c40891b0a81300cc0765283864e0a7a905c5130a1a41221b8c7f506e11d463a8927b25061d6c90347518ea248143a6920a8ea31d543a8927ea7974d64065538190921732901d08f240605fc7cd41218242086a95fcdc3054140cea7a9032a5170f6c1f381dca48749046a88d57a482355a67cccf91aa249049214cf990f222044398cf89aaf22346ab5241912621f4920524390f221c467a5241911235528ffd1ff24461454817512d85a20d44b8b5109ac4e0762882c4bb28951cae395823908c5440e417948ea1f70a64a0c50d182b2265a64cc6d9097e1d0464c50c78c4e5032839c5810b0612bc271885b2a621c24397882929c141b614288312a6141ae11a863b0d0d419e35794cca00f0d543d288ad0fb9401644496ce9f970bc4a8e824e9a8f0ce405982f499e333c47e58ced1102351a800c4b52d693f2e43f889719f533c6449889110f233c249bc32b2ad113f62bc943d09fa24da6e1c07f07ce01f22edc7ed06c517562ed85d5096136f6260882f2a6136e6270968c8a0b141407280aa9b4f1e9c3ee4da587be363e1ec88009ab7129403f4b77809613842294789991e0bac6e187891aee36cc6ad8d6308e22ddc6c393451b52363c6d88dbd013a0bbc09f851528a651925bbcc8f019e05444748b768f13323ca858d3685d700dc9a0815f0eee1e2417282eb0a42034a6cdc4c5269135de0b195b69ab700bc0198d5a9adf1b6c260952c9adb0b9c172827b081e0ef2683c2e705ca0b2464dcac506ea2b6a5e6c7030cd10ba63c3877705d20b9413b8039179a198c10f4c8f9b36024c6b14bcd84ee00e45e642038062080a5e6c25b2e592dd6177864b17992dc623694bc96df16147e54991850a4f3a4b8c0cd069a034a475c4c1291620d4383477d8cb6520a37bc4710ded11e63be846d08f23b8a3becedd08de3c2a37bc47d08f649aa342c1491a0d124e45c88b50fae217c19844638c721a1211fd2bd0bf64b12092d51d05e1004604f80111ced008630384f68023004401b94c3013e008423190e68043004401b94c3013e439c0928465002200dcb5f9341013e12e4010823f0dee124c408922504e6430a249d0fb0926431a37bd341047e12e439f842d135a26d4b6b896f2a561bdc9f69067092641b237bd0d10926441211fd1030926433a010c1250972119400880372d7e4d0404f842d08821c44a1f890d04ee055c24e90e10042190437b90fb20d600bc11f843a8def12e439f86d910221bdcb2190688043096c01090fd03ce549a2bec6071d0508feb6b8946824b437404fc011013e08fc01b94c31d76134c21681250af91bfe0ab943e8afb12e439f80372d7e15f430784f712d2259c4c196d71d5656d475b93ed1cb515f69a08eb4865f3bac76d42458cb615f211fceb1013f024c04f91b483df0d4c08a409f8126004401b94c3268200bc22f84d3085a11048ea91cf097a4f2c37f91d3287e096c0ab908300c215ccb859709128e255421d95b10c82027a091c0372d7d02f62ba88eb0245027e33693328023027c73b809f1ff6027c86c8011013e1df405e90c312e200b4232804108821c4425a944521ce4394262806b00da004c11f957b21ae091417781ee847f04dc6cd8d9d096a4384197851521c617dcba741ef898a01b409b8465008210b4220815b20d2018404e823f03de03e486f497184fe439a3bec09f1cee) (q (ReplayFast.packedGroup 6 0x1dc0268c07069a58d49a0820926961274040820b089b1134718808f1df5113604380951f9d082e7648fa301124862104d34b093a020410381430412424c7a180891cb908261048087012a3d1a104ce65011e3872103d189234602547a4411d893a12842f6410d869a013420e811d0ede0c0c60381cb03a258d40eb8d4b021a081c9a08d6b041253846c042078ede0c0c1038d5d1b2202546cb420782864d041048dd51af2021c6c2410d8bd61f1410540779a96013460380c7069a0f6c68e841d023a075c0e581d10f8a1dbc2f583032c6a043414f82a100ee081c1058209aace00246ef8ded0286364a103c17b0e5d04361a6804d07b610740e580d5853e529415040ab88aa3d3a03dc3db046e0472026cd4f093e11341a68207022a1014026822f125a1dbc34f825b0601013603d8ed71a9e3534103834d022a106c9ac84051356176c062810d0156128424f849d01aa11340268209280a19f43e287c127c6082e5c78dbe841326ac7da8d4b023a17b43e28b8f1c310136172966906021dbc08e804d04763d3a103c5db00f604340558d4f093e12741a6820b12122edc180820704120b5c68e8fe30f8a540c22a8486976f176c3d4876f1a9e127c484834d021a02ac105807b022a1014496811d046a1b3424540ab869a02fc0554385870a2eda6a7ced71a9d3f8e05f80c5059e0f6c33e4bd797ae2f842ae8bd89c33540c70c420784b6081cb6d89089f6b02fc062941b27563d3e36684869e6f269c3394ed7821a074406081712bbe3706261890c821b301c1a68c851a9e1284a5881310396043233ec34d023a24b484f82d681ab0354245807a81ab19f409b834d01aa50fcb3445b9893e12ac2dc467d8cfa04dc12d95df17d3031403340d58cfa0d34172950317d21b343d495f901aa4d640f288be97d32fa433ec137069a0b4ca4a9405080a01ec1a6943f060257e43b7848b023a1b3433e84829a9f50fc9a395de9a3301647584c77844a568260ec2252eb20d143c9959e8d3f370408e407b818e0d3460e87af18ee577c060869f00f52ed65da8bd7070a2ff234fcd150b7501ee60e87b3018e31dcaef80c10f521ebc3b7844d180e0b946a69495080a072c08e963500f6347c68c869f1a9311e4b6392609a3f4bb436a4d199a32347c78a80891fc5347e68f81431f6a022476b4d1f9cda02247a74d19a3464adc0a190b08d3f2fac34f8bf109ea4ada646cb9300e62f0263bcd49183b0d3468f830097df17248714be99a3a0b5a51aca351e6e46b251ac80b101249d234fcbe917e616545f546978d2e2fc45d28a350d324eac5f746978d2e29045d793ab0d3e307234bc6b10d2e28ac9d58bac98eb346463b8c750d361acc6464c1f983e353c5d68695175d353e357958e983f2ec46128699183d141e28388010f1535360eb94949a971f041ef811c9a930d3417e81129a3f4f0ca1f4d1d87b61f0c11c811c9a3331dc63a8d4f0d3e324268ac1d7022927360e89612889b0d3408a844d03a250fa351c9cd0d46347c3508d1c99131904b9d92f6990b030497f477390e232122edc34d022502ae1818775015511362ed844c8d4f1a9c3b98d490d5a352a3b9c69b0d2e3532353cd191a2a1a5468b46a38d461a9c6a7444d869a1a2c13295df069a0c043b995f92cd21a2c6448687085e562c226863b1211176eaef80c5069a59a4afc80bf05ca4c1c2ed93ab19115d3e60f869317614eae11a93aaa60f0c94a5b930708cf10bc345848708ce2bfc4e68b00a96f10bc345848508ce52dc57f573b8d521a8453e52f794fe2d1c3528b389913321c97b8d4d1912352aa57c34d05ca10bc0268908a75708ec4844c0787b24eac4d58c06a7575cec9e14c07ae9e0f6460393ab0cd5301e25384ab094252ba600c3d906d52e3e5c78c071802172c6094c078b92171c6034b8f97222e3c2e28b9a80f70124148807aae9f0d341ec83032e771dc41b5572fae5e482439f91fcae5f1d5c3a09264ac8f012403d444b88961502a62c71b28ed24de408814b0a2a2ff2105c20b2cd124b61a682e5066224dc117822b12130314b2345db845e53121b1c92b0bb50a361e782af051a0d8c4968908ad5b12e4b5649278056144449356998a5a5a62b1ec5710bee12ec28a9465128e25344a5963d264e25ac2ce86e92a5557862b895e0a7ff201c9ff572d8bc21cbab91c5152ad55c6e01c93e6ae3325e4a97532d897650223ecc7d9265a1e8c3825515841a460aa62c22b004d21963c886a10f991fde3fb8864854f08b4153532189ce4c82a04c141281141c6314882f0b753d260478e2682f7128ca8a417782ee41c40bd8f48a91b1dc43c093470a4d48ae2d983b3108508163ca94cd298a275a0ffc1ff291a20a432d870683ff1c24385865b0caa5cea002c205000a07fa881d22b22aa440c74f522bae3248ac1208f14ae33090c1238ec8a4e7192c32392728bb31764988570b8f0a1dfc2c551a1897a4c94b5c894d09324682b5cc0352d71536e26894daadab1dc4b85463d804a07ac3c2877f0c7a5b52b89c7850ee61482645c79300aa158c9c24c898d32322a643cc872e2632243478c8cae271aa434e8d489287250c3e64c878d5e1a543508c86ae171dfc33457058d7e4e8ab72c7172d7d5b4eb5f926b8e224bea380d29324d61c0477156cf8e3a5afe42787652d7727144fc56b78e36) (ReplayFast.packedGroup 6 0x1dc192841d03a2075c06385bb02fa107c43781cb180e082c63e8d2d189233343c783d102360e1c3f493b3231224bc49882bd13b227bc64f962f046a501417e420b82fa0d340268077064a107c437841d03a2072c60380c70b32082c6258cd507a2046c1c387e927664284498963513de0c0c3c68234841705f42cc834d009a01dc192841f10de10740e58c07018e1e3c105823b0d521a741c283872312092476a4385818e0d345688ccf19a21ecc9d58302847721bc2cc878f2c5a275c4c782350d4e334a11ac387102d082e6198c6907a2046c1c387e9250a205a0bec34d009a01dc192841f10de10740e881d7180e031c34b823b046a200c0be8bf517f62e9c3c7962d13ba27145fc82c709ea46243b38bb50dda50145fb417d869a013403b8325083a07440eb80c7046a200c2dd823b0d2e107c43781cb0356088c603820b070a165435188130b2a1edc2ae87cb13be27844ca862109ea05f41a28bae82fb170c27a8bdf172a57042e3817d18064e6c09690b8870b200c111834d1476303c6068ba9172e0b1c1a289d513ba46244d18903070a0944bac940500b207b46048beb2bbe4eac60586cd0cea110424446a39006082c43781ab0b2a1a8c409cc2517621a9e27a82c724311a8e2ae87cb1326187211ac23b0d2e0d340268077064a10740e881cb03ae107c60380c7046a309c44f8bf9184a2f7c5ca8c0d18521e4c2e4892c846b08ec34b834d009a01dc192841d03a2072c0eb841f065a301c06382350d4658649cb889f03ca031405f941b171a204c484807b177a2eec5df8bc50d4e2f22409ca31146e292451d86a714851a8e11180c7148e2f1c5fe8c2b1766304411b8233041624242ae82c72bbe07b4ad04235869a0c9420e81d10396075c20f80c70512591c351823517322ff46158bb3182201cc2ae82b31f4108d611a81d10396075c192832d272e227c9d594af146228dc5248a3b14862e34353c79312591a8e1a68325083a072c1449647083e21bc0e881d704461a8c44f87310d4e0aec7678fab01124882353c71d0e36308a351cc2b176630446108345056613d4b5b423b8d2e0d340268077064a107c437841d03a2072c0eb8223065a301c06387a92bf24ee4454830303da07942dd80c50fbe08ec0f3807b00921a9c3518813170e2f8c6178bb3184e30443f683cf056630125c3c731170e2fe45ca8c0d17462eba5c3c2bb170e306c646871d1f55204e5c48bbb07a2204a5c3c6ed0f2e0aeca628bdd1846302c3f483cf18091a9e367940500cd08ee0f2832d0476079a34bc68b0fbe2eb41a6804d00ee0c9420e81d10396075c0638b9b1a3a591c3538697272d1a9e35385bb17562e4c5cf8bb3170e2e9c2ca855d00e63f6a5d6c34d009a01dc192841d03a21ecc18186978d161f7c34b8c1f2db64eaa51eca3d004d2e4e3548c1917822e4c5fb8ba38b2a01cc5d14bab97f630ac5e28c3d176216545d1c2b31f452e6e5cd974f182d2e6e5cd8bab0d1e2eb25cdc69d0d5230525c8c71d2aa52e3e2ae9248971b170c2a18b8e90272ef45c48bbb17922f1c5e08bbf0f3a1fa42e488750b2a582c4fa898f10261bb45e14b8b8dda5aec3b1492d8aba21ec49646a38d861f7a105c7930f3230aa03bcc8500ee130c9a08c36821b0d14a9c4077841604341ee83c500ee352c60380c7069a2e443d7953b2c3207b4a498843108a21bc45588a90fc62e6c5d18b8b0d462e345de8bff17f62fe45d395ff044a0d1415a86af223e27da5d1cc13177e2fd46078c0d17521e4c38e8725172d2e6e1a69619007254eca8a8066972f1abcb1646a3972254ec1a696192926210c45488ab05ca043419493d7272e1a8c10583dd078a01dc6a58b9697172e2c5f28bd717c22f7c2e4885113ee2764387962b17b608445d14b97869a58643d7953b292621143f18781108621bc01c934700ce127408e94052a2a02045ec8b9702ee2e245cd8b95176e2e4c3508c058e3a13d4b5f4b97972e30f40dc8f5897b315742a392ef18092e46105810d07ba01dc6a5804d018e345421181d703a22e449ac8bd9185a30ac2ae8c10985b4d646a6855d0b2a2e5c6168c3d10ea17247f3966d25b92e4621181d103ae031c5c88bd997ea2ef45fe8bff10ea467415d8bf89723108c0e881d717224d646958c2b185e2f1c6088bd910f601cc96a966d1fbd34ae9ac8d2b1a9b304c5df8c0f10e2467415d8c0c9a571654968888710ea30b25c8cb9b17322e4443a859525a12f666088b990b9230ba1c2cbd9070a304268ac34d05ca043419493d7022930f65cb8073178930deaef89cd807201a2351c10d07ba301c1a686a3094227340984c31987a30c4045808f222d30c67e980971ed11a8e1a689cd0d452ede5db8c37057630c261ed0f51f4e023490e4bb785660b1c61e492d8f9627c485d46a7981e30243548ba88d47301c08683dd025a0054034469f8d461a9a283c4c50e09082e1a68d1504150bf617e85970b3234c217ecd2b0b3634ea0f3c2fd017e0314172890903ce12ac25695ef0a0d082e08683dd00ee0134603820b026e50dcaef803900d212742508081026217ae2f5867d125a3ca434f808f209924b67d9808f23451a7e794813f011e42b233ed189206204fc84b45eb890e17ac04791890296050c7fa45eb9e523cc40a08f44890f468c0a581431fed082e086813707ba))))) (q (q (q (ReplayFast.packedGroup 6 0x8341804bbd868210049c8886497771c6cb1892e50ec90ab61569622976f15a49c58bb0976b528c0414bb386725882080d549271204025d8c5690fa12ebe1a483a9083d2eb639782390e691dae83586870866009a28fc6db0e5d147628e851f1ae1194e93a927322c51946328876b0ca52eae14591c097532e3c9904ba7845a0f9a5d1cd3f1a8222246754b9f973e2dc2459c86d11652e7e12294fe973736346dc4b998f021dc43ff943085e702d41794b95862e0c6c0e4812703452e4eba680cc971f15ec253877c971b0d241a8821c971312b424f8285104a1c2a5c3c49f16e7006403549ef86764e7a40ec81d1052500a412c825106e500a4f6d6b527e1279e3d78302939f02742b9851528ca251c4a6930d11ae4c9c9ed49998fe24fd24c9c4bb0e161c2440186412a4526162f195a892db089415a975892cb08a439089ce92b71e44acb40c18182577a4acc3dd034d24c62b884d72a0d24be28a842b0b3e26044c2892512961b5ca289414925b21bcaf64927813a249a423d4d3002a211ca8d81330b7e0f8ca46836a921317cca0c45e18a0617842c548f186a208b412f48ef875e108246ecdc303451a06027868108a5205e30384b7221e13da409c4bd10225c1c28695808fd3083c365478789ce538a003c51301f200b44ad9485129a25440fa88d7119202e4003805c8e2b0104a22471389765c8a353c48b2ae91a8e3a7836726551a5e03f804705ae085412a44d980be136233ec2df07964c3c30e451b8a9a036c318862b0356163428d41cd87c6037c2ef81cd28be0a6c0d3467586aa1f6a310c3df247d0f9e1f396bc8c3b1e6c1c682f08bd71e9cb2845db838213c402b8998820b036c08245bb8f5257ea1b4c12706d116663d4834f0609165e4cf89188207036c27c80b30a6a237408143a7874e539a2a1c7f727321c2a248c16f2b6d0eae00a812e870b14bc24c8491092e11842fe8385131a173438a871f2b2653cc222438588c214bc248849712b225b438941f38bfe07ca1b2c0051b650bae3c48de683cf16b42904005800a079a174c6d909b62592002cdb706ca1e1c3bb86e71b5e323c174866905d635b41728d631b8e36a46d88d8708e2192c13982ef264a33044a78753011223ec6e48d7d000a08f487d4365991e36bc1748d6d1ac636a46d882fd84e6523a146c4592c7907ce23481f2849319b4263423b99f2490c67e42378f12381211ac04b09c25bba117c2271f9508ae48289e12c59082e3378b00841307b414341e78f1236da0f2c5e1247d0606399886682fb2004a014131893e1c2c334411b8fda0a3208cc3df10d1031e2728048818b1c049498b72817f07dc8a3404d809a0ea41d5834d17d2044a03dc17f0cc101de19696908093012403e404d869a013403b8325083a074403d8113045608bc06280bf0236009a03dc34d009a01dc192841d03a2072c1968c0702fa01ec9cb80c5017e031c9f393490232127c84f40c7864a10740e581d12c6a0c9419680c7046e4f5408dc49f268d031eb2382092682113203dc17d069a013403b8325083a07440e581d7180e031c2dd811b0f5257e49dc83032c6a01ec098964704121132098c1e5065a08dc0f3407b869a013403b8325083a07940e881d7018e16ec0e5832d180e079c03d8119ac6a082408c411b869a013403b8325083a07440eb80c70b7605f420f886f039606ac603820b023604c466e8ce3188631c42cb855d021a04644ea89df26ae2654083861d0c42170c0c0413182fa0d340268077064a10740e881cb180e166c0988c6f02320b1c66f41318f3205f42cd834d009a01dc192841f10de10740e881cb03ae06ac603813118d6157408c8c6d09ea0aec160862118c2316c4ca8d1d280a277c64387ca8263166c1a6804d00ee0c9420e81d10396075c603813102320b1c66d41198476046433e95671d92480490c808900123e8a098cc07009a0d3403b8325083e10740d581d70396166c098886f0aba04344ea89df26ae265408386210c3a170c911834d009a01dc192841d0396301c0c0c4f5011e33642a18b6b1fb504c64378c3f0aba04344ef89950c4213d4620411b84160d340268077064a10740e881d7018e16ec0be841f10de072c08d859b0f320e1c3f4823513da279c4f789d9125623bc09883030f6605340c08b8f186a58bc6274181809a46241a68077064a10740e58c39058e314a0a6c3d106c904c60d580ad0299046e170820b02fa0d340268077064a107c437841d0396075c0d58223026235146418b3118a21edc3c9834507a2046c2ed80c5017e4eac69e869d2c5a27544ee89a311e2247c48180dd1a72092418081ed2836093cbac8543010e170c0c042498eea1ecc2a08d3b088219d2098c17d0416165c1a6804d00ee0c9420f886f083a072c0d5813118ae30ec2ae810d13be265431084f518a904c60be820b0236301c026834d00ee0c9420e81cb03a2075c06385bb0b2e08ec09896351cd202548564131980e01341a68077064a10740e581d103ae031c2dd85972bbe04c49a290a5001217aa11dd097026304b40988015094201a2105c17d069a013403b8325083e21bc20e81d10396075c1118c07018e082c6978d3519ae313463f811b068a08ec1c18ca1280a34c4354962f13ba240c69984f5058e092c0f695df2c6a424a11dd189058e34ca105c34d009a) (ReplayFast.packedGroup 6 0x36064428a7e9abb19648de4d4186324d0a660c433085e2bb49d18a6e98435b6c58247db8bae14f23eccb410d422cd232ccc6f08c2357432c47c9895a10cc252842f18411966230868b1a821f246378433085e2cfc9d1868714fa0c8418c832504721f6c5568c890cb22bbc212841f104a342c0eb8a210566015476047c98fb23604660846118de1f246aec75b0eb247f269cc20f04c11f26230868b1a821f646c08ca70cda31bc59b8b4715de1f241a88d5d1bd634e26aec461095a127c252870b1692083c438966704c22d34192822d0301350625684a51a4e357269cc4ad094a10bc4128d2d225a30dc5a68d411559329e6538d39168d360634587db1b020d54577869914dd1f6634584ad093e1f646c24d878d1a1a4c53e4d858cb23306347868d168d19661f78c6f08c219646604d8186b21f6a660c68b08622d1c6688b390eb633543818dcd1b9e330232cc3ef0d16118421887c711261f2443e8cd1166e2d3438187c10fde519c6f586589afb1f046bcc7ef2805187619a861c9ae302cc8054c0998122a7a6b6c42f241219bc8fd4d638f4a199a6aec42f08661a0c6f28def1be619bc3a18b3e9a9f009400c93751a9b4ddc10b4d4b968221e45a24d418e424702652cca5168e2cfc69cc69d14f934d65568aaf110a2ac2699c4ad093e1c2c1678cd08fb712b424f936b0fb61e943824d31862a1ddc3ed4d2f89022c0a696c4ad093e10cc2528f4b0fde4e3a695cae3160a22245834d1d895a12ac1aa8da5084123be5a48ac507020e341cb8adb15de29041ec88ee99a333445a48b4711122bba68ac01f094a0b3c03f4d0b99fa2cbc5988885165934265238a41110a290a67eccfd169222445a74cfd9116221c5a34ce395fa2c1c4458b0299bf33545a6887d168d337655f88831595336e54c8a9310f22a5266accd51102224c5a84cd990f22aca66bccd7110222345a94cd7969a21dc5a44cd595ea21e45784cd380b62892668ccd115e622145784cd1912622345a74ccf91262cba477c35511dd33366668885111a290c0ea8af0999b291c5a781d511262bca660d4670fde19625fdc35117f5153e66085650a9e2c8a660cb050aa22bea0dad64f293606d4a1d4caf89561294af785f0994b1a2c2198caf14f61a943578b35194a2d02657c4330d2a1a643468a7f194a29e2653c6950d3229fa652c7a504f132861188688993f1ebc10e446188c24762646c49f003201ac03494c32bd12f4e5668a3317a60dfca8a8ab6990f0a1c0354c7d8f6a0c1a635cab707022b3262ac5af0186148a230c46121d6024c75f4c19893e006403583af00d1206e256849f0cba522a230d1c31832467424f8019085e47642308c5527ce061448694c3108646c48f38485022e2c1c57f8811103619248c34c55a3b2118424f9349003201a40a893e718fa30648ce8185236231ac0448c5498ff1ed42934c7d803e129460c919d00fa06341b28c7d1b96007c252807f052210cc21793350d12370c976933298fb31f460c8365233a127c2198c7f190b24343344c7f803e129403f8291266a01f40c68dc3085e1dbc3d292ed2d9931f660c919d18df0064a614c198356127c00c842f18fa499c94893e7269201a495e90571832058c85b91b118de313a63ec0951dd2025424f8c7d2692395a63ec0ad08c2025424f801927ce01a40a8816318aa46c2638c5c30a8931be22d92b288c310bc637925908c249ba637c45908da4a52636c0951dd131ae79f8fe7189e3d52634caf315920dd456f4c61a6b2034262bc7930f95315672b8e731e36313e09f8c4e98a7115ca044c51961e15a458b4c4f897600cc4e74569886210bc2b48551142e494c5854c4d8a96158c50c4bd394662b341c38af297a31d4c3a39234979f2f445e7888517a5312e1918315022531262b981412b05310e0c595569883132c94f4c3f9e3238c499a8ec8987b1d648ce4c3b897656ba61cc4bb2ded30de5d6934d0e5d30d62fb899298671f0c3df8c74985f12ecab89414985b22a433a4c2ba2de3bec95497492099309e3038cfe984b144c826447f9db611fc92d4c23984630946538879194916a62d485b32a35309643f8891195d308e6548cad10f6328a610c3250d0e25e260fc33f26da10025c9c0d1172657e260dcd09269a342a225c3bb182509e633382790cc50386070844a833f067cafe4c1982a244725d3c357174d305e3f787a3113620fa60ac3d505765b3a609c5b5288130461ee81c70839303e19d8864927702cc5d941af85e606bc49d4c0d868221949c88bc298171fd44224c09956222245574c07ad96094a4aed5a312b9301635c95d298070f741ed808097ff1e4cae84bfd81b20f2c48f4bb186861e443548bb0849f0d0c127951d1a8d2fee1ed82d108490ab63cd81f505e254741564bf98dde46b2478c2d111e12fde1aa87dc97d706e40398f608b2f0bc42cb92f297d31bb43b34be5911a0b141fd4be383a6043a186c54d01b60c325f0c1bd06112f7e3818e0c8ccb16d433243a7899a5ab2093c12707c60e9a1dbc3b72a292f76106825e97b75334b0e868b03da09825ecc3a306d12f5e15b83c908012f2610695cc978f0744a004bc586a20b4c20e4bc387920fea0d2c34907521072079c0fb01e606943e8492d86a65004212837312592f061ed83b1059e10725dfc30b061e10049c8962e8603)) (q (ReplayFast.packedGroup 6 0x402477c19f1832094c60b8355093e2a8c0e884610956006401188ef2bf2369c2db80d1146a2d245648b31144a2c644dbc4f5016640f2477cc1927720bcc12d8cde833f306424f801900d62fdc4db82cf155a345424f819f121a34b41aa95f92bfa23bc52f80731f5934b64db849f003201a45fb819f16920b4c53e84611a162d1c4388b4d07be527c98e954715b62884562838100aa3b4266fc02500320d54b9c419f84a6210c5fb89b7059e2ab468a8461093e006403494d32456067c5968a5f236a1864b0a4c9f804a00643d58c9e875b0eb49944c6f80aa15644ad4bf788c22fdc3a991b497ef094c8df4b8d895a12941ed973695231bb45484aa3893e006403449b79832108a3acca97152a221454942f398320bca37ac5df26e10bae2118461093e006403493e72752210c17542f384a6118437a8aa3170e0b3c1698433085e26dc1798683237a1d6459f4aa384a61d4421189b784a6118424f801900d64f9cadf8a3516911d666c38ca7166e1e9433a42f3895a10cc252842f0f921ccc17984208deb1bd43a6875324c11bd693d875924c51aae5408b0716761aac5644659966e1bd45a442fb8866009400c81170cc60bec10b425384a63572179c3190d0d0bae17582f3166621c459842f390f6221c5a942eb969e2d4443a8b2e84a7094c256849f05d61c1432d8bf705e519461aa84ad09564ee46c7841e85e70bac256849f0e16094c637828508c2342c24f8019275201a2175c49f003201ac129961718de094c1d88d4105d608f438195030cb21b9c23084ad093e10cc0128019094a10bc36682f30d12535c1ed9717175e0c541998353171a3d2c6698651167a2cdc4d0c8791671194621881fb0f3e19448b189a11316230c4eb82f5015a26dc55187ad0a51334e5628ac710f22b2a551cb17162a21e458d49b7816614443e88a2285e70bac11e87032a06094c1d889b718de12b424f843300321294011842f07be1fbc97e8baf083e0bcc18a83531e9651040688aa3056a2cdc5628a2119a62c52551c019004603445548a9b141a2a8c669c1fb1ae119766048a131936016c76c4253936e1974b7082ea849b094c185824c950f2a1c0fa81f71581326e5798461086210bc6688aef26e6222c4398aed15d22bd422187db15cd302657186c319a12eae66886c31605197632e89b798de462a412ccd3160d19ce1f293928cbb0b0c175431d8a962c72179c0250032197410e42eb99360bac3d187bf0ce612b424f8433003210c42528023262a4d649da831506b228244128f4b14d630242908a6d14e603441ba80b320710bae3398c9b136e357432c86e708c212b424f8433086210bc175831d25fa0fa438486cd2a5e1cdc1db85c305e60d0444a8893165a4c2c2eb8a5f1642037448e864d83ce2c52179c43116722d1c5a08add158e225c31a833506ea1e7c597864d1342230cb1980ad05e62c5c3d685ad0a510bce05680b305e6288c5f18a42863b1184339831d19bd0bae339831d08c2337c64d8d5d0dce10c43e087ef05d64e82339cc9b063a357423084ad093e10c453786731b522eac3e087ef0e1236cc9d04673863a29bc64d846115de19cc6e78cd48ce70c7464d8a6f076e2adc3818aeb0f3e2bbc4db86590dce1184219842f25fa0fa457693552a5e18d4388864d1336268c339830b062234b46e78af09a5b170c218889115d2175c573891d15ca079e3d681e699370c746ae84611a5a326c6684d2d863a11846ad8a6e936f0c7423089b714de34b46adca81111a29f2696c46118de0c744db8a6f1a5a1efc53487a314fa220415c8a831b9a35e2696ca6f14fe224c53e4c098f7e12b424f8433094a1fd47a597409757335457749b7863a357423089b717562a7c6968c9b181134b62308d2d15661f0425684a5104a0c7c9aa8aad0e66224c35f8aae9a5b22045564bab936e0c742308bab1ab6364c3df8d2c9b27335466f8aee9ab71b9c3e08db097570c746ae8c6f08c2007c2528dc719362eac0418d5b1b262d3c44a887d166234a45a94d9388c2364c44488771a522d426adc46115e62bc4438888715ea34a457449b7863a35746378461136e371c64d8c091ab62eaa64dc4ad093e1b143824bab9f122eac8c549b798de36d464d96b5136d326e6da846118de0c746e4918318de11846ea8ddf10360fcc8a68da5112e326a6d2c49f003201a49a481c91b4a40a26efcaef153e0aec8c54dd5a3ee375457782bb153d37566ea82b715593756230889305722abc6e7c359262937266e4919e9b972a7c1648aac9b93372400f84a501062bbc54f8a53057601cc7cd4dc987e6462a6dac49f00320a0c035481b87e60fd4876431d9aba31bc25684ab093e10c418e8351103636d420f8329063e0f7c1ec8801274258fcb5a4db590360a146da4dc7895a127c25287330d761c126dac4ad093e1c2a40dc31d06a23574637881b083e1b9c6da8db185d620926d4c4ad093e1b14384481b903631bc1a8832504bd36961778abe863b0c745418da508c229f443c961714fd0c7618e8da518de1f041ef841f1a5b36cc412431d9b4a3574230842f063a0c541aa882514fe29f443c8a831a5a120c36a4da588c22a04256849f14fa1c14442888b14fe401c53b4d819b2e36045404d9794fa0d445774d939112223c5974d91944622245094d5b803e356a6c2c097220d) (q (ReplayFast.packedGroup 6 0x7b408082530866009400c842f02421e949b986632ca21a2c5d58a21158a29f459f805b067e1e6c1174561a6ee194c23080cb0e9a05b49ac83b91036223c44681ed06c6163428ccac5165a2cdc3cf861d0b5e1f6c99c891b162a2c84581897509f2152428c43b9804a00646a6821e82db0d8c0658561077257e40b6859887731584329836301960404129846119a211842d983b90f5e4e1c32e4561820211842b08cd10ac2194c1b180cb08c216cc4bbc8271187333c5964827912e22545a3465d8cba2ccc43e8b2e8cbb22544418b508ac3158432e878381960d8c2d9865308c2373c3c147e1969a220c596478394fa225c53b474d8f7e0d8c2198431104e0c5498a465d8ac21e8c06583630b661974320865304a611843a687831b5620fc1dd8a868e9b1e8c3df84330862209ca018c170fea33740fd915d06ea2b544418ae08ac319743208653020211843f08ac90e9a1584355842f150207ec320843319ae2d2436782c525fa0b6c8a645618e9a2c1c3cf8653066a0d8c2c680cb08c210cc2188a310b5e2c6466b87db164a13e42a4851912ee230c9788a970ac259449b08a2515be0dd49d24a3188c221de5188b308e9b1d3499c8a808e9b194c19a825308c207ec8b2874d228e1af45a48b43058a1cf4950474d88c21d345a447e18cba194c1b180cb08c21f844468ac5071a07ec0b7915c8fc319743cb865308c2223c44683630b1a032c2178cd7158a2cb453e87db0b5e4ce45908b15160613e42a4851912ee230caa18a21248a363c927465d8ca60d8c065810104a611843f08cd1136e19723f0c4330b661f844af8b29112a2ce23f0c9b71652225c59b465d9676223459b46538202094c23084330ca6197433489b70f56334232ec10115d6194c1b180cb0202094c230842f15de19745798cd10dda49548b287e114de07ec0fb8ab714722a223f0c10108c235c499d465d886610c42d98ae910fe224457a8af10f82305c6d988268ca7032c01280190ca619743f083b90776087a32ec65d0fc304043298aeb15e6094c230842f15de334444588730dda2ba457a92550fb62b9c3f0935918111f8601280192c0d19761b180cb0202094c23085b315d22bbc43f889115ea305c578465386c6032c080825308c2194c32e85b30f5620fc57487ef0ea32bd443f8aee8cbb04041298461086610bc66893770f4a5944537865d0cc5194e065816f06c7032c3f081010ca60d8c57946538202094c230875110ee045c5758653100e46fa43bc46104a61d446c98d79146a040443b89b715d635c453781fb03ee353a6b8c6bf0d922bbc5768ae3111621cc2218ae915ea1f6c573487788c2200c43b4d4f95120ed455b475188c2200c0808cd108c2094c6bc8a3510060404577888b10e62ba457a87db15ce4d640808aef04a6009400c8c090ea209d46a7821e9813118401280191ae2302457186c9043935c601280191936110c10e86bf15d91f866b887e09b27459440391629b1f4ce435f8b0308862cfa6bcc42f24aa201c92847db886210bc3ed4d7188c2094c8df880723711f8606583630fc22e4a6aec43303ea07dc5648b3b1a5b1ecc3344b9388c221de0808cd0834f037c2ef81a68fc3032c43b8b8710361f8451cc3b52bf11f8640d8ac9066a34b41ac87dd0ac3094c4db8b3b0032008c3d38b190fc2289451c8b930166411432390430d9240fc2b08b068fc31e9c58c8359086210bc3f0925326721afc5928b0716861524221924e9a5b2b2412989b716761e7c2308431085e2a040fd916522c634b41ad85eb16321f849299161164a15242888b0705ea1af44898b491686356e4d1873d13b534b62188a391a2b1e9c2904a39944a00640118b19172635c24dbc433136d206e1298461086610c440d821326ee1e945648a810cc61b0c66b8b4926c20b1456f83752ca2209476882751d81206e012801900462cec9ac8ac9043a0d6451c8b311b4e4ce458c8b071036289406880b30ac240fa40dd339160e1e7c19a81ed08c210c421781d3248a096c35f92531692206c5a18b250b2e110c3aa91fa94731184518c897169126de3d2866890ef032c1b1c25310860eec5c340cb8202094c2308a33136e28e452180cb111e220c5238a490f461fbc41e40cb9472290c0659359145d032e51d8a39148626dc0808a3304a60064218802305da0cd468a8a05019621dc52388430f460dcc294883d2a9628dc3fa8a490f424e945188363122521de1768a39148626dc0808a3304a611842198431100621dc51a8a49078246fc9b088070f4e41040598a369a2b28e4521810114661184af98a47111a290251cc101146628e42304cdf836e58524dbc101146611844db8a431473224c52049b7820228cc23089b71476225c52049b7820228cc47795f3140a16b451b802300320334255849f086210bcb719359063628bc2a080b31472153481f48ef88c212ac24f80190862008c52385bf1112290c2f593590f4e067e06585268203067c08082f383aa2a8a0b0cb47169a21c45a4410182c204044778c1904a611844218a3516922cc443f8b5282c3067c0b28aa28203067c55181d1038e30640d582f30d16094c2308d0b108605842da939717ee26dc5978abf14362964587833b01b2158c08049b791222b1c51189b7162d2fde5968a5f14422d1c58a8ac501b20cec2ae81018166) (ReplayFast.packedGroup 6 0x15ae97e86d32525146e081819f08c2058422185eb07be02c43c78885160615ac155851b086610bc1a98d971442556c11282271a6a194e97e8b3e8ad71184442810302c2110c2f583df033e02c4211842506e60d4c1a48d9714422b14359856b26fe55243ac89d7075e245468480af815e2eca2f5cb51110a2d322a4c05500b22852221c4430242040c1aa87bf033e05840658433085e152468e8421063e0c941ef83d9171a500c9ac8acb15c21a243c687a50702166c99c85ea8c9f2a1c53c8a6b03fa299a2f5cb4d15062d1459e8acb0dda0cdc0fd85968a933064081444382060d540cf816108c2110c1ef851b98321082129c225044e2aaa081c0b108c2146c12980b10bd62adc3cd846115de040c57196db26721b0c34586bd14de2bac576833703f6089c37686352a2e1d24a3b41038162058457a87db15ce048457280cb086a152457593770f4a326c5379651066e284c02d81028bd74d6412945af886203242d7875088bb10d4572419f8162118422e819f0a372ba44458aee833f0584058845d15ea067c09087db15ca2b9c3cc8aa303a6284c2f5862526b22adc19c80b30a3517ae0e981210032008c630812115ca074c509854d0f3206ac2309359156e0ce418680b311be416448a880b27491176179845c8b33127c034453588621e9c294445d819611842178eeb0906338a221cb4d11162cca162ca6d00aa28420cfc461033e3342158c58d0a51067e23082f31a1505862308849033e06cc0b0417d895a12ac19483d902f9093e21889d2837710bc94941b390f221cc5a7419f819611840128019033e06cc090824f26b20ac456487a12662401c3458b3b086a06ec58342b188c206cc090824f0f3221cc0cf80cb004a006499890070d160ee458181bba6721af410e81ba849f2c644398b148377212425284ad0e5e032c23081bb16762d245648a8116860cdc0fd871713b645ec4d28513122a0bd20ddc849094a12b439787b910e61f945628b3714fa2cfc16f833703f618d411381bb2bde2c8427c88c51226266c17888090c9d06ee562833705be14243dc80190046034451080b31a8e093c809900f12262134078891e836706cc4398875165906ce5a4887f1661067e058846115e621cc57740b188c202c44248cd681b710bc24140b188c20fbc66880b116a611842198431085e067c9bb87a526e62a049b08b430b322d2419e82c5044e2b7c3dd86990fb6594417083c7164a289406d891f11fa094441286c32db5067e05880cb08c22cec2cc8b4902422c643ce8435160e5b6c99c868b0d7a2a049ac8b43067a0b141138ac90c6a07ec12595171ab623f2090c0190862008c2f587a71b4e06ec1a7819e816311842cc81b301620484158844308c222340658433085e335c58a8b3707721f6c97e879916062c8459f93390f7a13e46c3863514fa4d6456282df03f618744898919118a267c402864e8887118444683ef086610c421793770f4a4dccb288cd7162a29f45108b3f0fb64d843cc833d0f76089c5908adb09f2036c2a682e1078e0dec48f8313122625ec9d28535158a110c5d59374836702c40908461036611741588cd708c2223406584ad094a10bc694867d0ca64dcc399467d894a5b6c35e963a8ca70ee4581459b96122cf421a8b1a88bb166423041b388c2166405881b2856310c43d381bb11de14820d9c12108c2223421984311482335c5568a5f03761f6c1e48b1516421ef406e845d166e4ddc3d28a7d2ca24d8419e82250562288456d81b305c20dec5fe936488bb118444680cb086a2c0c99c8a7d26b20cf41128ac503f619f20ddc4310b5e3452069c3a3293d02c623083ef0162334409b8019004606ec2f5935901a506ee09b801900464f2a058c0b1024311841f78cd0816302c409b8461111a009400c86530a464d640dd81210d861b2459b821d162a2b1453e81fb0b364042090c1370ca6148c230888d019610bc58a8b030b36048482443b9966e10d458a41bb81624d6409b86530a460e4c0658461003210bcb6d81bb0772417481d880713224a8a1dcc45d08de411a0ddc39308c2223c57e8ab915f22c2492283352c421f6c50a891b15f606ec460830c8243117c72640b18dea4d64230888907de032c21783b90f062c5c0588d9102421ecc59c8435090634aa3c1c4310ea31ed429443b9826e12ac24f843107711bd609b846107de1bd43298cd08deb118444685230de91d3655f80b5161d1bd658a80b51589197611787508ca712ac24f84310b7e1e9c293459990ee22344478b2c83434cd40d045618cba4a7228cc4ab004604cc37a812e877331fc2df43638f5a10c429043058a96284caf78ae6824304dc24f834d297e578c18240cb8196040609b8aa28197048432983630196040423083b919a2224c44a85b316590ee6090865306c6032c23083b90b66209c59743b982422e4a129ccd108c105b621996588243048432983630196094c230816d0b66305c117c7e1112e2204599416d845e05b40f686530196040412984610866009400c842f26b20ee410e881b0f4a4dcc44686632ca22cfc5628a2114fa1a2c5d58227066a0e343cd805b1f9508be9ac84610ca608f43c18cd726ee05b40f683630b1a032c1dc881b111a223c28c41218ca611843a681210ac2335a090c65308c2032c3a6816d26b20ee440d888d06e6)))) (q (q (ReplayFast.packedGroup 6 0x6840fbc42f018a121453841a18032530c0fb81ed017e06840f68117093e006421780c5090a2bfc58186ed03f63c8c9638ab901261524899834d2692061417f41f783ee127c48641f7a28e068605f805b034212b424f81f7065e045c10d8ca50e150cbe59b86991669086e2198d628207040c65386af167d07de05f805b095a10cc00c84a5085e1a1c34182390e6a0b6c45194b72986045a0d0c4ad0866129421786930d4a322459f86870d0608e439a88a305b502fe54081a11676086c0fb80bf228e1a945a440bf83ee068459d80bf169e2a040fd87df159107de0d08b3b150210bc1978a9703ee120c1c1432f8436068459d80bf169e1efc54084ad095610cc218842f065e07ec56482e50f5257e49ac878b08220e7c16d880125fa4cca197c68b0436068459d80bf169e2a0415583830d7a2d0c113832f159257e49ac83b508220e7c4378a4715e62b7c0de83c726310cbe1558337055a23f447f89011346262c49e832e8707086c540842f160e01649b18e98865f1e7c155843308621af45a48b432c624bcc4ed8ab10e7a1c5c167846116a62bcc3ea936113962b7a156c68b04960934113805916861af4583421b817e2d3c01281a1003208743d4834f150207b410d96c904ea0ab43ee886f0d161efc21984310f161f8c1558b49065e2bcc16d83cf16a60e0c279841781b62c1a1e7c86f086610bc97e949f11422d0c56f8b31044e0f1c0e19318870710cc21783cd2d7e5b9438892fb16850cbe43782ab115a0b3c4518b3115622d4c27a83d52d9d0ab605f8b4f004a068400c87df0439068605f8b4f095a127c21987a5034209e40d6c70b0cc5068605f8b4f150210bc5a486c3160e01640a6c4f3065d02fe54082ab095a007c2528345017e053443781a100fe2ac41128b4905b60b5c3578411082e106ca028ac920ce277448189c504a249fc58396db0d721ccc5a1871b0eca02240498f6c8343053405f8a81068a1f1c1558433085e2d243578b87059e22c497e8b43044e06b44ee8903034209420d6ca8116921abc43783450f8e10cc21787cd0f1a5b4413c41a1950210bc02c8483160d053605f8a81068a1f1c15584330862007c2178461019602c40b0800515e62d4c3e083df035a0b3c97e8d0b169234cc54b8b430d5e089c156975911fa241449589e1079e59ac3d995470f164d8452385190fc62b7c1c1814d14c6073c2ef81a11a510f3e25684332daa04c499e878d0f622c943e8854b16310ab60f68d5c835b2ac40b08b53055a1fec56f83cf05c202c457983df10ce1dc44358a81044a118405f83450f6e1f1c15584331a162d2416b8d290bae1abc13c8a63164a01cc06e89231216240c38d927f16861ae458340bf95020d143db87c705562cec35480bf156208944c2846101620ab40b08af316a60f7c43587fb0b862b7c17083cf1a1634a42eb8a63164a01cc06e8c6f1242248c48e8a2511e6240c58c81832eb2315412781ad03f62f3a4c2ca81017e2ac41128b3b0d520d14155886f2c5e2774481975904a207b40fd80551592289416d841101822a8a05fca8116761aa43e382ab086610bc05f886f2c5e27744e289850446089c5a1868925fa1c445a488b10ec60b3c3778a96930b2cec54087c70d5202fc437962f13ba240c1a282ab086610bcbac825103ee016454b8b07059e22c497e8f4e817f2cec5408433004a006421780b102c22bcc5a982cf25fa1b3454b821b017d25f625793c88f4f052c3d3417d87be05f232ec5f30cb915a62ae856892f71d7c5e8496d8d5e25b24bac27d2be9246e25f93fe923322046ab4913828256123acc46d0eb123be1a38bfe91bf22ac91548c58f4630b2447c50313091a0626f868090ef0f7cb8f405b9006016a249d237092503b60a080ec817b018405e487589765092439c4b928d9042e0859726844315c4110484d894241ca413c0332909206e01a8b62900b12ecab547e1897244323d3c4bf1bb1125625f84948f3b12f44be4799894653223c1d73527dd000e09e800289fb188c27e4685897e1a123acc4b527751d4623a97488deb1efc94c46b1897e425233ec4bd2d3d000623680008ceb00b4a0845eb885a5c22156c01929860ab42f5805b150202c4579816116a60f7c5518c1903aa4c7451280551d6117ae02d8a81003e4cd415680b115e605845a98b4907be11843a98aa31832075498e8a2500aa5714745456b839e298a28dc49f0032110e167806a855b016c0588af316921184256849f166233f415682d1059e1c2c27a84430f4a146c36186748a372a0468c8b0688872a5c540802500322cec10d86ef03ee45c2156c46100b62cc467e84ad094a1ccc15a849f085e4dcc38282ad16910ad6219842f2e090ab602d84f5085e4dcc59d80cb15021a9415686bd1dd62c1a156c0cb004a00649ba92c7043a53d202dc0db00b5067e0fd8b3c820710cc217868b194e1a1c5a040af803e12941a9962480b7110c081819f02c202c40658461086610bc2f583df0a362c145a3867d084a0d441a98d8114461ac402d80af0ad62aba057c443020611840b085eb07be067c2128349158e0d4c51180b106a23604199842306e62d1c15a8225055a09443ac88ff2bd224540578a428cfb110c28d8103093e006433e8a7f0d670b4c035467d8a36040c2218461160a2d1c0cf805909e6306464694871e01) (ReplayFast.packedGroup 6 0x5b438282ab0032007c252806b05a60b3403f855107fe3b947e0808924c51546256849f0e0a12945a48b3b15e62ac4058886f0cb21ccc2a88b428cb302c44378433085e0ad434486c1169e1c4458387910ca70d042e5c4f312850ffe256849f02da1c1400c806b04f646b405782cd05a601a413c84a500b60ffc3998735056a1b0406988b90b960e341bd8ab5159e2b5c2d7843515a1172e2178aef15c613ccb5843ff815e006424f806b04f60b4c16684ad02da1c148d682d100b621bc252801f00fe09e412b82ab086610bc34483ff15de2bb457585518e362eec7f780891e490ffe2178433015e09e412b86890032127c035827b05a60b34256816d0e0a46b4168805b10de129400f807f00d20aac1e4838d06f60f0c45880d315b62b5c56e8ad90e362eec5de808d1fdd0f0e36483ff1572053456242d180b62a7c1c6837b15362a741ff83b484f312b424f816d0e0a47bc0b6849f04f22cdc48694f5237909e625284ad085e10cc05793a3170e0b34399801f00fe0b4c0b6827916762cd45758aa90e363fac0398a5b093e0064034827b06d2492c1bd8ad684f310bc21980af2746127c3768b4315621c6c93e890d29e906060c08a9715222a4a0c0c6590de61bbc59d416d815e12b424f8433094a10bc0b6886f0162016c0b08af316a60b4c16883df0e1606049d186630e661dc44334181895a129412d86bb2daa06020b6c0af085e0f0c4de8b4702da1b1c2218b0282db2d24155843302da0b4c166827915de2ab43d9855082db2d24256849f0e162a4c08b816d03da194c5624551958a0f241a09460878715440578433085e26f41e186bd04f21e34240842f08664e8c2e5929309e649822e5cb050b962c0235ec9bd095a127c217870b022e05b493d81ed25265b6c5838b0515162ae4329c3952bd90f0e05789bd0aa21184256849f0866096c35d86c7029a2c1c5828b010f1e172c3858a8b02621ec43d98af915720e548d689ef08220f0c05680b311722f8c50a45cb85560b4c1668ae315420d0438d87cd2b221d8a2a8c0af055610cc37389bd0aa2096c36386690f6605345838b0515721bcc19d94cd1516278416982cd26f62b8c2a7c54f15410536217935f02991546373842f022e083cb6d8701160e1bcc545454f871a2f0a28dc7112a89110e9af935c87af0d0c02a8311044a2a9c55781c1176d09d6219878d0f2e1e3c3348b38834329441c08a4e817f12b424f8019094a110c39a40af817e016c13a841b0a32068415580af02ee22b4452868b00b621bc21784830d2615240a68b05161252cc35e87e513aa088c18793af2c521e0a0bbc42f09061a4c2a4814d15fa28540e0851a815f02fc02d82750836104428c81a10d1621bc15584ab086610c4252842f2bde05dc3df88ad11461f542f38365015e1e2c3f186530a9e2ccc58e8a5907ae172cb0591a913ee24042a8805909062bf22a8c05b115a1044155824d03da57e455f8337072a09445478225059e2a9a2a7c54f0aa1194e06f89588aa3127c00c8a5f14ca13d460a84431499153e0dc8f5900e6153c27a91150b92171c593454f893e00642218aac8a371a4c27a8e8082ef57bc05f805b04ea106c28c82ab095612942178801115e0d943e080af0a3601644d5810f090617a4a868afd0a9e05dc52a451b84ea02fc02d81a1100222bc3e082ab06ca02bcaf7841b0a321a2c3298551165e13d428d8aaf17d626ac5304551855602fc0d0868b00b61464af78801115e194c13a87c106ca106c35e8223044a22fc06f851b149a2a9c55281b909ea1544888451b8a3609d2329c433085e2cb45908b470aa21e3c9c28225044e194c556480184ea200405f46bd868a1af2400c05b114a57bc20d84ab093e006425289ab021e17c499f862c8ff71c6c5a247df83da1b9c33447dd80aa28723e8c38d06f62ad213ac275034202fc02d842f08660b6c45892fd01b61b4a35ec251270652ca352c33d0d491aa602a8a1314460cf4a5989e126f60b14352c3c706f62f9213ac2ab06ca02fc02d81a105b61464345886f086610c43df87d50f161f8c13a88a10d4a036c3e8805915c62c2419e83cd0d521af40498b0108021c5cb0247d18f7e0d94219843100b61f543c587e30d1621bc0a68ae316120cf41e686bd1602089c38b82511fba213a35ec68b00b621bc219842f25f61adc3888aff1716213a354c433085e5b94b5f926b16010536217814c8d4b10bc2418693885e2c0c02c935c84eb02fc02d81a10faa0b6c28c868b10de0aac2198431085e22d497e936104ea2cfc5778b2d15b6089c0e183c726de01642ebc483160509d621980bf00b606843ea8431116a4d8428c82ab04ea13cc27a8afd15d22b54361833d078e20545944275886602fc02d81a10faa10c445a9361085e0b6c97e87bf05560d943c582dd04ea175c21980bf00b606843ea843126c22b3421782db25fa1f5c16e837307021a9455b42758f7e0aac1b284330862016c3ea878b0fae1a2c217869315aa070c13a8373071a2ad4352d405266509d602d886f0556468c184827d04ea24fcb6a89c517d22b5a349c7bf05560d94219843100b61f543c5842f06f6175e8d1827d04ea5b54999451994fa10bc2418a7126be05321e7c42f136e120c53c8a710dda56521dad49f11610e7e279848314e10e0e37692ca865f29ac1c68a6e8343)) (q (ReplayFast.packedGroup 6 0x6dc5de961f15521b1cb1c42afa72a157c058886f14c6294c52f8a5114ba2984279869506f61c6c52a8c0d24661b1c52d420b8392129400f807f212648847cf921b02fe0a2c52641a78f82068418f843308620f7c05888590f1621742af80af117209e40e487d5041648820d0c7c1015e12b421984a5085e069c02d886f0342229445182af0e221ccc42a82310d0e1a2c36086bb1b8e1f5442b87cb05762a9c5578aa115521594376870f2b221d823e5c05b10de10cc2188daf0eca487c3c589c30dda1e344ec8aff16522ce42b287ca90af08c4219842f0d0e1b043ea84a5003e01fc5818857168e2cb41188433085e1a1c3608b030aca1f5440a921690af10bc7e28fbb08be38b240ac0871d611f563ea8b2d09e22c0a3eac4f309ea2bf2180caad09e62a82157c1a700b6068445287d510da517c3b88301055e2ab427a8aa6855f157c252801f00fe02bc24f80190cde2cb41578857011a01cc52f881521a9215e7d285fd1f410abe02d84a5003e01fc04b82af011e3d64549841310cd0c062af805b094a007c03f80af060219bc596828b0ce50c065568a9d11fa0d441608a851832468c1c0830115351f560d3805b0342229442b87d5155a2a9c27a8aad06a202bc47e82c1150a306420e91a3093e0064034934902a25b0c6f08a9b07022a7247ec351015e127c00c842f241a47f460c841d23123b1422f806927ce4d240a89219205a313c84947d58abe016c252801f00fe02bc3378b2d0ce62cb405787d509e2036c5814867894a007c03f849f00322b6c7c3838100d24d24b618ac48fab129400f807f05173e34145918e8ce7127c00c87d524423f5c04580730ce6446a3eac49f003213c43ea8fab1f86025c7ac841300d24f9c0a893491f6e3f947a98c4f1e791f5624f8019011e023403990f90ce7205452f466f894a007c03f80af093e006415d85d916561c6c9108fab011a01cc87c881514b1176615d84f5231d157e219842f194106860e481a1015e157a2b4d1fd08b6485a2afd0d5231e129400f807f0a6b024c1dac08d1c490b4611882b78d821a1a13cc42f11721b2424041c99b960adc15d8aee8343069c1da80af094a007c03f805b231e189c29a8629093e0064034806b02a24d240e481630ce62f248c482d1034201cc9018f4304f23e8c6278f2e8a6b10bc29a43b5815e129400f807f034e016c8c784ad085e22e415a8733076a14d67ce80891d850ed602d88b9056a09d405784ad093e0ed40d687050a6909d613a8b3e8a6b14d43378d6d246a1d3cb624535893e0064217923127ce4d24b1c97250a6a2c542ca8b2c876b127c00c86c90aaa01a4035934908b2058c5e48ab915c60e348c4420b885e48348fe87d5243a4a4c240820a834f129400f807f015e2d2455882bb0abe02c457983c9034e0ed40588ab116920aec25684a51f3e01cc53185d911720ad4399856916851766217920d0c4e485c2ec886724350ed60d5886f085e13cc27a8b07166222842408b4f0d161b1c1da41a795e62d2415d80af19be298c0d38f5921de23ce0448e7890cf14bc59241a7837e070c51281a71661157e5588b490576129400f807f015e0d442af88a5166213d47cf807314c6219c45acc190839219e24f8019102b071c034455f86a22ac45a482bb094a02bc256849f08c210942af8b4f056a4ddc3998b430e0a25ec2b4c71b2441157e2308b490f8e342c0808ccc8aa731442a985630abe2cba2a9ca1b0ad2288a2a6c5531432153450b4553902a15342a98b0e902b2c742af8b0a8a8312ac21884a5085e14f42a080e90bd9200611695ac8f370cec7c0949c8f1f10c421780e90a891de65a885c5165d1c063cd878f158d1bbe34790048a9b15342a38a1a8353007c2528779035208b403f46bd893e00640348c19178d1a4639095528cb319640df81c115d1196650981c31435194e95f82a28aa347f4325921e87ff4834236920e876b0d04200893d13b21f343c78791167509e67cd84591f3d095e2ca844c82db2cec5758b39200a2b02058c0b100b62bca0b0c05b02c22d4a057c0af086610bc0b6868b2746095c13c83b50d1606ec169869518410ed613c8257085e10cc057816d0d164e8c0d692930d160b4c34696db15fd0b4eb6d8b0084f310bc21980af02da1a2c9d18b3f05a62d1c0d68b370d2209e20d6c4ad093e10cc10d87a5041e06b2169c42f086602bc0b6868b27462cfc34d8279adb62c0a13ac4f51655095e2178433015e05b434593a3095a127cb6d80c516062c0434a868d160a2bfc12b87a5059a06b212bcb0116061294256801f00fe1ccc2a88aa082db0aac057816d04f2096c12b83ff03020b4c16684a5003e01fc1da82750ca6196476d80db085e4d7c58146599d5a10bc0448fb908ca175a329c0cb10de12b425286ed15e62ac432c873316862eec38d8ee701123f0a13ac0cb10de12b424f8705094a2cec59b8aeb15521af43888733056a1b0413a8b390ca62bfa35ecb37086610bc3448b350aa31c6c7738fc3011249921dac4a5003e02bc0b683ff03020b3403f82d304f2095c12d82ab076a12b42528b4916762bcc558864b01621964437873316862eec38d8f8301123a921dac16d07fe060413c80af04b60b4c13d805b0aa21bb43258aef227a0e341bd83c3076a2b6a2a8c42f09063bac57f43ff815e09e412b84ad093e) (q (ReplayFast.packedGroup 6 0x9a415a83c10e5e228413c83be8783007c2528652877f016c450949f0faa18d2134c1ed00b610cc21788b125fa12041058268834f05b437380af093e006464381a111e2068411680af034e0d6412f41a7834e0c6c2b58131077e0684075805b11620fa445c822d015e007c252829f00fa177c1e0456b893e00642cb806a834f068411680af04bd04c60b681a702610d2e0128019003e008c51e86ed148108362198d2c826312b4219818104221ecc09841a78696068411680af17b905b62b580af01d612b424f816d0e0a069c106866f0342016c45883e90e1617642188dfb10aa4e8491c466f85ca0b9c3c48635855e468a2b5c4ad093e05b4142870a82db0834075805b034208b4057849f0032007c2b5816d06360c5c1ac834b116222e406a85df00d60f062cb83c102b2058c0d1416d834208b4057816d04bd165e24f8019074601a22b5c16d0acb02bc1438b86855f1f44635420d82da23c40d0416d893e05b41078b7282db03ac02d85970bb21594256849f0e0a07b40d0822d015e12941578b87041a05b415a835912f215ac14f416d80b610cc21788b125fa09a4105816c8bb31efc3e088b0855f10cc21792fb03da08b45c3820d054600242b5928124c60abc1ac8268855f1d2c1574597895a127c38281a1045a02bc1a885972cb600246f8856a8b2f0d44256849f0e0a068411680af094a349c9ce856b9c12007c252807d00124f34903872324c515960d080af0aca15a61ed86bc8acb0d5c256849f0e0a38240d0822d015e007c25285650f7e2e9c03e928326951596256849f0e0a3824075805b034208b4057801f11621f041f48ba701a905b60b6879700b621bc2b28aed15e22adc9798fbf181d15963cb8b5d0aca2d04563838d0b2d15963cb805b10de1f3480289dd1586267c979448183da060410682690dda05b21c1ce8b1e2e3c7c77281891ca50bce1058b3f0d1e2cda15bc433004a0064218821f2d3656e2134cb3f15de2d1c59b86ef1589082e3ec868d0d2a2ce20d6c72f054103ae06d842f086606840d692fd169203ac1648af305822a5c0578b07041630649dc420b885e03143f488f0835b06845a484a5095a06b4116872f0416053458341b381224402075c1ad1692068411680af095a129421780eb0e5e082c0d940eb815e2d2421780eb03672c1c2798569241903ae217843303424bf45a180af1b5e129425681ad1a4e1c445a4849f2db61a2c36386c90e0a2cec5a7879101d621bc1348af3114a2cc427a921f0aa2250c0c09151067606ca134c34110ca27544d19551061e2ef40df81b7144a2e9c53140eb87d2118468587db01d5082e219842f056d03ae116801f004602c45fd835103ae073c07541ad9692068405784ad093e10cc21792fb168606b438b8b5307d20a9c105870504d20abe004972f240d09a65a480af0e961d040049262841706845a4820b094a007c05781a1086610bc97d8b43169206b438b8b5307d20a9c03e87c11b5e2e9c5128269160e1b1c240426989e6015c76241ad834210cc21792fb16862d2405781ad034e2d3c34a826924661b1c58384f3244109a60d68b490342082e16082c9152e2bcc10788f0835b2d240d0822d015e06b416495ad15e506ce1068ac8835b0684219842f25f62d0c5a48b3b0d1a12b424f8705045a02bc9099209246a48cc0c0864b2d66456c56f820d1d9e2b2422f8b070d922d3c0d693fd16a506b60d983d30fda1c94a6641a1815e12b425281a10e6a157c0b0886f035a069c1058b4915622d0c59d8b5305761c743468bbb246613cc3648b06841712b424f81ad034e1c1425281a10e6a157c057820b039209a45a68b4515660bcc59e42698342129425687350abe06b40d3820b0392127c382816110de02bc3f28269055e2cfc59b82290e421a4431a9209246a27dc3228f36855f02bc25284ad03421cd42af81ad034e127c382820b039209a438e92350dda488427996390d922bfa134caad15562aa438b82ae841712b424f870502c2129439a80af115a082c1348aad154e2aac554871709ea0e0a134c4a5003e01fc057866f167e2cb4390867284172d3459985d9156506b60d08161094a12b439a855f003e01fc057849f116222bc0d68705041609a45a68b4515662cf415d82f38e360aba134c86f094a007c03f8269155a2aac55482f30e2e1bb47f79235011644d2134c7e504d22cfc59a82bb0e3a0abe376923484d308a4390869113ee269c1348b472aa22cda134c69113ee269c39082bb2c623eac59c80730d2a296c60a81cf011a43e2105c16110de1294256873516922ac45a18b3b16a60aec38b868d17763eac04680730ad643e20d6c4a5095a068439a855f003e01fc05788af04162d245588b43035a2d3a105c1a1115e21bc25284ad0e6a157c00f807f015e082c18f8325078a05f41ec83dd0f660abc1348b4d168a06b45a842698abe09a459f8a5d05761c74180c0731f5509a63f283510d2227d44fb89f9122a27641348301168e2b6c562838117b50c0615d92f8855f2ab45598aaf15562a6c38b95450d2a27c4a66420b86a20bcc45a41ad85761c6c34a92331f561b1c039922109e6023452a81cf21f1069e36281ac834306841ef80b1034e228442f885d10de0f9401184ab07d604d41e284a5003e01fc05781c904160abc54f8aad15622abc1808a4d153a) (ReplayFast.packedGroup 6 0x29b45258a2b141207342ef8b9507cd014e092842f01e6014c2418b0480a703cc0b480d30d1604940578433085e0d140b78461058a1c04b1689d513ba27849d7890326f6014c02a8251061e0894113811f01b622941eb8ec525fa09d206dc22302d2034c09280eb015e12b425280da823f10cc21788b1023e1ae497e8aa0823f2bb45618b3f071a2f9206dc0db0d721cbc1e0825281b70c3c111842f1612146c3c14053823e014c069868b015e04940b480f302de0b14380962d13c24dec4ea93af08c20d14075842f01b622942418b0316124f142b48aa081b71184219842f1162036c3698ab915c64bf42a7411f80a6034c34580af024a05a4079816f058a1c04b1689dd138a240c2308345016203ac5078a21142a07d435c8a0b143e089c128811f114a1aa4509838d0b2e462208fca1f144212b42528a270e5e1c5c90487650ec6022437380091f55014e069868b015e04940b480f302de0b14380962d13ba27144ef8461068a02c40f68433085210bc45c88af07be0e8c5078a211402285450d81f103f21ae427a8a1f23fa3b143b38943241a014c37386e90de24c9438887190e3619a4b6a8009128e1ec44368f9f1196254c45d8925142e170c021967d09f6047c3f385910aed0e8e05786bc858b03cc20b416f8d1621bc6688d0b00b605845648b0707be1f6c3ca86b9164a2d0c1138101144a01542ac93848203075c98940f380b20e8a058c16f016205a4069812501d602bc24f8019085e0ebc079806902c6462408081d503a622c415782c509062092080c49f003201a40b180eb117222bc0e883ce81e703ac09280d302d205bc1d780b1020221bc05780f2879f0b14540805514490b16057918901d60e04a4f82c4875f1a2c5358ac515922b1c02c94b31572277435c89031586089cbac40f38d1603cc53f8b4f00aa016419b870114462c1435c8b41021e089c056959a81e71a2caf694cd0f2a0cec1b989dd13ae240c48a95c9015a0ebc1578a2b1bfa282407980f921e10ebe345805500b25d64113810f142a1ae450f40b181a61a2c09280eb015e118402d80b102c2342c5408ac9169e0f7c02a8a2503ae24b21d1c0af085e238a0c0c4591d8905be0578ea882d303ac05784ad093e009400c8705043a06041438aa3015e03ac0c0812501a61b3433686d508ae009400c821d095a127c3828433003e129421783af016222c445c92fd0be601fc0b7816902b20ab41d19091211e426c7a192d726490e8e8c990152c86462a156d14d20ea4554b2190088303009400c821d095a127c382818081a7127c00c806901a603ac0578125296e0f3c9028025003208748a384ad093e1c14918864b14f22ce459d8b37296627849bd864f0ad60ab457591890d4a0e8c56b456b815e049407580d3296e009400c821d228e12b424f87050c9e0ebc143456581d62a041638b48879f03ac2b2432f858e0aec53440d381d6159406942fb94560b1c52040d3893e006403480eb01a60bec0578daf075e02c42ec8b8901a6127caf2811685f712b424f870b05f50abe1978a808207329c53d8b3f0d5e2d02069c0af2312049407584ad093e10cc00c84a5085e01a4035820b0f6215ac15780d3079e30dc34185490d7a0c9408191968a9303ac05796db03ee31d42a48eca879f03ac05784ab093e10bc45285b7018a12140fb910315f22bf42ca8b06855f02bc1058771231207b41e740d39162034c1578c688207040c6538a7a8ad7118405893a91a150f3e09280eb085e5b6c0fb80c5160a2c0c5838ab90d5e40141c08ae318022b3a105c433079d0496219820b0f4a04941e7c667268a198a092c0af024a0dcc10587a50f7e10cc218856b1b5e1e2c1e7849f003201a407586c302da05345388b0715720e041c68acf15c60f644568bc70faa1524762456b81d61594361816d029a0b1c5384565885e5b6c0fb80c5058e2c0a1e7c651016106060c0864f22b10d2e13481fb158a1bb456442ad96762b041c68aea8437086c1348055144a1bb4510426995021bb453e421b8fba29e2105c0eb004a006410e84ad093e1c1409283730ac906b60988fd5010e3c02098c08f012a38d2092c0eb026259ac0924131826204920d3c4ad0032007c2528023085e2eb43b5872e8343068453e82c315dd068616382c914dd0496256849f024a1c1410d84ad093e1c1436187bf01d602bc0b6814d14e20b1c6d78b892311049607580af085e26dc0928485018a07dc35581a1160504964db80eb015e10bc092848302da05341e781a195fe2ae416381fb0dda4562092c0eb15022d245648b3b058e0cdc3cf81fb024a0ab2098c0eb015e127c0988a8116920b1caf29188826303ac0128019043a1e9421981310506198a098c05b01d6009400c821d03da1a2c36186b7026205b40a68a7115c62ae458082c7067a1874113951e82db1a4c53e4131893e22b43ea95e5234503ae05784ad094a068411680eb00b605b409881a703da09a41ed8b87041e0d2c10582b5114606b21a5c01f06961bb45628397070229042b58ada8697007c560839707020d2c56b856b97b20352105c05b10de10cc217856b0dda2ce456095ed0d164e8c105456b886610bc5628b472bda1a2c240d3a305e50efe5498395158909e6345869b1a5d09a6075805b034e04c40b681a1045a02bc256849f0032129403595e5041e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c20f842507660e741d88133039a08b49ce80d52a0206340d481190012069c39786bb0e1107360298b8d06a2107c1d884a5095a349c219842f0e6a1ccc3f7823127461aec15b825e823721bc02988770236073440081f10a1221bc08d81cd0f8e157c029887706a212ac24f801900d201ac60c82eb275257a40e88c11076e1c0caa681ab2692154c1798bf7057647fa0f8ccd91559046e24f80190d66046a0e5c1a50ff62d320d2c71d0e422cfa08dc80100a606941d8839d06e6157c43b81b1168e2d045a88aaf15ba2a5438b8229023506c6b0b8052834b157c029887706a2007c2529717083e01fc1ee9617168e2d045a88aaf14c21c5c15d8300823f014c230889f115622a40d8868b039629f45418a7714fe13d42ae8c5713be265408f81ab0c3e05b60b685c91495047e0298461115606c40e58a77115229fc2ae868b14fa13d444f8a83095a129408f872f14f61c5c958411f88c222ac53b88a914fe157462b89dd138a29f427a889f150610cc217811f05561d94388871d25f629a208fc46114fa22ac53b84f5113e2a0c219842f023e4bec534832f0e3a488208fc461115629dc4548a7f0aba315c4ee89c514fa13d444f8509095a006425280230e222e3439a87650582299c5e081a506a6047c50480d1038202cc80141cb80a61184455889f095a12941a881cd03e21f0c118855f0d822e3439a87d5116a0d442848019003e129414f807d28ae072c0e389731bce16e46c541f188c207341a880531152127c00c81f9082601ac0f8825f050e0cb4190881c83e310bc0f84205903a0a1a0fcc05308c20734454849f003210bc0358c1913da07c610784830d95073624f80190d6506c60298461115622a444f849f003206c4208841b080e07345e2806a839b10bc21981a70d0629f45418a77020629ec38b84f5259106c60298461115622a444f81b1083210240fb842f0866069c3418461094a073423381f103f208145a68b2d168e2cfc59b855d18ae27544d18965155a0a9c1169457001237ba102c205243a27a49634205a5c658e491841f98642099a0f8c0530dce07c411b881c83e30cb49a28260839b073402941b1885e10cc029889f034e1a0c45481b108ce07363d5820a8363014c00f84a51862370c0d88009106210741a881f6836348146c2926083030d14113869d045609420b7c1b31db5058604a816082db170c2e2878f14e9058604b8e7c81d7117c0c040b1885e02c2060c0891f0902c602c88e2815f0ed473c405ba1e6024c764405380a610c402d87b50a424d04293405b82de02c402d80eb015e12b424f801f094a10bc241816d029a2c1c57c8ae302fa1c2c060807d093e0064034828517b246241bd8ace8183014c256849f0e0a1c2c10980eb085e120c0b6814d003205840348285018257e450a8563160905f6903921f1d9a00240448fa882df1b9c02980eb085e120c0b6814d160e1bb43798aff01e62a2a0b0c0af00b63e8490b80891d8d04965a3854b164103ce109820c81b72b940de8a3681a7285c0df8ae48163306402d80eb085e034c0588a7d01e6175a069c0530692016c17280eb015e10cc217841d064e0c940be8b8d009a1ecc3d486890d9a1522058c053015e2e1c058816107be2eba058c40900a60d24a0280eb00a602c41a480db00b602bc24f801900d21af49a495f703aa0bfc2dd830301a607b4a5b85530f1a05a427a812482d32cbc63b8aa6824b487c10d8ec48163127c00c8069016201aa06dc4ad093e1c14a02870a816302bc029834907b610740ea8bc72e2e016c24f8433085e4d242dd88af01624bf42a440d3895a127c382805b01d602bc53c8a7704d213d490f405b80a603ac05784ad093e007c25281a10aca0d240698a7d05820cbc53383db075250140d2870514f2016c1348a6d235a0e1c17d963700fa06b2069c0eb0342127c00c82bd058e0acc5498aad07b601a42b280eb034202bc029834907521074255849f003e1294afb963703aa2c5403e85b704ae2cb2058c49f00a60d241d49405015e0f6c20e80eb0032007c03493492c6e16ecb9e80d480b7127c00c969d0cd5014e07580af095a007c25280530342159408f805b06e60e5c1c082fb01a60b1c15983bf15b602c455640d381d6014c2b2811f00b60e5c17d8381072a0dcc0d080af095a007c2528a7d14ce29b419780b187b202c202dc0eb00a6047c2b2805b10de034c345812501b653344eb898f122a0684057843313de57b405681ed183205a4163832f0ad2282449d8a7302de46b41a5942914f105be02d886f095a127c21886e70e0a196c158881882d303ac02981a1015e034c3458565024a036c60c805b10de047caf681ed299a275c48a8433086229f4159824103f62ab459b8569144235a46b5893b162a1ec4334878b0dce1f8c102411f94d60b1c56240db94fe0b1c5a340b1a93e2f6403e80d5175a0a8a029c0b103da05a4069868b024a03ac0578053150229f45358a7f0e02221419d87cd13ba277c4e288c101b6047c1b98397070228ac53683d9178e28240b781b106d2292a0b7c43302de1d9c37386692daa1ec41b68a732a6e292a0b7c42f073d047e0578c192311036e069868b01d604940298a7f14fa2a044428a6b06761c043e689e126f6016c0578daf0bb222c445c82af14de49041848bc313960f2c0de81bf14d2) (ReplayFast.packedGroup 6 0x6ac01d810d10de227c4548a27159604045a888e513c25842086c053021a04660e881d50862585c2a981118f5a16d4290410d88c2014c01d83b3021a224427a96171bfe2c5c5a887ad1af9043658a8b4d0fde304a080cb1b14ca289c3d680cd01b20ce49bc40cd886216d4294403b80a6127c01d93972692033206bc1b917dd033608c803b00a62a8ca9d80cd02ed00ee00c8599019a00ec08c8053093e0064080811b10de227c4548169158a2cb45a68b4705be0cdc05987b9021a28844f0835303a201ac5e08aad044a0f5449480d70221046e2308101019a00ec08c8019158a2cb408d8a2100aa07040598e491c7618349f38e4c8237014c1d9835303a251cc21083df0235040602980cd0076046405681690201046e657811a82d310cc43788a9158a2cb45a387a10aba1e6c0f680bf03f605a459b41018032008c28480d103a20d4c02983b308420c9c080411b87be0f6c19284a5003e01f4066803b086610bc5568a5f171a2d3459681b90d1206948978bea82030064011850903de0342066c03b00a622ac065842f1dd6175a05fcac503ea2a4a01dc0532c2e00ea026c0531156075464688de8077046c3458119058e014c05f88ab019600140c0803b009a2b1c07080cd1445038602a8d472a3a0932066c11900a602fc455811b0d160b1c0658005030200ec0268ac7066e03340eb8c1926390336219842f064a0f141ed8b8d07ba0f7c557868914c208940e580732ce6092a026c03b02320b1c02980bf1156032c00285090866007c252842f0f5e35f40668327064a0f6c6e18b8d07ba0134557868914c2288c0e5807300aa38da066d397115600640119547075a075c066403b80a6046405f82c71156032c002811b0d1606042308509068a1e4c43c8101033e1ebc9cb961b069235f40708c1d2b4207c4111822707b6352caa383ad0f8600ea0cfc8ab15960f7ca97930b2ab2170c0cf410180a602fc455846110f2046416380cb000a046c3458181034e1eac0808019093e09ac03541018d1622ac11e810107be21dca97955905ee170c0d4854b189a2a341a981d7076210820d4c7932a923074ad089d5154a0c449ab8532820311840708a992a9230744eb810103e1069e455846110f21e4c0658005030235f40709549183a069c4eb81f11532040648a83db059e351c0808a2681c3158c07041a79afa21e421984312b4227cc113837d1a962b843e187f50f1506064558461086607b4b0d81a703021eac3348d7d0e06334c0fa8cda834f07b42198ac703f607d459c8a9502d31eac5e6411b82320b1c02980bf1156032c0028461047a2314081811b03da586c0b487ab03022b1c0fd8b38830307b4b0d88ab08c20d1443c818107be54bc98595590b86067c0fd8a5b16f22c7a0cfca4f16f22af20c0c19f19a505a60f684331afa199c66981fb13422cf208dc053023208f416380bf1156032c00288c50206118408d8168820710cc2188103296e1f0c0e687ab26cd05a602988ab019623140028461093e451c64f8d7d16a2069c0e68d4b0e2e2434919411b858e08f4357879310f2451c64f8d7d039a352c1138c8b2b420386513854b2bde2c9a05fc119058e014c1b281b102361abc1a2879301c205a45cb89dd120602fc0e68181180e5d6402c822705a506060298119058e0d940d8811b01c202fc0e681690f2610cc0f6961b2cbe0b1c0d48181166a07ec56141a980b25b6c57f81fb157102fe08c811b0f26014c1638365036203840b48b9713ba27143578433017e13d43b386e7035207b44af81b100a6046408d86af058e0d9407081690f262e5c4ee89c5017e13d43b386e7047a06a40f690ab08ae586c1a289430db21c442ae8461100610cc00f84a5085e1b3454392fb0d1209ac03f82232d724e14b978fbb0836021488041a9858e1abc3c9834509ea250c3888b9713ba240c11e842f2eb2088c2418782817f046408d879300a60b1c1b281b101c205a45cb89dd138a240c4ea93af068a1abc11e8433166602fc0d481f9041a2cac113871704961f7c3b1420d886610c421787c3180a4bec3c587d5154e1f8c60a41f9895a1294388872f0eca1ae43ea41a9886610c421795030d9a1e2c3f187f517222b5455383d32c524bea05fc11902361e4c02982c706ca06c40708169172e275c48a89dd120611841a2823d0a1210cc217882d0f561ebc59486cd157e07ec6a382f512da286c3a68aa714760f6c97d80bf178d05a643c8891166503863c986af047a1424218889f10ee35f423080cb0f561ebc64f889116522afc21a81fb15fa451c36682f702d2154c2a580e11639046e0d88119058e0d9411e8053093e006400f8b2f09ea046c44f88771afa1eac3d78c9f296e2ce456381fb228e454417b9335155e0b5c7bc83b100e629840349473038e05da08dc1b1165e13d408c82c706ca08f4029843308622d4443f846102361f0c0e6868b0352047c99186d4839b10cc21781a70d0506a608c82c706ca06c45978b5110fe1184029823d09ea046c3e1843308621a2c35c8b39023e1e2c41587af193e2b1c0fd916d22be14348b5411f886610bc3f187f5182a2b7455783d32da5046e5a8836500a612b424f8433094a1cbc0818b410e2e488470792c9103a1b343d58c848233127c00c811f10de146408d86b3171a0d440658053095a12ac24f801f094a)) (q (ReplayFast.packedGroup 6 0x207442d83211b5e0f040e44045820e170c01d816d00a6006424f806b00d20eec0618af5019a2bc43f78bdf15d61f0455b8ae910861994422886f10b62b940c08777293a2bbc4ea89dd13be13d44d19357138a265430f861b0cb206e42c9858f14a6179457384f92a7e14c4022811101562b8c21a925a81572bbc5758af10d421d9c5298a03003e129422b92b109a617ac4aa84490cda58c454f8ba70155044601d81a1174e0722083c431085e14f401d816d0032127c035805300d20eec0618af50fde2f7c57580cd15e204444218aef0d422ba427a88450eee1994572886f0f822adc57381d113aa27744ef9357138a23040fc81070e22294c3b281a103922e9c32c830d1425044601d816d156e014c00c849f00d601a41dd80c315ea0334578833b0fde2f7c5758ae90dce2bbc27a811b08c21a8443281f113ba0c7c4e2886d0e221d82066c7ef0f46516a061c03b02da2ba402984ab094a212406681b108c220a42a085e70222030a066c849007605b40cf8acd156e2ba40298019093e01ac03483bb09561294421886f02ee27dc4ec85410bce04440e88771018700ec57480530032127c0348aef09ea079c06680c32692196488a41e780762ba411192aa83a3014c421886f0076199442282230f46527457841778fda0f4c42495ff10a205dc529419f80762ba40298019093e01ac03483bb003e12943fa81270e6e01f45298a9f037201cc7ac815106dd05b60b6819f157d06a619a837513960bc41558208833f067c2308237066a014c00c849f00d601a41dd8b2d059206a456a83c706ea46b48d1874f24822cbc3d1889b108a083459941a9833e118411b80530032127c0358069077600ec3fa81e727f1067e0298019093e01ac03483bb10de210c0808b2d29860b246d7416d80a6006424f806b00d20eec0b6886f1106225444b8b4d2e862d1a0b6c1c300a6006424f806b00d20eec2308237033e1fbc44d8665108a06a419a81e704160f1c1ba83fd234624f427a89d9168e05b40e8420b80a6006424f806b00d20eec23082370fde21143c68bdf0cca226c0e181ef15ba2b6c5688ad7030213d4a9c86a1177a277c4a183c9132a1c4454e861f0b8651720f3c0530032127c0358069077600ec1f291788353014c0f383cb078e293c0938ab4833f070c029822f04561dc43f187f5038209441258b5d0352082c4ea89e1275e4dec1fe819f06ea2b2c42895ff0b861714527878f1579067e57088510b8617242e2819f14a1092e1268053045e094411587f503821f8c0e1803b095a1294129824b0556068415a822d0e5e0f02125c3350382070c219842f04ae10041ba893915b62b849d7824b109d094e5628a0f04360b24b00424d80a608bc128822b0fea07043f181c304ae09345078a9b04360cfc9d88bd6849b070419a8375049a4ec4129425780a6006424f806b00d20eec8d2425395b62b845c88a9c8437086c56242518a820d8c2a6420b8f9e52743e987910d16082c560424d87fa2f5c54d8375153908ae2308237045508c611683c083532b1c0d48adc845f118411b8231045d08de0298019093e01ac03483bb0dce530c0f88daf0f12341c8d1423180a6127c00c806908c2070c03583bb007610cc21787710fc61fd40e088b7046e0cd411881ef15b62b842008939275e2e444278a9d04971c4438b92fb15b108de0e18ac515960b2410989fb26f6100419e8a6b0786109a118c1c3066a0dd41fe91a3127213d49d78b4d217615042e28b20845f1184115c0530032127c0358069077600ec9fc41a9866a2d441ba954112724ebc85d95ff0b861de40d48a60841b1f8c106422787160c22111cae70a8e2b9210dcacb042710cc2178b91109e2a6c388871725f62b0a106c3751396468c8d689390e7e580a0fcc431085e21b4a94832714a615140838ae6820300ec02981b10202046a0f8c03b00a648dc40e41ef8076014c0e482c90e6e2b6a0f3c0530f561e8c3d78ac1158e2b141648bbc83af2b1c1c48a9483a3154c0e8416d818605b40e8d49d0f9e072e3c98aba83830f341e38ae081930324066410d879a27544f093af26f6214420082c30219046e4bb811b15d106c632e822f15d106a63c78b22834f0afc1648a92834b1c4438b92fb15d9067e3c78ad282ef170c3c7811082d31f1c01d817702d106062a9816d98a257bc0b6417791222254577416d8aba0c720b4c03b11862ba208dcaf111222bba08cc7bf0f821582088cae70b8a2bd2086c16d150504063d18d7c8077127c00c803b00d1036602980d78862079a026c4310c9900ee026810101ae036402983b300762c3c2da8c8d1085040606b8053007610c44558111161d035e0298431022200ec06b8a170382036458a84f521b9035e2f980d900a60ecc01d953b01862aec0868b1b01ae21bc4548b1518a22c5c27a949d023227549d7810081af2c6c2f984ab094a51cc2f680d714ad043644f959c8187030c0864119909217cc25584a514ae17b40dc85c9222904060938ad12176170c2e2878f1615036602983b30076127c00c81d503a2071c08c934927ce05440868b0f142e04049cb8abb0672295c06c8b0f0956129442485ed0b9246a408d886f0bb62c5427a925f256a42bc627904e8237118443f8b14821b1eb406641018076014c08082e52bee1ebc6be8b1a8203014c08c81c703a2) (q (ReplayFast.packedGroup 6 0x2b143ca94cd13aa275c4f093af122a4dec05a80c305ce0c8456d86890fda58a2061c053008a2b1444e87c3015621bc256843308621294410881d0f161eac59b92f1152606a456d81ef0e6e1cd42af80f2816b02ac0228053113a2d341e6886f00761f8c3fa884f15b61c444e5855f034102c60298045113a073434580ab169a0f343e1834110de00ec2198431085e0b943d7878b0fc61fd440f8adb016227544f093af26f6213c056871125f60722058c7cd0f264cdc58a40ad87f610041bc81bf148254ec510405981560114029889d10de02b406180b50162036c06f8059159629ac1e680ff158258bc5de89d5037a06dc9d78a2f149e086c09387ed156903fe35c814d157101663e180df01b602ac1a0805310de10cc2188795299a27849bd89cb01fe1eac35c8365103a1e2c33487f503da2b3c5368059180d03fe06f80b1093e006403580db015621bca6689e126f6272c3ca8341008a014c44e8433085e03cc97d87370e2207045368ad7128610040fd8093180d03ce0128019043a1f0c029803b086610c416d8daf1042081206fc0b101b61f0c055804500a6227443784ad086610c4252855f0d821aec388873506ca208406f834101e61e54a66894313ae13cc48a8aff25e22a2a06fc0ab068221bc0298737059a462406f80f395822ae43c885ca81bf0d043ca8375128613cc56740db859202aa058c0ab00a600ec05880d383420edc0d340b1808a014c44e80ab0f861ebc219843105ca1e2c3fa81c1068221bc05889d513c24ebc9bd84010f861ebc219843105ca1e2c3fa81c10fc610bc0de81bf036e034ca9d8a271722213c9358a0c81a71f8c5248a0514522e441a680df0fe628b2066c5af049e2812064c03b00a6036ca9d80d28163014c3e187af086610c4172878b103e2074055834110de00ec43287cd0f264cdc58886b90d7619a40798af914e627fc05840b5815a02ac1a0804500a622744378b4505920f3405a8ac30192100449e89d90f9a1e4c06b8b12818702b40558341008a014c44e886f039a2d1416483cd016a2b0c3d780c313c24dec20080c9837a06fc51f953b143d030e437843310ca1f3459a87930cc62c4c4178362816b0d04a66924113c20e2c1ba937b147e2b642008127036e2972056c04500a6227434586ad039a0b4a055c04500a6229c01d8aef15e202ac34586950d5e3302055c03b10de014c0228aef113a2bd405588a715e203342198431015a1e2c3fa8acd019227dc4ec881f0186315c4778304815b00ec0228053113a2bd44538af115de21bc3d687ab0f5e2b945758ab7181e27544ee89a3275e267c0648acd015a2bb4b188a9f0e6e2a240fe9304815b21bc01d804500a6229c5788aef0f5e2adc3d58aeb181e275c48a87ad15ca03fc53781fb1a8e572450980ad016a2f8c51940ff80a6011444e803b10de2bbc57a88a715e21ebc55b87ab15d6303c4ea93af01922b34256849f003212942af87350e6e01aa066c2e505ce2adc566833b0f2a03244fb89d9172e1f343458695198103263f683d3086610bc5c8884f034a2a7a055c03b008a014c44e8af515de12b425287c31a4e2bb438b8df30156385c70a803b00a61434061c36315c902ae01d804500a6227457a8aef0f862bb438b87c515ce12942568d27114e2bc42d68ae50a963852022c053008a0324230881f1056030c01d80ab15d210cc00c843115de48dc27a878b1bce0014155800927ce360c0458da0819321bc06580c3015600ec57781011c121d5400240c38156011401d8053095a127c21984a50dce20ec417882308c2032c0b4811915e23d2c69882e7000a1e240d091a326ee1b246d48aeb15c62f4c225845c815702ac43780cb01860fdc00281008187030c0558101008a014c2da84ab2a9a3682061c0ab10de00ec02980c901863684ba3811a81870404055c04500a610cc21884611056207c06180ab0f1503260de81c31475030e0228053106600641b28d0723464f9c64740ab807648dc23040458076014c24f801900d201ac1dd804505ca1ebca9d80c9076e35f432c8251019a11840618237181607040558b33144e2c6c541833f058601542008c1f127a02b44ec85bb2a722d42055c0c3008a0b9402987af1afa006424f806b00d20eec0668461046e302c0e080f32a76094401d8659076e02ac50d8a7715aa2ca4161805501fe2efc4ad40ab80a6006424f806b00d20eec02287af019a11840618237108a1f8c1728d7d18160704079953b04a200ec32c83b70192041419f80ab021a2b445888a73176203fa082ca1114120b0c19e840112724ebcaff90bb140e170c2e2878f143102ae0298019093e01ac03483bb008a1ebc0668461018608dc42287e305ca35f460581c12a76094401d8659076e0cfc0869539020a0b0c02a80ff183e02ac56e410580a6011417287af1afa127c00c80692a76094401d865900d60edc1dd8a7f0b7629f49a484f5222103fe19f8431085e0b0c02a8401183e24f449c80ad11c24ebc4f385bb020a42ec18d8c711645030e0668053008a0b943d78d7d093e0064034953b04a200ec32c806b076e03241dd8ae9033e284c5728a6f15ea030c56640cd808a0b9408040c3868605dc4fb89d911c254e407f8af1015702b42dd404580a6006424f806b00d20eec01d816d01862bd43e080cd020e0114a61811b08c2) (ReplayFast.packedGroup 6 0x73458186991601009602c804d0196011401d80530166009455b8aeb00e60484af98ae5142610d45719339034202b45374073807601640128ab705be02cc57580ab009a032c230804500a612b42528cd515e21fbc98587b7067602c45298ae5086a2b8c3ed8ae701ba24742a585c32a924e6443489d5078a0fa43e48979123e2a7c360822514dd009605980ab00b201340658461008a014c44982c9000a02d49858d7d01621e343d18b17158e2ce4530843505be0cd40db83cb160a1f6c59187bd01ba02f405f8b4101922abc1f4802500e607f454a8737059a2b741ba81af23120eec5214025845a009400c821f059a007c06a4073818601ca064c2290e364e32061c49f00320b34035407380a60114985804d019600146be87a314c2129400f807d1ee643140398aaf07d254bc31296fe817f10cc21782d0817b02ac02684611126014c0228059016602d498580cb059200146be87a314c22ce456384a5003e01f401d8433085e327c53f81fb228e1b3497e8aaf05b601cc7b940b58592013423088810196011401d805319aa2cf456581212be62c6c2cd8a27267202b454140b38156016402680cb08c2011401d8053095a10cc00c8431094a008c21787ab016a00146be8cd50f7e0484af9937326ee1e2c068872f0fea02f44408acb1636289c5418ae10166038402a837503da07d47208e432daa09f454c40bd8032008c0688af5156e2b945098aed14de02cc38b80551ca902d602987ab007610cc0d082c905822a241078bcc815700ec5778053008a013423080ab168e21f45a6930b14be0f2c0db87ef00b22b1419a80b1162a1f6c590812501ba2474aa485c313c24dc4434937b15b60fa41ba81c907f102c606c804481570164562804d0196011401d8053024257cc58a8a2101562cdc1dc8b032672068453e80ad83f60382055c053008a57cc510804d02422c543d187bf00b22b14065803b086610c49bb81a114fa0014070878b03da02fc38196d480b3013423080450076014c17287af1afa01645778b4d10fa5b745a3405980a61ebc1728d7d009a1184022803b2dba3352026c053008a229c02c80b50f5e035c06982e5015602c41a084a5095a2274336872f10de10cc21480190862030c1e6804d07f610041b981bd037e033406487930f9a27544ee93af138a02b438b884f10a6250c3b187e30fda1fac27684ef0f1602f4373884529a63662056c401015a037a06bc66d08661a2c65384670422199a026c939275e24f44ec80ab079a02c41a0805900a6011443787cd0ed21e4c42787170099034e05a80ab00a600ec06940c3816a02ac0588341008a014c44e886f169a0b2406180d713c24dec20081bd037e2924a9d8a2681af02c402c804500a622745a6869501560d0443787cd0f26035c58d40c380a602ac022889d093e00641e581c114ca049c03440b581620164055804500a6227443780b5169a2b2c34a82c9299a27849bd89cb15c2030c1e58a65024e29240de8226818753344f0937b13962b841a0924108020e2c0db8a49024e299205ac053008a02d401d81a105561294256889d00b219b43978231039102d605583cd01620d0402c805310de02d406180db13ee27ec4ec937b299a100434a80df81be2b6a06dc0ab079a02c41a0805900a621bc21780db15b6037c200893d13b209e4a6640df837a06dc520812714bd036e05880ab079a0d0402c886f093e006438b869510a653342e189e126f610040d58069008a014c2d9862c818702ac058834100b20114029889d10de2b1455a86950186086c3b487cd13c24dec20081bd036e28bc0938a4e81870d044fb89fb13b24dec3e684010f2606f40df8abb145e315450740b581560f3405880590cda011402988a710de1fb40618ac5016a084a061c34108660dd44e59241127a1a2c23389170f56199c0f6961c816b0d044fb89fb13b24dec4e583fb08022b141bc81bf0d2a28bc50787cd18aa072a058c05901560114029889d114e21bc5a38b5105921c5c1e680b1158e02d456e87ed2c0a272a05ac0ab008a014c45380b1158e0cd444e8b51079a01645a3871705921294256866d0e5e21bc219843105ce1fd406183a50e6e2abc11480b50f161eac2338b39177658c44d4937b121e1004046828e81871fd41738ac7066a0f3443784ad093e10cc21881d7152a0fec49e8939122e4ebc978884f16721da43d582f10f1607b46ee8de312ea19a2058c04500a622744538b5100b22d1c38b80ab059221bc219843105ca1ebc0588add0fea0e843c580b586520daa058c3cd0fda213c4fd937b01b60cf419f8a7f14460edca9d8a9514860ddc5f0405981560114029889d114e21bc219842f00b22d1c5a88b4105920f340e6868b01861f8c3fa811f15ba13cc05a8b05158e1b0453f833d0162036e1fd840106f206fc521953b1445030e0228053114e01645a087c3086610c40618ac705ca1ebc3c540c3808a014c453805916821f0c0558b47059222745a8886f086610c417680b515ba0b9c410881d0f161eac59c80c30e6e075c5fc8a94818701640228053114e1eac59c80ab168e0b245a0889d16a200ec25684a50e6a2abc2af871d193e0b6c53f81fb22b502d61e68433085e272c3f680b192724ebcb07884f24d62aba02cc0ab008a014c44e886f086610bc02c8b3f169a07341e6868b0162)))) (q (q (ReplayFast.packedGroup 6 0x113471980e182960382076ce1b012a3cba01dc25308821b6c37382c709ce349c6bb81d10f1203240769189007607c423282b5a0fa464c627918a83e339747648ec1015a313a01dcd770db613140d084e71a4e1b9c3c480c90ade3904818803b2052119401782b481db1b6c2738d270dce1e240648d77012a0b440768e9f1cb23a549b18c4f1d2d03b604a84e70db6349c14d954f0dce1e24a2b80c91aee00c40f88e5f1da23b5408380ed0c1a10648d841f180621b6c2738d270dce1e240648095040a13140d0856f05a63984734845902961454a328805129a17dc99381f11cd50b4e04a8eb51d5a116462742d18db6139c69386e70f12032426281a10ade38e47218e4d1c7a39140a18459006a03ac72541d184a60b1c6bb81d12346406c75891b508be420c164cc4f239d074669b81d081db12dc22c80ec858f3e34162cf850587025471142c184a63e3215ec5091009094e22086db0dce094c3c4808d011202fc15e84c504ae4d2413f94c311d2542ca2795310052081409b81510c82196c40181ef1d5a0afe22c843b057e39ac7278f13139e46a215fc94d264e251c98680ff1cd238a472642bd84a60aee04782b981123aa215ac0eb205d094e36d82b50572022c155821904fa0d94262806f2b6e513ca988253026e056432d865503620aec0bc825f2202021476d42bba226021477d42b99aee0ad615a82b7a1ba0214758408ba31e022c86e42b5898a1b6c9a482b1055609fc474950b06ca513ca98813702a21eac8da81ef2036473c0bc825e8567021c76d42b19d62021c8c742afae0e511c6b942a789ce349ca3c427982f64e84a27427589820c1c3da88350b7d02a63c084ff01523dfa134c4a70c421cd2133c19313c9098628585171339097e28a9531289e200c3208c2e84af058c47442539c9202148014251a36a420c627901a849f599c1264189a3a2473c8da90dd0312406a126d70b0b161dd4333418183020162125c0a3004d09263998979053d06d6a32894d264e235c4a3930d0a2a00cc0c481b51fa2067c7a341b7836e468a118c23104923bfa0dbc1b72e2243ba124c2311d8a090c74d412d833e21a40cb8501003604b211bc26d228108c6b46921d048e4542117c515023108ae0ed8ba703bd06960d28bb483cf13040f34227896e17dcab242238ae65c820f6c6df03d9087e09e85730d61087699794f88437027409f80ba84270a64108c0d528f1083e2969380841b4f9c00a84c32af6082e2bf943484130544a1f4205896e12d476f41fda7ce004c99a8f4083f73e2495391ba83f3183c05f41f7989e384ca0441f5a8ca3fca0b5c62502d507c626286db09ce0684693856f02f616049d094550a0d07be271817b0362210433b94d482f7138c0bd41ed8b0604820bdc5830dc604820b5c4e30af24f8426181270dc605ac28e817a83cf1b6ca3441d7ac4e4cd20e8c6db0192139c69341cd9c36004472041b7836e46741fa918883973c3c0088e2e8393130c2bc84e50241070e14c80d4838320449f941bd8f761ef422241bb9c6a004479241b189c605340d841b9898a09fc069947c836f0fc4a2941b189c6349c98d8120835f052449a90368353052409e8e5e834f0184a784005800a2662071c00501c50696002974a83430014990419f800a525a0c0c0050ba905de0028d6e82db00143be4169800a56ea0a6c0050fe1049e002952c824b001498b4121800a12c2013c005004d047e898912a823714343758020823355c421b4111902209cc8d084f50df1043670f808f1cf1041e22c9642820b52ec05d41038a2a167a080c7ff06dd03fe2b885f70b45008625b802081d71434303880481c315c42fb8712817f02fc73b40d984ba5b7a05fc0eb01fe038486d80d9017e43a499a80130202130c9a0957b29a601ac034906904d604dc86b802d0972119486c8ffb2c9a192c177809d129a2da446b80b780aa02da080c0ff01c2436c06c80bf21d20404135827b08ca436487090d72c9a20444a396b912a61b5ca68866d27f5040607f90db01b2038405f90e908ca323c06984850dce07b408b90d921ca192c3a78d1681ff038405f90e9191e430c6ce80cc81c303643738095001243b206cc0891eb2038406c9335002603cea6190e681d702247ac40c9800a1b6c262932109ce35bc0648b8f0cee141ca3597190a3d038606c80df817e43a206dcb9906d5036604a90d481af43dc9a290c481ab1f0cab740d3a66a004c273878700d6128c69340d18b8e558a066c2770532139c34b40cb8af25442064c0050db6139c2608ba928e9030e40884b90dfa1234b9540bf8022436a05ec141139d02d60048fa4816747fc05992010a2640c2059c50d0a2240a2058c46d09ed02b607583fe81573504b2d4073800a0fa4ba54059800a48fcada886880a7012ca3884e10512092422a404da59e417c82d4045ab863a2a01dcff52312050c8184025a2da4034b219076804741bc8d1401f85722f0a00cc43f136219f2002c03b00b22bbc0298025008a01645a380730d16013406584610076006400f8023085e21f45a68d7d062a0c84002876b055606840d38d3908cd01ce3458433085e1ddc3d584810205016602280250d16013406584610076014c219842f0eb633540028d7d02061eac9d18466808b0094345804d0196014c3d196db1a624eb46be81bb03ee) (ReplayFast.packedGroup 6 0x398c30680c52c863b62178c0931aee02fa175c6e70f12010c0d782e7acaa004c0d842c3846a19fcb4988370f1506c626286db09c604841429531106e06c433f972d0e710a763738789008606bc1428279098a1b6c27181210ade41b40378095012602246bb95b7026e11e416181b9233a43cc876829d1ff90b0e7b28f6f1ebe3cac14ec60d007509e626286db09c604842c08d2704f106be02186e70f1200946bb82c3035e02fc0dc829c8587010cadb8159050a41b426286db2922092414fc24f0e11092626f86db0cf2520a086c4c52922137c83682850db6513ca989483106e19e433f866680871b9c3c48025021a09240d78205008638ac0478ec2835f13140d7829f1dde38ac77884b700be023c04685710bee3b0c05f827f11d24d2476c8137125e391a14fc4c50db600b404a80891f8e3e747e488e904fe15c42fb8fb9026e11c44c94205898a1b6c271812102f609fc6938204853b024cb554249821a009475786e70f1206e4086802504920254049921123f6462484880bf015a366c627902a841f178c353404f898a524426f86db27ba19e41698979009e0a7a0f4c4c52922161c2c484df0db619e46939483274207a42834125811e0b0a086c12d041e0492057c0af012e04320f4c82903d251ea096c4c52922137c0258b6b111e5bc4aba41298292052c71d4017898a52442c385892d16137c36d93dd0cf24e8414e95190a0e147c1b58129025a1314a4881290db61c0c4148016840b081416840438112010a172d18905de3cba16fc4c51b3600dc02584df05362dac15a863d01c50b4e26f86790a3e11543fc85e085a31c249c79692859300dc0ab93ce858b052c01d4249812a024c06790d4848b0c1c1ae41e989be19fc31f81e90491005e26f8d2728f619fc00b863e825304a45b5420f898a524426f86e70f121b6c155827f1a4e1c24b4987ab029a210410288e9058a01ac0098245098a01ac0148013026e1b9c3c484df0db6349c102870929225a4c3d588030ade1c44a3d81510c6e083c61f808d1d09083e26f845308ae1b6c16382c91326260477089610996083a164c4b70b460b1e30796ea858b1b9c3c488e9026e137c36d8d27098a09fca489693029a1c243d58841040a06e42b7802d0112024c162815129f209343638c46858b3d7c7b28f6708e230d2122c58b049a140cb7440ff896e03fa0b4c6db1a4e13040908169048a079a107c4df0a3e083c22a42c18a5a173215fc0251d5d0aee04980be856b237403e426589760992153c63b08a90a960a4803505de441428a810484db023c7c840eb88da03aa132d415130e040a12fc515185d094e3ae8c3c8417050c2b9850d102d06be26584cf1f910096012820b2e2a06bc15583650371090e20582d88417009422080bf012e024c75486e70f1206e40d7c025035e0adc7c641af888202fc04681ae8117022c7c640e7852e101416c405b8bf215c401d4025a68a009201dc51500662012012cd7701ce009401d844104c6031424280cf1b36016c8d18231236a090c10590768487406c09f82c902ca2e92105d1a321623fdc32482ef18e65224632405b80b6025475580951b363a44103c09504da38fc7568eb905de081a02dd13b2312366c067820b04d650bc02d420ba31240548cb918b1d520bbc25a82471035081e12184b51035039e012827f01cd009601281251f1a0094158812585760b12021c0951f0900966cd803b0882121406282ab06ca131412b827f11d2542ca27953102a2599c10387ab10820c1c333841b29f21e1416c942b05260994abc8205277e14ac2f98043234646d40128c2b20360bbc65d404384fe1314a988803289e19044748151026e530c014950b04ae010c0448124840b1b6c271884d0241010e13f84c5289e599c12b95310f56542c42094f908360b64149826506b20c6cabc86670f0a200c32088e902a204dca618029040a388c021820b057e3b8a105d50b040a09fc20d82d905261314a279531100619044748151026e530c01482570882010c2a282bf04163b842978edc8417343468786950d42306a103c76f0ef5010e27186db0836189c431885b03ba0a2428f81730cda233402141f19e5a07bea048f4083a313040d0c1550415016e15a901480774d1401d82ab06ca06e402d82530882068405f81af8126388a0d0c03b05560d940dc82c080b700ec155836504a61b6c15384c504ae09fca6188e92692542ca27870b005204dc0a886410cb6200c0f7805b054a04967c88f89096e10ec4a6932701fe3d348d48c4f1e7103266278e1a80b738b48d18fbb1e663d1c22f82c88077094c220803b019256dcb2a806f050a124409b81590026049405f809700b6024c3078e411cba041c76041258db613143848641024a40b490c909323fa15cc12f412583a2139c03e81731d620244834900322261ca488040c98076110406480bf012e5c02064d18f0db600ec26280c9024a53648d1825303a2139cb2081a11a4e08dc2c4858703e235d47408e9b1c923bf477d8edb27420fc417784bb0a0e200c0d740c9a34600ec2628253040e36bc7cf909321de374406481a1027648642b791fd29ca3b12103c03b247907c604890dc83a33d840488e2c8077366c12986db0076131406781511aee04940348207002a00a41058f8d0aaa0a9407681d11f4603847d241d1812a)) (q (ReplayFast.packedGroup 6 0x866262886f002e09fc2a188e902a24d2412b950b268a086412691a904a23adc23880891fc2571c79c4251896a3c8496d9063217a11c405e424d898a21bc00b827f0a8623a409b93492a16180412687471096093e3158d42849b18041268e371fca093c79e424d899609fc262805f01123c6472a823b8ae2079a10cc23b043247043a3884b1a8632b40ea82dd19ee573466183890499092609b860104a21d1c4258d43195a075467b824907223552128d17f1d4a404c127c47100b5086677080891f79010e437883b0432059c13e840f2d2a1fdc9ac8042849b3b440448fac849332b416e8cf70712460c66142378c5605ea117c22f046e092490e404f99e2013c12688951106354a126c04f19e233dc43d8cf284931d24964423fa57617e4961423b8c1a180493842378e861d6c910422f8ebe094c3a39232844708bc090420f893a512a0c0d6f50301040e25d8102841b12bc134420782a208320e0c4bf038102c625a80b0823711b408d40bd806602f20e3c4b5038d06de03081b6840b12fc1114077864201da0f4c58129590536371814c814f160405341e7897624ba0f2c03516d1071e23b86a2800f11d400341b98e7e0e9a0dbc42b10e906d625c941c8367017c1744077865601da053c0a70a71046625d8118804b00940d981b526d24452012c025047e44720dac6050bf2444a0d9c6192262180489141af88f259e423f8d48802f4d1400b4189a10e477c8108c4f237505de0bb8ccb19720e1c65f4181a93e5824335417b974605ec6a2889319dd05ee446888b110a33b20bbcbf317aa0e045e54169992e1dcc640414d8b06218208fc7c52cfd04360e382dc81af0a5c0c983ec809f33c49a78d3f10fa33aa021ccf90476354448c888519f5009e3018e84804b59dc08f4017808600948e284c50db6137ca48801702ee15ec02780270cf2147c4bc817b02d1009e00b849100863ac40218017009e06c426294910db6005c94b81010086468c027823104c6009c6de810d18b6035c1bc837f070e317462c961b18bd043611b918e81af2e740b281b708463172013c043236a36dc021810d035e1314a4886db002e4a5c08080432346013c1188263004e122c06b4027802e1b6c94b8043009e08c4131848b00961a04ade9575174a07ac2828063004d04369a0801681af5a2c26f84c50db656f46338f4b070e31ea027c2ab06ca035a00bc4c52922137c02186db021a19e428f8979002e01bc142906d289e09240f281810cb609e42c0844f0a4a312c6ff86c30141005e086814d098a524400b82d30096013a00bc4df0db619e44bc84c5292216142c3801702f70c8c1908d7e829b1314a4884df021a19e428f87f90db6349c155827f289e54c41b281e905a104360218eb1029a010c086817b1aee022a0bdc14d03120a14262949100861b6c6db829f2d160a14262949102f61604161414d8366012c0c4804323461314a4884df0db601f40da81b908ae55d42f18503049e162c0a68506837309448e741b589be012c03e84c52922083c16f4189831206ce021810d03630ac47c64189898a5244021810d019e1614a6c8189035e06cc8fe41af88ee474a086c2ab06ca06bc173810c835f0aac1b284c509be09fca98814d289e5244102824d05560d944748043037209fc0a882c9056e010c2628fd31f763f3c7998f6108ee06d20cfd50b0575010e021819f057d010e0128043033e06bc04a819f004a46320d7d50b017e024c757419f808605dc3738789098a1b6c26f94910af6067c1248d2702da079a0cfc19f1d22010c0cf86e70f12035c04a913a833f010c2488043033e1b9c3c480d71d723aa40d7846f1d5906be9a082071d55067e0218491005a1b9c3c4804301ae02540499341232e091c23e81af231619240cf41af84d650bc86a419fa31212d45b482ef202904b604e813f261a529a06bc4c52922137c0bb86db04fe54c46938dbd1e9619fca414043804a010c09680d705e23a6206bc12d20da0a143738789098a524406b82790491035e096906d008606bc06b8e9f1c423a9c306819f011e3a4a0cfc06f1c7a3a7c26294910ade0a1412b944f1cea190474b814704c9035e0d78043228e04b423e819f0dce35dc06b419f898a52442b7828500de1b9c3c48257289e54c408681b10c82200c0098991026e067a0d7c043025a06bc6bb8e750dce1e240dc80971d2506be0968d770dce1e240dc81ae825b0094021812d1d320ab40448f76855b3a643738789037202548a7422f8ffe0daa096c0431d2208bc3738789025a0814021829c845f010c748812d2b4a1b9c3c48205035f010c06b412d898a524426f80430dce1e240d78d5f025a19e41178248825b06bc2629491008604b4710808d011e39d4749827f11d2513c0a8824e835f1314a4884df0dce1e2436d81af0cf20924693822f8a3e005c13f944f2a6207a6623889f2cc9005e00b81e9009d005e26294910096005c16940d7812a024c06b41af808606bc117809522a908be02181af045e0a7604a80891ee508be02181af228e11f437380950126455c06b85f71b36033c15641afa28e11f426294910ade1b9c3c481b904fe23a4a279531026e19041278803059205440cfc19f01123df20cfc4b7012643241178ff880871b9c3c484c5004a010c037828520da06bc0cf827905d60a747778e471dee) (q (ReplayFast.packedGroup 6 0x9f625d9571087d09e66518bb9193a237c655426d9022181c0614269827e05fc04e957d11da529a132c3072bf20bfc1a4877111650986236850d184d093e22b8df883cb192c0f240b98172593a061c4b90186123424c95db09ed092665485f3112a221c6118c9d10ee32aa11fc4bd2b5650520f1c1e3184a4aa2102c5731e89080e2e0943d1ee902e62b380b883c7078c288851524b5078e825850d2079069e215850d093502c6408842d0ae6069c4928955130202c20f0c033023506fe2fb857108b200ea0d6c5f70ae20b12077d757037e03ba0c4c53511e63d6a0b7c947087d022e045918f231600240608ea882cf14bc2b64161853a3a4a07ac57110220922056c9810409022e04580ad02c2022c0b780ad815a022c07a8c6d2682059c6fb40f5815a0594261808b24ce27349a0942f02ce0a1a045c009035a02b4004808b01ea06243ab809502734d0470d90011c5d03d6047808b801206b41278009011503be04e81390c960bbc1019757073207840f180f501de0d841af823f1179097e36c8018849f002412780ad001250bc1358165098627349a084bd02ce468c40a8e2d1e663de47e682ef0c96090423a81e4849f3c140438fd8815b02b41279263012a3b92127c009015a06b20d8c4bb0a1a135422d9448815b06c412780ac84a714b4029424f849e002413681b084a3137cb74424f8362062400487570002023c7c741b1836246d2126c7a7130e51920d8c0090361092628685f5187508ee0a5825e846f17f42fb91da815f025405740278bee009a117c5fd0bee3c1a10cd52b1f5e03fa0f9c571097e17d4408859c82cf18a40b38413106648bc0ef88b906b6044a07bc0f72e1a3be20c4d19523a2023c0c48f92839f1434303958d029656020c7cc3b0dd225720c4c009237504f6b50926908f63b82058c2050ab61692024c04928ad02ae2b981e680f704f408194bb28dd015e270804b1096132c3008967024a17444b082890cda491c2e984548087010c8e8804300ae025475b405780864654a85807b019e010c8e8804300f6005c6bb805723be46a48dd82ab0c1a366c8108189210e041c22b840d2391015e02191df002e010c6bb91a92376015c266860d210e01840a18573098a366c810919504fe079a02bcd9b04a1010e02180cf00f5010e05880ab00861d2402b884b10de35dc8d183f3002e420c6cd8165203604fc614970317cd02c602b80b105c646d2058c04300ae35dc055807b019e1d2442591cf234617e444c89fd13065cfc6cd84868087010c02b918e808701ec00b80ab109602c402b81f300860d942609433039e471475890830aea063a0e7c86f009636e4a389687082a58340e741f38156015c0f980b106ca015c055807b231e012c425886f002e36e4ad39687082a21ac6bb81cf99ee468c33581cf19c2013c1ba834f198502c602b80b1041f542c8c740b18162015c05581f3a39e15c475891c5031f07cc8e640b1831e02c4055874306ca015c26b807b10de005c10782192432033c6cd84bb2ca61034849902d1a82314a10ccdb904fe3632107c86f002e08bc95b84c5019e366c13f85f92162121c82880610475063e03d8057031e02aa0e9d7290cc1063e1b2818f231e36e413e8d8c831f1d0c8e940b1a36a015e055807b10de005c3a380b100ae21acb8193992c1a063c923955f09063bac6908d23111233a202bc0b1096a015c0558747109601ec00b821905561d1c30084d70096138403f8289024a13dc22b840c824b138402587470c02135c425896f12ce17444df89610cda501c22a8499058102c602b80ad812a3ab202bc0ab0e8e01ec4378017024a015c0e984b5006a083c2608249016221ac3fb93992c1a063c38292470c8202b411b41cfab9651c45b58c29039e33dc1c7839306f232b46aa873719c102c63a3860110962d2c25a84d71d8e086423680b1049a012c27085d1093219b4aee95328493542c1074237acba310210cceeb0491083e09281d3006a12d4055874700f621bc00b8237043221acb06818f248e02b462089692902083a11bc60100f621bc00b82192e064e64b06820f05b64ddc11b4219843202aa0e9cead00af049405587470c02135c425807b10de005c0168057096a11c4620896912de25244df843b0c82083c6928483009613842e8807f0cda0a2422a87270a5a1264a994057a31601ec055884b0c021d1c437801700ae5c0cb06827f05b1015e6a188e92b96074c5c280570493120c6924125802e35dc09293451d2e44ec4378e95098a366ca8588e904fe150c1244125a68a44eca85807b01561d1c300884b10de005c89f84b5005e11c46208969129210ec3208125041f21ac9cc960d031e083c040424d88561d1c30084d708da1d64a7b8e410aea271c72e42198e8e1804425812590de093a055c0ab002e475a055c0ab002e025475e40ab802e475c00b80ab2a16466a055c0172382466c75e860108e2366c474813723ca15c401d902680f704948e8812500f6093410c874910960a2c43780171aee468c1f982532c1a02ac67b4253996e5c0c658424d824a01ec00b92211fae021c781423f806a0bbc04e82610175086603d918f024b049403d8f85057201ee262950b11d24d2413f813702a208648da91d1002e01ec7c684d700be406c8e785710bf2079a03dd2bb047e3f5c85a807b20a9) (ReplayFast.packedGroup 6 0xa04039c6d90856477c8a2908513725cc2024c0cf00921b64aeb968316d605cc25a842b050e50fc09b804da3be4214a26901e8093048ca898286803b0074aeb94ef017d00760cd85c300e211c407980bf019e0644b36950101ea0a5424185230036004ca6181850cd6007402696c1235a56cc6628c452396251c4a583d112a625acab194d1037a03740c188f711ea27ec8f18049217e313c832404985c2203c33890bb0626341419987c100e5007606795010026061407a801d009211c4813908d1226313c8d24049aa02004c0c2966d052a03d4067819b005e11c426686d90e7e046c8d2881105fa0ba448682770942557412a90fd0c8208fc80e401da5364794b3682952a02004c0c2801d01ea06440cd84e5005e11c425a873f050e243413b84a12aba012412a841521fa085c320964b087607744a594ec850f451417e91a681e7012cad28b6b2ce205cc14382a708e241a46fc8ffb006e03ca153c28709ca012c6e196712d163654ad2819b096a449c894827f268a0a74867840b2c8a08d4892866d0e8a1ad2143d5a5050e43a4ad28293805e133439f811b21bd0a1ead290e0842351c414884e100965a2c01b80e3042259d2117d34523c50846025803702ae028c4b8824b03df5c4c0f540e3809613845b582b501d20a9c07140f5aa02004cb368295032213949a4815f0942042caae804881cb003c1b2822f002e02240728f9680a319e402840e58112024c7ac80e50422022407a81ee840b122c2918d0083df3e4c26585f7038e3e5207ac0e50422022400b80f503de0824140820483df11c425a8287030a103c00a8f2d2cae07ba143c017022e31e4238820513d6503442181f18916346a07ac089005e11c425a942d2a2609ac63c81170876253c4a589b512d63e3c303848b10e634443a787530c4e3fb2072c08901263d640728211011211c40f880f504120a0414340f5811211c425a80f504f6058c207806d1e5a502424e84a31a4e0a147a040f5811211c407a82e6850f12d414385f71e5a590c1268f4481eb11c407a8f9283e311c40918f9301ea3e3a028c051049503d601780f51f0d0396108808901263d64072809301120a4c23884b505e2103c0f842f181120812173cf351f620b9c7bd42059f1e08147948f3112263d12102c607005e204c10280ea85273d6409184e32a0a4d24a16951302be128c0c080d705263e2c264804103b219b4a1c8955129259347b841d989c6349c0ec87328527128c24e8d270cf24f7c0ecc72f05260b3c08481df0bbe0762174d00f036e41e2117c00f042202241178f9885cf052c088422f8112024c7ac8093011208bc17382f11f2e11c439f8f2d28ca252c4b5952b1f250b9e23880370246530c1738f6b1ece3d7439f881105fa0864a748f5685cf11c4173422f8112024c174822f1eb20bc6262827f00da022423881511e8212d479682ebab8e07da117c09301120ba4266802f045e3dac39f811b1ec508be23882eb096a3cecae38ff103ee106c313822f1ea10bae266802f0e7e046c7c742e988e200dca618f5905cf50b4a89826b1f2e27447b84287a3523ce405e8f4c845f0544a7e421181123e42065c4c3024e1b8426f81652ae618949de8799000a14dc06541fb8a6e1e62007d18b001e3ab205dd35108a1015e742808d1c6100b61178f12801f003c01680572372024c04480bf27ce004c99a8f8880af00b4aeb8210805b003c1088057005a46e417382ba805b46e415d84c3121a01c495380cf227e50bc1359279268200b4abd8165098612e48e091b303f641fc80b919f0db21cfc21684651ba615d4030809d027e0bbc46894f7121202ea02bc00f2372015c14382e7aa1646fa02bc21106ca003c8dc809321b24a9c17182df238212e439f8071236e07ec8e1847b00ae564a0ffc1e903fd00b6016802b2015091e12382d285c7122c171416d89c2012c0b685372e1e55d2171cdb916ee55d418d831928fd0b7e314841b009656946dc96870fae518a16ac623117e124a169c09d027e0bbc463400f801e462a168c149028641a2164d227206a244c84e42c38ea6022a056ce5b1d565b5c056429f853e3942160c08d1ced0afe70e8e1b189238ba15cd0691d06312471d42b792d24edcb738eba825304a473d81471c850ac6307857c855b17dc9e9429f9e16312473640b1a74e02c2111c3bd069a077a07fc36b0ffa088a061c4b723ba422c1c2806129b502c626585f70b9d003e75680c3050e084406782b120fe467c007829f0559003e0a18061099a12dc36c800f23765694a8091b3236e00f4058400f90221b640a18061099a12dc11080ff085a26048d99729001d0ac6067812320fe0ab680b8913236d0a7e6cd91be853b09fc26294c300da00dc0b8428781264362061c0c31d5903960a884e3031616149f293eb2aae0a1400a949f00d217c4251872f0cf20392142c151081e09ec03682dd01ce128491440c386ca030c108c0891f11030e7568287018653bc8e040c3819e0a1414e80c30422470400b928f214e49dc0b985730bee510c9364211a4ae005caec40c3819e470499a829900260614108919f237a46ec83f881104e6050c2fb80c2853b575c8e04285850a0a1e049910b2bae02fa142d13f04ee243424e84a323820b5414c8556818711f43a780c284fb204425d864b087e09f44a784992d4d))))) (q (q (q (ReplayFast.packedGroup 6 0xb64ba2822d05520c9c089928a8113469472f857301d501e6b6b89812c9d013626284e503da06648688b6f29720202021cea9003b003c00e804d012601e40218189017e0024270804b16d651c400b84911b8657acb2081a2808701349a08079011200740078043001205f405a80ed058640047d04043811200747c2801d1aee462403c804d27ce0054007934103a2004c2618165139a11c41b280b300864672059c017105e18a45b884a70202370c03f8265054208e40bb832d173e08d424240798126007486a804d011200749538f8480e7138c29b8679282d018e383828300c6038a026c01d2dfa013400e9192809b0074007802f08e20134044807300123e12039c4c51aee4d248c48073019e3e940d68f2e80e746240398ff501c24262039d189096a02f480a404d803a003c02680090181013600e8d77098a4d249a28017001e11c429180b32b66252c4b5804d019e56941648483101e467431382612321013600e91890112003c23884b502c20b947978fa10296012200ec00f06ca007405b8073033e0d94007801d016e01cc03c82bb02da01cc9a093e700264cd402680cb01ba11c425a91f5254a4b64832860102cd0136039816d27ce004c99a8945037a4f9c0099335285e09ac0678165268255ec261890d0e1a17cc0268471096a1cfca47913d09ee25a44b393b7278e049406841bdaaf6033c9f380132d0e19ac0b69335285e09ac0b280732682130c486807f059e120c0de804d809a47d20dec4710e7e523c6748cc917e20de489e407986ca003c00e80b700e601e415d41b9898655fa03cc365001e007405b816d26824f9c0b286290836004cba8922f03b64cd40dc807902260d5c16d41b9ad0e106c91b946306b651620b6c073254e0aea039d57b0986575c02584e128e22dac6e19641052201cc13f950b00da03940d180e925d655d420186432b3203cc39585ab024103ce36082dc81cb530c00a84c304fe01b4a3881c901ca5a2c0b688eb0e0e16d40f44073812601ca06ed02523e61d648ee407389862434abd93412bae1384b2080dd00e6012c6e18b6b005e11c425a80f328e20a24abd84e12c82575c9a084c3121a11c425a942f04d606e48fa804d235a4b648c2906505de42fc09f8048809b00bc23884b5009a1d4c4a5896b188247b20dcc471096a06e406880c3210d06e623884b50372030c8d481bd0195030e3a380c2837b133423884b508560bf49e387e10db226b4b3d9176837346c48f982fd2295049626684b508560bf436c967b2301034686091b105fa41ea039c02f08e212d495380d121d201cc4b481252d12448417e90cc824b44dc17e90d280e7252403990e681bb55ec27096410096370c5b595d72682130c48680dd024a060e171848b034603a4aba412589c2012c6e18b6b005e11c425a82df01e7068c07490e700e6253c4df805321d10376a38829109c2012c6e1968b268255ec261890d254e07240cd8d950c4622fc08780dd01cb1cac11a40dda5da1f5c689824481a33ffc8d290ff0eb246c2065d2df20c24b4c3ac92e08187049462040b7803a022405b80932a163d6205bc089003a003c04980c304d609ec13b8f591ee200bc2619349040e11c47968f97096a4c94a47894d1f32235c0fe809d1f0e04fc17780b703c9030ea178f5880e710e49928ff90a264332026c439264a404c289917a800b130c0b293bd2ae618942bc84e327c2001406584fc8093144c07c8826803b003c1b280e50126007402480bf009a01cc06180cf005e11c425a8287002e4a3c99a829b1b8a422c8f581730036004c9e685730bee19840c29025235a057c4b881430579030e04980bf019e11c407980c301a2422c8408ff311d204dc0df40d188e203cc06185f72c864064157901c8187033c6cd80c3239501ce04980bf019e037423884b500e6132c2fb81c701a207dc947821302e6408c6fc908881a3033c091951303ea084c8449147037a46aa039c0cf01ba11c484391ed239236fc947829b0426553c264956902e647a420a8df9038e40842f9815f25d101360498049017e0074026807323c6005c8f240738126007402480bf009a11c425a822f23c6471c8a2827f1b36095c38a901f234e47841778d8d1072120c29191db0a2632ea026c04d23be132c8f2821323c208dc0e3404d819e060c8ef86d9099a11c425a842b238e421403980610aea50fc0dc85eb026e2554068804c83071cfc23884b5285a544c13589d122fa45a43b691748093024c0248471003a060c87090e721c6131413f94c30bee15c40368037026e00ec7fd4183abae438414990e88093575c049801d08e212d40678049047e060c143d1f11b3607da0c1c23f019e2dac0b9847101e617dc2b882a7050e060a153cdf90076422c09b88e8830736e420a8b6b031a13840258dc32d16575c0c19024850f033c0178d9b0246422c8d6814301d64772079c0cf01e6366c8f5423fabae36e420a8b6b031a13840258dc32d16478c0c1c27f2c8a0b8a024c0cf2bae024c00e8471096a01240c1823f03ef47b4813908d0282016c0fb423f8246544c0fad08d235e45240dec1430221060e02480cf01bb11c436c873f01ba03d621580f32a5611ac4b48061129207d2079c4b520420bac84340dd899a00bc39f811b08e250b4a89826b13a2450a024d5d723ca033c23884b50092) (ReplayFast.packedGroup 6 0x17cc31384f70ea60402076c40f03be48bc1338113069a088c1b8969481bb103c25a873f01ba13dc08085f301d9049677584b5019e540499a8021019644e4016811182121cfc1b340f59dde398c9968e4681df3bb472581071ccd03860308e5a81a3003c00e91990016010c1b2800f003a0614009827b02c601b424e811f094200a400a8281024655ec12b840f096a0384077802d01a203d40a980a51d7604244a5896b09ee1d3c16e92ed1d7103d6068802d096a0084084894d12964c9c4b580f509ed034626780d081eb1d3c39f80cb01ea0a7c78a40f585b20a5c6c6825126024422016c2ad005903be1b2800f003a010c005840f04f6095cabd81230502061401480e1002a12d4b2b802101de03d40808753021225344a5932712d613dc26782bf1c61042699294272995040678d8e732812395a07ac4eb09ea184c78d811b1e2103be0058043081e048c0b1827b0c4e03b60ef922f02260d5ca7c40e1896a569406795d728e236e4171802101960a2412e94f90db21cfc07a80e081cb181c28684b5085600d4325818f0235038678980c31e350376b44880f1e0d0036236842b2b2a5a947338f071c96003474e40d1899638ca065ce711e324cb472a40219cde3c5c9968e52801b1454b6b816e8017010c00e800f0042002c75580cb017e0234006857f0986056c9a094d3121a01b400a827f025e54240dc83e306d603fc3b896d50bba0c1c06881d71c45034606484e901ae03740a28b74801b02fc0468e231d56130c4869341017e034400b9335002601ac1358e91096a3aec71f935b05de192c992931f1ac2396c6b2894f129a003447d893311ae03ba06ecea500223a62068d34101ae02fc04680dd1ce23bd437b81ca8197002c065857f0986056c42340cb803a3aac1b2800f003a010c010800b2682032c04680d12bae02b405d40d1898624349a080d11cb238f437b8e9c81a3023471180d11d7609cc8cc89d11d790346a38829109c2012c6e18b6b04fe039415a80e92aea4bac20186432b3203cc0c140cb803a39da060c08d015902f62709640815b386c37b8e2e801700740058eb480a35634783400b80a20084021801d001e0d9405e800b002e3aacaeb9335251e030414d80bf03f2006c009819908b205240568811022230e47488277287e034c0ab8e511c9e1d3c10c40ad833235ec1c18f1f135e055c4b8943f0a123a8c01a94ce8017032c05e82c71d56002c40880ad1cee3af426680111c7e145461c868508ae26044b08eaf2bc23ada056ceab001620442158157015a536405f84a1029252845228eb704423af2005c0d11d760b1c094800b1ced03760088eae81af39540088e46801709fc26293451d5638fc75e84cd1d6e3a442b882a50016079a068c071006e02b4a6180c8819702f42c284e503322dbc0cd949f01022dac2f88295283e0daa064c1bb1de50306aeb8eae815b012cb3886ff0421014600e8eb5003a00840288043001e0d9414e80ad017b0b0471140ad9d5602b4aeb8d671d763abc22c8111019a3a42056c42b1cee183c75e80ad1d7502ee834808d1c3901460288ed51d0a04ec734405185a206a473d4021808600840288069a682081a028c01d1d56008402193e7002650bc1358165287e014400e800f00d2115c237845908da5abc05d8e67017a3af475c8e7f1d5d02f62ba8061099612d421580bd0c963a4205ec6d929be485205dc00f0086542c9f4406986ca003c00e804300420144034934102ca50fca858eb71cb6007400780bb1c4605fc7489325128e04b471f40bb803a3aea034d3e7002650bc1358165287e542c99a80bb08b211b405e96a51cce542c0308ebb0aea4f9c0099335285e09ac0b2943f096a10ac39f86d92b1226b49e3921500d23a9ca7a82df1d3102f62368f0881773aec21e8ebc8113005c75e406984e61bea028c021003a003c1b280510dce50bc26193e702ca55cc002934104d64ef400980290a121eb4401806908ae116475784dd017501a675e94cb13624892028c02100860074a858eba80430074755808900860074007802100d23ad41048ebb1022014475b85711d22192c408823b1c7d01460678151041200dca169349014609ac24e84a10946546c0a794c7014a527c1b5877f2daa3adc05e80c108de3af40288eb8818300dc75e805129ea07c205ec571096a10ac36c9225135a13647114051975a1cbc0f5805080d33ad475d9199018202f403440c19cb6544c0a181111d2101a671c824d1cd50086044801d001e00840a895050316310c9f5801500d2527c08e86270a46210c75a80c1126e38fa060c4b51ca63c9c786880b039d008600e808906ca003c0218eb51d76466401080c1017a396a060c811285a544c9a4815f04d63af406086f91d210306251849d0ea61d3c0c08d271d72035c0ec867b1d7e042420d862703bd0086408873f004102f66278e3e816b050c0a58e388127032470e4021899a12d4049942d04d60adc0108eb2812712d405a820b039e38e2044c043003a003c0448eab1d6a530c01488e902a204dc6cd968501d6466405a40898086530c014800f11d2054409b801d0126022476a4093808600740078eb52332530c0099501005223a40a881371b3609fc04940b79cc6313c7234093802e024c05a80eb0ae638e473995c71ce102d67338c4f1c95024e20d862729f2)) (q (ReplayFast.packedGroup 6 0x74016803d0556002402880af1c4e38bc016801d007a0aac0048e35102209c43ab84b5039e09b470d81432a0a387201ec063007a003c0058043003a388c13d84e7266a4a3c009804700ce056410a81a280c700740068ebc807b002c0218365003a00f471184e304f60a6499a928f0536004c03584a30aae090ca5a403d8016010cabd8123001e00740068e37007a395478c90d1088207e40838e7080a300748fc403d9dea38dcb52804b21a25374091957b1ce205cc72a8df91e3100660ad857f0756534a006c00d011e0064016800d055600243a5801d1c6600f409c844c807b00b400682ab0012006400e8e33007a1d2c000c0011c5d0066016800d05560024057800d011e003401e86d90e960144ab9850900320594261802d0556002400e89cd1c410146006808f005a003415580090e9600742668e3100a23874a8280c080a7046c7174051805a00341558009003a38c401e84cd096a10ac03085730f3a548471082811c4d00f6006802d05560024098400d803a1334021800b001e09ecabd800d02b2019c01480210e7e00f402b811b1c5e01160468e82807b0084006800b02b2010c13d8067002a01b4250812f02e61274009957b001e0074008899700fe009c144803d1d5e115c266957516ee14b433684c71376263475b85cf1d6900f600e800f0086002cabd800d02b2265c013801100421cfc13d8067002a01b4250812f02e6133425a84f71d6a3adc757896f016226fc1294021803a00b475d400d8086002cabd8123001e00742668711005a10ac0068071011a011402b80bb004238ec36c81410ae606dc4c084f102050036021800b2af6048c007801d099a1c4425a842b007a1b640288011001a009c02980bf1cc6035cb518ef080a71cfc2668b6b09c2012c15a80e900a655d44df84572cc1014601e8043001655ec091800f003a10ac02b80bb1c3e386c3078078801b00f400580430246003c00e800d017602b470f400d8086002cabd812306ca0074388802d00a200340318eea80a3010c00780110e7e1b64005957b02460d9400e84cd0e2212d406e809509ee25a44a4932500a2018c7778e63036e035a031d47116d65a2ca9a82912969014674f8e59036e38f201ec043001655ec091800f003a1c440168e8b1c6a03247298f171cde183c0e94027804e0b1c789402d802e007475e8063005a130401e84912682534c0058015012e068405f403d805a0074248800b011e388c00e802d0922002c0318097017e396c9538eb7003a018c016849100163abc22c80e10e96005cb4085751d6612d421585fd070a53da016c063005a00f405f809702ea002a01ec02d003a003c067808f1c4500b62628063003a00b405f808d012e010c005827b00de56dc09b803d002211640e68e31017607e4b21403d802e007403196811dde398c72381f900c202aa016d345098a00740078d772692023c04484591d6a00b40498e26805b4d146bb84c52692022422c800f0e96005c00e80632d0212d401e802d09ee25a44a48051002e00740319681096a13dc4b4894901de519408d80351c7900f69a28d77098a4d240448459001e1d2c1558017003a018cb4084b5085613940c895012cda066c063803d01c20a8418b83db07d24d2c0ee85f30c4e13dc080896f12ce25fc4a98449088e14b42f8856f29ee1c7c75a88991d550226031801d1dde398c7698e991c8e02dc05a8573006a0bbc28a809d09e20414081406380c60074044406380c6124405996ed001502ce005801d011e388c00e800b002e1b9c3c4806301a24d049f38eb700260aac25a9471081a0a2422b80c302ca524c75580b31d7d018e00e8eb501ca018c3a5801d011e388c155801709c2012c5b58173081a0be422b84550a5a3adc058c0b12a55039607296ed00c50396ad280630e961334262801d011e11349a480c19c5e078470d405180a23932031c0e5001601bc021827b001e1334262801d0c5a148c016806308da04f47838e831c9615c428a8147161a079a031c0e5001601bc0078043003a1b9c3c495b702b2037403180c10175018ea6180132b6e056413d801709c251c45b58dc303060ad414880e925d6114420180f30766018a072c043298600a4009800b2b6e056409b806f04f6003c262801d0dce1e2407280bb00ae03042b980eb1d05039626e811f002e36545b5819b1b860c642059645091608d423195750bc6048206ece851c7641a41589642812b18541588f06803b025400e40d1898213742bc81210dba07b40b2862516e225f49f081fa8167033c0b280b280433a3483496d71d15003e0058043003a003c1b280d10041032e97694f8804309ec0b1806d0946128424e81850052004c00a8281024655ec12b840f096a3bac0928021227200b406580dd01da04244a3894b12c225ac27b874f1a4e0394097828502e63c7478591531e2903967758109128e254c016913901c2039407a8f0709aa3e4207ac0ef03620a3470d40e59e263c24750968501c9037689c852309063bac7778eed1de23bcc9058e990ae22bdc07240cb805a44e477580cb01da03747878e371e3206c479040ed9c6a3c5c78f81b11e19037625a811081973bbc7768ef11de63bd439f800080433bac13d816300da12840c28029002a0a04091957b04ae103c25a9657004203d408484c9129625ac06e80cb01da) (q (ReplayFast.packedGroup 6 0x52c01540ab841601c40d5800f008a12ec26d805f08561b640199707128e24942b9856f12a22324017803f08ea1c4407982230236012440981c701f20bb43048039121a09dc02e8103093a08f4abb821705ae08cc154403380e206ac00780ab0066082c0c28123002a00a40b3965701720402019c0710356003c286803302ce5414a8981010126050c0c9403380e206ac007802d006602e404982090201009e40884bf0a22052c01385a50be615bc2b985ed031604020e9c58d0352045c04b81af0342048c323818f0a2208120e7c07f124e041a0e3c50d032601fc0838033017106de0fb9147005a07a20d9c02f03c500ae01594fa824b12f40924027897e009a024c4750091064e139827c80f715cc03d4077863201da0a0c4bf2a4102e636c850d097610ac26d805f0ae606dc0a0809d0326249446d89810171064e25f81b2824b10ac26d805f0db204920c4c4752d710496af8843e81ef169c24785a08163087407b8166812b0214074400f801e0382045c1c702da03e4015890d04120a042598051020a082cab08001045d003e007806280af1d0412f400f80ae003a035c1cf08ea074202bc0e9008a11d4075400f801e4d0406380e900ae021ca8580e480af03a40b284c327ce50bc4e6802904d6021c1b2806b00ae05f404a81d1044e4df40454057a7ce00a42618165139a55ec103820b00ae18a40c94057846204940c480b100ae074a118c23103ba075c0ef81110bfe09a2118c17501ae01140f1810700ae040a0c9c1650986106cba881db245e4efc9a5406ba85e09ac2618165139a1c44ab993bd2a7a200c3d681930a4e1e043c2806a832705f404a81d10db25ae2035c4c302ca2734ab993bd0f5a19a4312957b0dca20fc035841b2ea2120c0ed922f2696064c1ad8d1e83c703e4289809d027e078cb4b422fa6a65a5a0f1c8d513c5000600081e281ef000407b422d800208c20bcc00102f1089e00085508047000401142238002121a110c00112850876000970c84330004837421380024b2a108c0011c15083e0008e00841700048d141fd800236da0fdc0011b3d07e60008da283ef000482841f5800238420f8c0011c1d07b60008e028133000404c41eb80021d920f4c001258d079e0008f0083cb000494641e1800247520efc0012581077600092cc83b3000488c41d78002414a0e9c001255d074600091fc839f000490b41cd800248620e5c0011ba1072600092b8838f000495441bf80024ada0dec001257906ee00092c4836b000488a41b180023bf20d6c0011db506a600092628347000492f41a1800249820cfc0012201063e000903c8313000492d41838002379a0bfc0011bd105d6000901a82df0004827416d800241320b3c0011c910586000905682a700046c4414f8002400a0a3c001205905160009264827b0004961413980024aea098c001243504b6000911c82530004889412580024aca090c0011b75047e00090a2823700047fb41138002420a088c0012165042600090b4820f000483b4105800242b2081c001216d04060008e6481eb000485440f38002424a077c001255903b60008e0681d700048e640e980023ac2072c001231d038600091ce81bb00048e240d780024742068c00123a5032600091d8818f00047c640c38002475a060c001251102fe00091668177000494340b78002483205ac0011be902ce0009290816300048b540af80023bea056c0011d0102ae0008ec4812f00048af409580024542049c0011d35023e00090ca811b00048a04089800245b203fc001201901e6000917280df00046d640578c9609cc9be400f8002015c9a0844d25524adc88992191b36544ca16925d257245b41358473001d01ae26e85790241015e000806b089a437400082ab0e224f9c245803904c608c402b96c705460a2c631406b80d600049549219256e3f3c889904d24ba11cc037934511d235dc8b681511df6468c85680f9007e091a037c001209a497401992a9256e11cc0f192b90c8a532c4a688d71df6081407c811704120a048569697234501ae00090dd0002083ca17826b27ce00a400091d3236a47548e684730e75018e00090dc80af00041598fba80a703e4169405180024972022c0012369010e000924c807b0bbc10d4021898615fc010403584f65cca016c2730a2a052c13e40278a225c72010c15b0b79007640182d4801f00d439d400d8836216c313821c80171ebc6054001803a3ab4000808f0016010cabd800100e200740068057001e11b40068001003a0112007c001011e00340108001099e017c00e84b50856010c005808d024638ec28a9465128e25344a5932712d6003c0138e8709ee15c4ac38226801f0074000808d001a002c02181231c7651944a5896b0042133c25a800f1d121d3c15884f6801f0074000808d001a002c02181231c7651944a5896b129a4c9c05f806304f600842678e83057206d40ac8e8f27b201b2006c001011e003a000c02d003a00f415580091c6a0004718800d1c661d5c09c4001803a00b401e82ab001200347198e350eae0002006c03d005a007415580091c6a1d5c0068e3700a638c426181270dae01ac710805104dd01ae016803d0556002400e80531c6235640068e372bce00140574053807a0aac0168009015e007471a875700a201ac1408e21006a09bc24b805280d7) (ReplayFast.packedGroup 6 0x36e4111808504f63632020c17905560d94020820b010a09ec0b180cb27a218ac5fa40419022375c022403b83520444aca93c0805f018c091820b0096001c1558365019e54046dc951302be55b42f980e9005e050c0888097023d00be0bc802f00760112017c1a92b2a00ba003d4c3006e148c00080070906110c020810f009202c45b04041a98600dc0678d7700ad001ea6180370002148c00a827f098a0aac1b2968b000e06ac30580b1021e014c013802b03fe18b2003c4c504fe01b409b94c3006e4d1402095a7000e02b2020cb6b02e6530c01b827f00ba059c0568101035a01046fc405da986131413f806d026e00dc9a2805d000f043c0a7808f033e12ec003405da98609fc01b8d770082015e007820a80a7148c0008b6c80a306d409e809f018101061558365035e2e6c221402f8a1a00bc4028dd70bea20440ef402b805618cc5b6400d801a5bea013c1af09162d82000c001004d00ce04880e8801b0034014c009008900366bb80eb001a082c0048051028a07440d480cf193212fc408811f135a26cc030857302864c9ca9385a3008617d4ad281a2801b4d1406180eb011a00341058029039a02bc05d80cf1b3609042348041020a014c0b64029801a366c1058443019e003e0228175189e044a006c0e11b36138402580cf2b4a0be408980d716d611540ba84d70bea05ccb4c400b8c2230e2002c0eb001e005c0f080330416015c00580e9000a00a402e950501c20114408800d022500ce0748087006501760af84c3277a01a4a87816b10061b5c1358183031201ba019c029006e015c0c2800b2a0a0014074836500ba07440e5806b01e6038425e802f0a1a01fca658573128e25344a9932700ce4674313885b0826431c101882d016e01cc33c942080530014074800b00ae00cc0438028806700140748057010e011402e847500fe0384b83894d11ae017c019811280bf017c072407f810a122c04a405daaf60392002c0e9010e0012006c5730286375a002c0e90016015c1b28005001a5414a8980f303a207342b984bd2e0e1434140894d04164c9c6ed400d86ca00142918281041601fc408800d03a201ac0a38c4f00ba03ca006c0050a46138c13b8209287e243425084a3001a195c12d8d270302363408682dd05ae53e40ea96f3108604742f480a7029a1cb429d878b0906197c367400d8a46122c0d7800d1086340c000804480ff022c0e640698986049a02ec15113d6210c49b4005abce0012016c50d00fe064a014c365000a0384105808d008a00b40ba400b801603a401480aa807f202440881bc805301a4014820b01360292014c09b00ae00fc0c2827b081e048c01482dd047a011423a800129962544464805d01f205d2034c05700d2017c10580a5808a025e070850d2e0e253499381f301ad017e0a882ab06ca09ec20780e705ba01b424e84a10946029469392ec801703a4055800b012e03a402b8085041606bc05c80e1008a05e402f40b98416015ca89808b0446011440881791bad021614080b88017025c0748057015605440d7848b0412045c05c820b01a20384042881117da346c421841b19ce0de41c58cc7001632f205cc117024602e40e98050817306bc00094f50409025e07481af0916015c0b284c3012e026c4e680948157021c072409b8986015cabd934901ae082c0228113036605d2042d4f50109025e0d7848b00d25c6c04ac11704c608b46398093a9ea0684042c647012d017e408805f00ff050c089405fa9ea017a038c7752c91019e403940e80bf143408c4057812a018a024c0ad033e148c0a7810f0ea100ee28688130326024a01cc81301d1003e00780c28057185c30581bc804f14440c7400781f2001c5ab400f81d2021403180e90092003c01c8027005611d404d80870ae217d46cd814700760b1409b95b704150126074800f0072095c4748d9b02a20114b838049129a235c019400f835601c40074039808a01fc01c805703ce021c0be405780e206ac0078027013617d425d850d0856017c36c89311022019a01cc07f007201c40d5800f008a14340138209287e06140bc81370416015c0ef81e72b2a17d40178804813704c404381b080ff01140f080710356003c25d850d0856009c02f86d901ae15c4a608125128e5c1c04940578976136c02f86d91022069a015c08703a1009e013808701d1009e0138d7700e206ac00780450a1a009c10580e92e0e366c4a688d7006601240c5858502a204bc474809b0056051a024d707129a235c10584bb0236088c024934505de073a019c92702e9009e03881ab001e01142868033010e079c02b8093004e019e140820a804f01c40d5800f010e10ac26d805f193205044d689b30ade15cc4b19327020248ec0c5950d1092059c013849509ba110a019c1e100e206ac0078045097610ac26d805f0db200cc01f9707128e24942b9806700fe00dca82818501e501fe0d5800f2e0e2544464802f08ea01fcb2b8015030a039203fc0f3023609ec20780f900ba08f416e406780e206ac00780450976136c02f842b0db200ccb838947124a15cc23a820b1022019ca82815f01e650fca1680b9020d019e03881ab001e082c40880450976136c02f842b0db200ccb838947124a15bc4a688d708ea1434055818b02a204bc00a809b0056051c104806700fe02e613596b88057)))) (q (q (ReplayFast.packedGroup 6 0x210cb5481e0802b010caeb80c5090a017c1558365019a045c022829909ca01dc01a928f00d2013437086872c76043c0588b6516ce185c819400b81b209ecb314007863652aa002c043000a09dc0678021005e082c00b8019022e001c0498015108600fc01993ed0c5e009469d400780420782002c043019e00840178017003203a400280450062055c00381d903d207740e481d708ee01440054007808600c40ab8137019e01140178019000a082c01c8645000d00e600b80d0800f00fc07080c900c605d430880068067010c022803f01d2045c030806302ea017423b8201090a014c12680888063010c0678021005e006400288430416005ca1f8997022e07843178025007e024c69d402f808600bc99a815904f65752017c043003f55ec000401b82c205bc48d816c802f010c0678017003200e4318807e802f00e4021801700320aac1b280e9004200f4273829901aa4cd494780d30536300c106801b135e09ec5e295bf06a60d5400f937100b20194099401f804a18bc064816900aa2df40178b7e802f03ac0218019004a18bc34582ab06ca00f438884e7002e0a6406a806f00664d6401880492aaa007a024c043003200f400b8299006600c4317802505560d9406a84e700de4d64024871101d203ec07881fb03f204a409681d9100e32d4677804b044a08a464186bf1a79007e5bd8b5916be2d6c00f8b7e8063010c27380310fde01aa00fc3c9071a223400f404981d20ccc07e811516be0cd45ad403380860aac1b2803d05320354273806f002e0064012862f0d1603a4027812d01f601c40248333022a00ca038c04305560d9414c80d509ce01bc5bd8fe925e9013e0bd804f00e254bc3f7853f1fd220f43d680a08093010c01e8299002e1c4400c80250c5e03a415581bd025a06ec0ee81eb097e15c407d89c1120e0124110880d0a1e16744c089531ae6575c059404985562df46768cb30bde0f246408225009101ae3718734803f07ac4e089c9120e4dec024830b003d006602182ab06ca005401e829901aa139c0378017010200e431693352bae4a3c14d94bd05b201cc988819700d609ec976932f0bde0d642448855117201d45ef940b01de1a1c34f4015808615fc03f957b2682130c0ad94d3003200540cb81330b52036a040c043030e106c947800102aa18a40ed407faaf606e2039d75d008501be021831b064e06545da406b808626bc5da4067808604e400880ba80c306dc0df403b8086243413b849d042a00ea02fc04300ae00440e181f0804f009c021405d88ee191468d40519016201c8d6402f910a00ba01cc0430332139401c92e7000100e60218b6f132e04ac0218b5502ba06642c2813509ca00e4a4f85b10239013601480628077095416e403981fe065c01d402980860644272802927ee00f2019c03319da0d1c5af4033867e0d045be4029802e53bc01440318f4620f2007c19d2d1d003602885fb01bd000e0068017000500369a2803300c6023400b803d02ea003c0108113027e07f400b80c302420114177804306e64f9c0b292a7285e542c00980d701d20394120800d019241c45cf8c7d04c62e82006c26b013a04fc01882ef07e61d2401c821b001a2344488930d0596508ca5340398a2603aa019c17503560114074801701d611d4021803301ca530c009851300725264473817316d6537402840398226008601c800f06e6056c2bf80212a360054a694021801e0dcc026934102b652a4054966f00410136026804280434d0402180cf0042003c1b9815b292615fc13a9627008a131431880bd06e6120c775817717320dac1f083e3010612a4a35400f801e00e2017c05d00aa00bc5c2405d992a32444388c9280af5a2c05a4053adb2035a002c4c32a490006002800080970014ae74049800a0a3a001c0052682000a021c005018d0106084801101e900f600280028073001401c403b87c2020201cc017000500d614d84e505324c24aeb94bd0102218c31c82db296a0974343402f970621c45c0402d8db2030a015c4bd2899003e248820a801b234c0ba8113006200f2003c515282a261c07b4003818e0006070800d01d6000c003800f019e000406f4027842600440f2400f81d600340038003001e06ac000c0b1021e148c000848308862d82007c0eb001a001c00180df0556148c0008483088602644678941001e082c207818519ca004c184950110de18243158cfe800f000c00381230416009c06793ed02ae037c24184430c5a182cb7c4027804e037400880c2804f048c10580372692544c0af942d093a120c0f0802702e606440bc80d7011a17d401681ad2886010a013c2ab06ca01f4040810b0036011c14a82cd034a1b4461980ec800700bc0d5860b007202c408780032db218b40294003805e06ac01c810f0162182c02584e11b865a2c15583650006148c0008053041600ac013862d03364bb401a403989c201dc5b5968b00960aac1b28123006e082c00180a3135e055c1258971287e07ba001c02f16d605cc00381490c16000c01c8044800706a40889595000500be5b58173005e00ec08780ad029e144407c80412db2148c31681b50bea2db2020c14f20d20124127819e80772dac0b9804b09c2370cb458007019e54040c68523000200ec02b804102ce04040d681b10bea198202bcb6b02e6033c01d82ab06ca) (ReplayFast.packedGroup 4 0x255c0fb400783c2003c0058007128a0114008801701d200544a3932508be037200ac4bd085600b4b3d4011808601e400880be800f010c007800b00be0aac1b2800501d20a6494793350536001c023833107d61cc4336804501ba134422f95b112aa2524992808c801f035c005c0430016003c00f820a801f010c005800f00033704000400f8016078400780150119005e02180050081005606186d904e6017c00a827301d248b402240158086139403b819b05560d9407480c901a20114075803d08ea0074b5c400f8086002c0f0800509ca003c1b9807700be0aac1b2819b066221bc40480630186044c046813b07ea004439e827301ba51c400a8cf517ce210c2d98ceb0c2e03aa00ac2cf06aa092413c400b83c2010c00293350026139403b805f05560d94007819b06620a64066800b0416005c01a928f02e60054069826b01924bd41f780e900c6044c046801901c24d040ba867505de2364499839a8033018c308821f131223e40e280fb01d5005e09b94eb04310056021805f05560d9401a80c90086139403b805f05560d94007819b06620a64066800b041600d4aeb8117090a031400a934101c2210c0f088110126346a00ac0432bae031424284e500ee017c1558365001e066c1988299019a002c1058035000a0054070802302e2)) (q (ReplayFast.packedGroup 3 0x3aa003c043000200a41558365000a004c01b80072af6103c0b1827b05b20b74036849d00fa05cc00582110222075c0d481c9045617cc330400b822602340ba804526060382003c04300264cd400280e903c2001c4a280d70226023406e804508be0054b98400780862dac0b9820b00264cd401b80050186035c0898175008a1b6426b813f085600aa000c043000a002c00780072bae00040718037008a078403184bd0856001406181750db2504c08940018086575c00040078086003c005805f05560d9407480071b8250fc0668067026e01144a2802701be005c2b8800d002a01ec4a389812656070410581230036) (q (ReplayFast.packedGroup 2 0xd940748001005200146e0890d287e09dc1409513093a04dc003800b00ae07d40a981ed02fe117c02d820e8017010c486849d00ee09dc10a94570636105401d4007808601dc10a841b0dea53e412c9456800b00140898003008a000400393e701c20004003818504160784014800501d205e40a188111bae) (ReplayFast.packedGroup 0 0x180450086002402180030556)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35169 : (runProg 6 (evenMask 217) (s35169,get4 s35169 0) p35169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3898 := (m.poolC true [11] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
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
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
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
  have Z4553 := (m.poolC true [35, 41] [4] 0 0 (by decide))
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
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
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
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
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
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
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
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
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
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h68 h70 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s35169 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3155,(R Z7192 u98 98),(R u1 Z4 1)⟩,⟨Z906,Z3898,(R Z7646 u98 98),Z906⟩,⟨Z1631,Z5165,Z1631,Z1631⟩,⟨Z2443,(R Z6608 u104 104),Z2443,Z2443⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3273,(R (R Z7323 u21 21) u85 85),(R (R Z350 u69 69) u72 72)⟩,⟨(R u70 Z1138 70),Z4308,(R Z7766 u98 98),(R u70 Z1138 70)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5400,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2639,(R (R Z6785 u68 68) u104 104),Z2639,Z2639⟩⟩,⟨⟨Z588,Z3510,(R (R Z7445 u98 98) u104 104),Z588⟩,⟨Z1355,Z4572,Z1355,Z1355⟩,⟨(R u121 Z2100 121),Z5755,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2779,(R (R Z6860 u68 68) u104 104),Z2779,Z2779⟩⟩,⟨⟨Z748,Z3742,Z7560,Z748⟩,⟨Z1507,(R Z5051 u120 120),Z1507,Z1507⟩,⟨(R u101 Z2313 101),Z6128,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2940 121),Z7092,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3188,(R (R Z7222 u21 21) u85 85),(R u65 Z31 65)⟩,⟨Z935,(R Z4108 u120 120),(R Z7665 u104 104),Z935⟩,⟨Z1655,Z5185,Z1655,Z1655⟩,⟨Z2461,(R Z6734 u68 68),Z2461,Z2461⟩⟩,⟨⟨(R u65 Z434 65),Z3296,Z7347,(R u65 Z434 65)⟩,⟨(R Z1196 u85 85),Z4384,Z7789,(R Z1196 u85 85)⟩,⟨(R u101 Z1891 101),Z5479,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2658,(R Z6801 u68 68),Z2658,Z2658⟩⟩,⟨⟨Z640,Z3574,(R Z7471 u108 108),Z640⟩,⟨(R u91 Z1384 91),(R Z4636 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5783 u120 120),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2824,(R Z6876 u68 68),Z2824,Z2824⟩⟩,⟨⟨Z772,Z3783,(R (R Z7579 u21 21) u85 85),Z772⟩,⟨Z1533,Z5075,Z1533,Z1533⟩,⟨Z2352,(R Z6318 u104 104),Z2352,Z2352⟩,⟨(R u57 Z2956 57),(R Z7111 u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3207,(R Z7251 u98 98),(R u1 Z92 1)⟩,⟨Z1001,(R Z4176 u120 120),Z7700,Z1001⟩,⟨Z1765,(R Z5254 u120 120),Z1765,Z1765⟩,⟨Z2541,(R Z6752 u68 68),Z2541,Z2541⟩⟩,⟨⟨Z497,Z3337,Z7396,Z497⟩,⟨(R u8 Z1217 8),Z4448,(R Z7809 u104 104),(R u8 Z1217 8)⟩,⟨(R u101 Z1939 101),(R Z5639 u120 120),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2683,(R (R Z6819 u68 68) u98 98),Z2683,Z2683⟩⟩,⟨⟨Z678,Z3618,(R (R (R Z7493 u21 21) u85 85) u104 104),Z678⟩,⟨(R u27 Z1401 27),Z4700,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2220 u108 108),(R Z5848 u120 120),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2863,(R (R Z7055 u21 21) u85 85),Z2863,Z2863⟩⟩,⟨⟨(R u8 Z795 8),Z3826,(R (R (R Z7595 u21 21) u85 85) u98 98),(R u8 Z795 8)⟩,⟨Z1549,Z5109,Z1549,Z1549⟩,⟨Z2381,(R (R Z6436 u21 21) u85 85),Z2381,Z2381⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7134 u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3251,Z7284,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1037,Z4244,(R (R Z7744 u98 98) u104 104),Z1037⟩,⟨Z1823,Z5328,Z1823,Z1823⟩,⟨Z2585,(R (R Z6769 u68 68) u98 98),Z2585,Z2585⟩⟩,⟨⟨(R u91 Z548 91),Z3434,(R (R Z7417 u21 21) u85 85),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4512,Z7847,(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1997 101),(R Z5704 u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u101 Z2738 101),(R (R Z6843 u68 68) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z710,Z3666,(R (R Z7524 u98 98) u108 108),Z710⟩,⟨Z1457,Z5012,Z1457,Z1457⟩,⟨Z2238,(R (R (R Z5977 u21 21) u68 68) u85 85),Z2238,Z2238⟩,⟨Z2880,(R Z7074 u104 104),Z2880,Z2880⟩⟩,⟨⟨(R u1 Z833 1),Z3864,(R (R Z7619 u21 21) u85 85),(R u1 Z833 1)⟩,⟨(R u91 Z1590 91),Z5135,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2420,Z6500,Z2420,Z2420⟩,⟨(R Z3103 u108 108),Z7158,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3173,Z7203,(R u1 Z10 1)⟩,⟨Z914,Z4060,(R Z7650 u98 98),Z914⟩,⟨Z1642,Z5172,Z1642,Z1642⟩,⟨Z2447,(R Z6618 u104 104),Z2447,Z2447⟩⟩,⟨⟨(R u8 Z360 8),Z3277,(R (R Z7328 u21 21) u85 85),(R u8 Z360 8)⟩,⟨Z1148,Z4328,(R Z7771 u104 104),Z1148⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z5404 u120 120),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2646,(R Z6789 u68 68),Z2646,Z2646⟩⟩,⟨⟨Z592,Z3538,(R Z7450 u98 98),Z592⟩,⟨(R u27 Z1363 27),Z4588,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2117,Z5762,Z2117,Z2117⟩,⟨(R Z2802 u120 120),(R (R Z6864 u68 68) u108 108),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z753,Z3749,(R (R Z7567 u21 21) u85 85),Z753⟩,⟨Z1511,Z5059,Z1511,Z1511⟩,⟨(R u101 Z2322 101),(R Z6204 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2944 121),(R (R (R Z7097 u21 21) u85 85) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨Z35,Z3195,(R Z7228 u98 98),Z35⟩,⟨(R u27 Z954 27),Z4124,Z7673,(R u27 Z954 27)⟩,⟨Z1659,(R Z5189 u120 120),Z1659,Z1659⟩,⟨Z2477,(R (R Z6738 u68 68) u98 98),Z2477,Z2477⟩⟩,⟨⟨(R u65 Z450 65),Z3303,(R Z7362 u104 104),(R u65 Z450 65)⟩,⟨(R Z1200 u85 85),Z4400,(R (R Z7797 u104 104) u108 108),(R Z1200 u85 85)⟩,⟨(R u101 Z1896 101),(R Z5503 u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2662,(R (R (R Z6806 u21 21) u68 68) u85 85),Z2662,Z2662⟩⟩,⟨⟨Z648,Z3579,Z7477,Z648⟩,⟨(R u91 Z1389 91),Z4652,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2168 u98 98),Z5793,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2831,Z7037,Z2831,Z2831⟩⟩,⟨⟨Z776,Z3792,(R (R Z7583 u21 21) u85 85),Z776⟩,⟨Z1537,Z5081,Z1537,Z1537⟩,⟨Z2358,(R (R Z6350 u21 21) u85 85),Z2358,Z2358⟩,⟨(R u121 Z2976 121),Z7115,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3211,Z7259,(R u65 Z126 65)⟩,⟨Z1008,Z4188,(R Z7712 u108 108),Z1008⟩,⟨Z1788,Z5278,Z1788,Z1788⟩,⟨Z2557,(R (R Z6756 u68 68) u104 104),Z2557,Z2557⟩⟩,⟨⟨Z504,Z3359,(R Z7401 u98 98),Z504⟩,⟨(R u8 Z1221 8),Z4464,(R Z7813 u104 104),(R u8 Z1221 8)⟩,⟨(R u37 Z1959 37),(R Z5668 u120 120),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2693,(R Z6823 u68 68),Z2693,Z2693⟩⟩,⟨⟨Z687,Z3633,(R (R Z7499 u21 21) u85 85),Z687⟩,⟨(R u91 Z1421 91),(R Z4716 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2225,(R Z5853 u120 120),Z2225,Z2225⟩,⟨Z2868,(R Z7061 u108 108),Z2868,Z2868⟩⟩,⟨⟨Z807,Z3832,(R (R Z7600 u21 21) u85 85),Z807⟩,⟨(R u27 Z1558 27),Z5114,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2392,(R (R Z6446 u21 21) u85 85),Z2392,Z2392⟩,⟨Z3069,Z7140,Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z295 u69 69) 70) u72 72),Z3260,(R (R Z7294 u21 21) u85 85),(R (R u70 (R Z295 u69 69) 70) u72 72)⟩,⟨(R Z1041 u68 68),Z4260,(R (R Z7749 u98 98) u108 108),(R Z1041 u68 68)⟩,⟨Z1827,Z5354,Z1827,Z1827⟩,⟨(R Z2592 u98 98),(R Z6773 u68 68),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u91 Z557 91),Z3445,(R (R Z7421 u21 21) u85 85),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4528,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2009 u104 104),(R Z5713 u120 120),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2755,(R (R Z6847 u68 68) u98 98),Z2755,Z2755⟩⟩,⟨⟨(R u70 Z714 70),Z3690,Z7533,(R u70 Z714 70)⟩,⟨(R Z1494 u85 85),Z5018,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2242,(R Z5986 u68 68),Z2242,Z2242⟩,⟨(R u57 Z2915 57),Z7078,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u65 Z872 65),Z3874,(R (R Z7623 u21 21) u85 85),(R u65 Z872 65)⟩,⟨(R u91 Z1597 91),Z5148,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2430,(R (R Z6540 u98 98) u104 104),Z2430,Z2430⟩,⟨(R u57 Z3112 57),Z7167,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3178,Z7209,(R u1 Z18 1)⟩,⟨Z924,Z4076,Z7654,Z924⟩,⟨Z1647,Z5176,Z1647,Z1647⟩,⟨Z2451,(R Z6628 u104 104),Z2451,Z2451⟩⟩,⟨⟨(R u8 Z370 8),Z3281,Z7334,(R u8 Z370 8)⟩,⟨Z1180,Z4348,(R Z7775 u104 104),Z1180⟩,⟨(R u37 Z1876 37),(R Z5412 u120 120),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2650,(R (R (R Z6793 u21 21) u68 68) u85 85),Z2650,Z2650⟩⟩,⟨⟨(R Z614 u108 108),Z3546,(R (R Z7461 u104 104) u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1374 27),Z4600,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2130,Z5768,Z2130,Z2130⟩,⟨Z2806,(R (R Z6868 u68 68) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z759,Z3757,(R (R (R Z7571 u21 21) u85 85) u108 108),Z759⟩,⟨Z1515,Z5066,Z1515,Z1515⟩,⟨Z2335,Z6248,Z2335,Z2335⟩,⟨(R u57 Z2948 57),(R (R Z7101 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3199,Z7232,(R u1 Z43 1)⟩,⟨(R u91 Z971 91),Z4144,Z7682,(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5194,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6742 u68 68),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨Z472,(R Z3312 u120 120),(R Z7373 u104 104),Z472⟩,⟨Z1206,Z4416,(R (R Z7801 u104 104) u108 108),Z1206⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5538 u120 120),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2666,(R (R (R (R Z6810 u21 21) u68 68) u85 85) u104 104),Z2666,Z2666⟩⟩,⟨⟨(R Z668 u69 69),Z3596,Z7482,(R Z668 u69 69)⟩,⟨(R u91 Z1393 91),Z4668,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2191,Z5805,Z2191,Z2191⟩,⟨(R Z2854 u120 120),Z7042,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u8 Z782 8),Z3813,(R (R Z7587 u21 21) u85 85),(R u8 Z782 8)⟩,⟨Z1541,Z5085,Z1541,Z1541⟩,⟨Z2370,(R (R Z6406 u21 21) u85 85),Z2370,Z2370⟩,⟨(R u121 Z2980 121),(R Z7121 u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3234,(R Z7268 u104 104),(R Z139 u68 68)⟩,⟨Z1014,Z4208,(R Z7735 u98 98),Z1014⟩,⟨Z1813,Z5296,Z1813,Z1813⟩,⟨Z2564,(R Z6760 u68 68),Z2564,Z2564⟩⟩,⟨⟨Z509,Z3412,Z7406,Z509⟩,⟨Z1232,Z4480,(R Z7822 u108 108),Z1232⟩,⟨(R u37 Z1969 37),Z5675,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2697,(R (R Z6829 u68 68) u98 98),Z2697,Z2697⟩⟩,⟨⟨(R u70 Z699 70),Z3641,(R Z7504 u104 104),(R u70 Z699 70)⟩,⟨(R u91 Z1425 91),Z4728,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2229,(R Z5869 u120 120),Z2229,Z2229⟩,⟨Z2872,Z7065,Z2872,Z2872⟩⟩,⟨⟨Z815,Z3841,(R (R (R Z7607 u21 21) u85 85) u104 104),Z815⟩,⟨(R u27 Z1565 27),Z5124,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2406,(R Z6464 u104 104),Z2406,Z2406⟩,⟨Z3076,(R Z7147 u104 104),Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z300,Z3265,(R Z7300 u108 108),Z300⟩,⟨Z1110,Z4276,(R Z7754 u98 98),Z1110⟩,⟨Z1831,Z5361,Z1831,Z1831⟩,⟨Z2613,(R Z6777 u68 68),Z2613,Z2613⟩⟩,⟨⟨Z574,Z3460,(R Z7427 u108 108),Z574⟩,⟨Z1329,Z4544,Z1329,Z1329⟩,⟨(R u8 Z2029 8),Z5737,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2767,(R Z6851 u68 68),Z2767,Z2767⟩⟩,⟨⟨Z720,Z3696,(R Z7543 u104 104),Z720⟩,⟨(R Z1499 u85 85),(R Z5025 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u37 Z2278 37),(R Z5994 u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2931 121),(R (R Z7082 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z885,Z3880,(R (R Z7630 u21 21) u85 85),Z885⟩,⟨Z1620,(R Z5153 u120 120),Z1620,Z1620⟩,⟨Z2434,(R Z6560 u98 98),Z2434,Z2434⟩,⟨(R u121 Z3136 121),Z7171,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3182,(R (R Z7218 u21 21) u85 85),(R u65 Z23 65)⟩,⟨Z931,Z4092,(R Z7661 u104 104),Z931⟩,⟨Z1651,Z5181,Z1651,Z1651⟩,⟨Z2455,Z6676,Z2455,Z2455⟩⟩,⟨⟨(R u8 (R Z377 u6 6) 8),Z3288,Z7338,(R u8 (R Z377 u6 6) 8)⟩,⟨Z1184,Z4368,Z7784,Z1184⟩,⟨(R u37 Z1885 37),Z5417,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2654,(R Z6797 u68 68),Z2654,Z2654⟩⟩,⟨⟨Z618,Z3568,(R Z7465 u104 104),Z618⟩,⟨(R u91 Z1380 91),Z4616,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2138,Z5776,Z2138,Z2138⟩,⟨Z2812,(R Z6872 u68 68),Z2812,Z2812⟩⟩,⟨⟨Z765,Z3764,(R (R Z7575 u21 21) u85 85),Z765⟩,⟨Z1521,Z5071,Z1521,Z1521⟩,⟨Z2345,Z6288,Z2345,Z2345⟩,⟨(R u57 Z2952 57),(R (R Z7105 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3203,(R Z7238 u98 98),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z980 91),Z4160,(R Z7691 u98 98),(R u91 Z980 91)⟩,⟨Z1734,Z5205,Z1734,Z1734⟩,⟨(R u121 Z2525 121),(R Z6748 u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z481,(R Z3316 u120 120),(R Z7377 u108 108),Z481⟩,⟨Z1210,Z4432,(R Z7805 u104 104),Z1210⟩,⟨(R u37 Z1908 37),Z5588,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2676,(R (R (R Z6814 u21 21) u68 68) u85 85),Z2676,Z2676⟩⟩,⟨⟨Z672,Z3614,Z7488,Z672⟩,⟨(R u27 Z1397 27),Z4684,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2209,Z5821,Z2209,Z2209⟩,⟨Z2858,Z7048,Z2858,Z2858⟩⟩,⟨⟨(R u8 Z786 8),Z3820,(R (R (R Z7591 u21 21) u85 85) u98 98),(R u8 Z786 8)⟩,⟨Z1545,(R Z5098 u120 120),Z1545,Z1545⟩,⟨Z2377,(R (R (R Z6419 u21 21) u85 85) u104 104),Z2377,Z2377⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7128 u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3241,(R Z7272 u108 108),(R u8 Z160 8)⟩,⟨Z1026,Z4228,(R Z7740 u98 98),Z1026⟩,⟨Z1819,Z5314,Z1819,Z1819⟩,⟨Z2574,(R Z6765 u68 68),Z2574,Z2574⟩⟩,⟨⟨(R u27 Z518 27),Z3418,(R (R (R Z7413 u21 21) u85 85) u98 98),(R u27 Z518 27)⟩,⟨(R (R Z1251 u72 72) u120 120),Z4496,(R Z7830 u108 108),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u37 Z1973 37),(R Z5683 u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u37 Z2703 37),(R (R Z6839 u68 68) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u70 Z705 70),Z3647,Z7509,(R u70 Z705 70)⟩,⟨(R u91 Z1429 91),Z4972,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2233,(R Z5958 u68 68),Z2233,Z2233⟩,⟨Z2876,(R (R Z7069 u21 21) u85 85),Z2876,Z2876⟩⟩,⟨⟨(R Z824 u72 72),Z3860,(R (R (R Z7611 u21 21) u85 85) u104 104),(R Z824 u72 72)⟩,⟨(R u91 Z1580 91),Z5131,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2415,Z6476,Z2415,Z2415⟩,⟨(R Z3099 u108 108),(R Z7151 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨Z346,Z3269,(R Z7313 u108 108),Z346⟩,⟨Z1134,Z4292,(R Z7761 u98 98),Z1134⟩,⟨Z1835,Z5379,Z1835,Z1835⟩,⟨Z2626,(R Z6781 u68 68),Z2626,Z2626⟩⟩,⟨⟨Z580,Z3475,Z7432,Z580⟩,⟨Z1347,Z4556,Z1347,Z1347⟩,⟨(R u57 Z2067 57),Z5750,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2775,(R (R (R Z6856 u68 68) u104 104) u108 108),Z2775,Z2775⟩⟩,⟨⟨Z728,Z3716,(R Z7549 u108 108),Z728⟩,⟨Z1503,Z5033,Z1503,Z1503⟩,⟨(R u101 Z2304 101),(R Z6008 u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2935 121),(R Z7087 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z897,Z3884,Z7638,Z897⟩,⟨Z1627,(R Z5161 u120 120),Z1627,Z1627⟩,⟨Z2438,Z6580,Z2438,Z2438⟩,⟨(R u121 Z3143 121),Z7188,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3158,(R Z7194 u104 104),(R u1 Z5 1)⟩,⟨Z908,Z3930,(R Z7647 u98 98),Z908⟩,⟨Z1632,(R Z5168 u120 120),Z1632,Z1632⟩,⟨Z2444,(R Z6612 u104 104),Z2444,Z2444⟩⟩,⟨⟨(R Z352 u69 69),Z3274,(R (R (R Z7324 u21 21) u85 85) u104 104),(R Z352 u69 69)⟩,⟨(R u70 Z1140 70),Z4312,(R Z7767 u98 98),(R u70 Z1140 70)⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z5401,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2641,(R (R Z6786 u68 68) u108 108),Z2641,Z2641⟩⟩,⟨⟨Z589,Z3512,(R Z7447 u98 98),Z589⟩,⟨Z1356,(R Z4576 u120 120),Z1356,Z1356⟩,⟨(R u121 Z2102 121),Z5759,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2797,(R (R Z6861 u68 68) u104 104),Z2797,Z2797⟩⟩,⟨⟨Z749,Z3743,Z7563,Z749⟩,⟨Z1508,(R Z5052 u120 120),Z1508,Z1508⟩,⟨(R u101 Z2316 101),(R Z6138 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2941 121),Z7093,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3192,(R (R Z7223 u21 21) u85 85),(R u65 Z32 65)⟩,⟨Z936,Z4112,(R Z7667 u108 108),Z936⟩,⟨Z1656,Z5186,Z1656,Z1656⟩,⟨Z2464,(R (R (R Z6735 u21 21) u68 68) u85 85),Z2464,Z2464⟩⟩,⟨⟨(R u65 Z437 65),Z3297,(R (R Z7354 u98 98) u104 104),(R u65 Z437 65)⟩,⟨(R Z1197 u85 85),Z4388,Z7791,(R Z1197 u85 85)⟩,⟨(R u101 Z1892 101),(R Z5490 u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2659,(R Z6803 u68 68),Z2659,Z2659⟩⟩,⟨⟨Z642,Z3575,Z7474,Z642⟩,⟨(R u91 Z1385 91),Z4640,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z5784 u120 120),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2827,(R Z6878 u68 68),Z2827,Z2827⟩⟩,⟨⟨Z773,Z3784,(R (R (R Z7580 u21 21) u85 85) u104 104),Z773⟩,⟨Z1534,Z5076,Z1534,Z1534⟩,⟨Z2353,(R Z6319 u104 104),Z2353,Z2353⟩,⟨(R u121 Z2973 121),Z7112,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3208,(R Z7253 u98 98),(R u1 Z101 1)⟩,⟨Z1002,Z4180,Z7702,Z1002⟩,⟨Z1773,Z5256,Z1773,Z1773⟩,⟨Z2548,(R Z6753 u68 68),Z2548,Z2548⟩⟩,⟨⟨Z498,Z3339,(R (R Z7398 u21 21) u85 85),Z498⟩,⟨(R u8 Z1218 8),Z4452,(R Z7810 u104 104),(R u8 Z1218 8)⟩,⟨(R u101 (R u70 Z1940 70) 101),(R Z5649 u120 120),(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,⟨Z2687,(R Z6820 u68 68),Z2687,Z2687⟩⟩,⟨⟨Z681,Z3619,(R (R (R Z7494 u21 21) u85 85) u108 108),Z681⟩,⟨(R u27 Z1402 27),Z4704,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2221 u108 108),(R Z5849 u120 120),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2864,Z7056,Z2864,Z2864⟩⟩,⟨⟨(R u8 Z797 8),Z3828,(R (R (R Z7596 u21 21) u85 85) u98 98),(R u8 Z797 8)⟩,⟨Z1552,(R Z5111 u120 120),Z1552,Z1552⟩,⟨Z2382,(R (R Z6438 u21 21) u85 85),Z2382,Z2382⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7135 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3257,Z7285,(R u70 Z290 70)⟩,⟨(R Z1038 u68 68),Z4248,(R (R Z7745 u98 98) u104 104),(R Z1038 u68 68)⟩,⟨Z1824,Z5330,Z1824,Z1824⟩,⟨(R Z2588 u98 98),(R Z6770 u68 68),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u91 Z550 91),Z3437,(R (R Z7418 u21 21) u85 85),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4516,Z7849,(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z1998 101),Z5705,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u101 Z2740 101),(R (R Z6844 u68 68) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u70 Z711 70),Z3668,(R Z7525 u98 98),(R u70 Z711 70)⟩,⟨(R Z1469 u21 21),Z5013,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2239,(R (R (R Z5978 u21 21) u68 68) u85 85),Z2239,Z2239⟩,⟨Z2881,(R Z7075 u108 108),Z2881,Z2881⟩⟩,⟨⟨(R u1 Z840 1),Z3866,(R (R Z7620 u21 21) u85 85),(R u1 Z840 1)⟩,⟨(R u91 Z1591 91),Z5136,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2421,Z6528,Z2421,Z2421⟩,⟨Z3105,Z7159,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3174,(R Z7205 u98 98),(R u1 Z12 1)⟩,⟨Z918,Z4064,(R Z7651 u98 98),Z918⟩,⟨Z1643,Z5173,Z1643,Z1643⟩,⟨Z2448,(R Z6620 u104 104),Z2448,Z2448⟩⟩,⟨⟨(R u8 Z361 8),Z3278,(R (R Z7329 u21 21) u85 85),(R u8 Z361 8)⟩,⟨Z1158,Z4332,(R Z7772 u104 104),Z1158⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z5405,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2647,(R Z6790 u68 68),Z2647,Z2647⟩⟩,⟨⟨Z603,Z3539,(R Z7451 u98 98),Z603⟩,⟨(R u27 Z1364 27),Z4592,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2126,Z5763,Z2126,Z2126⟩,⟨(R Z2803 u120 120),(R (R Z6865 u68 68) u108 108),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z754,Z3750,(R (R (R Z7568 u21 21) u85 85) u98 98),Z754⟩,⟨Z1512,Z5061,Z1512,Z1512⟩,⟨Z2325,(R Z6206 u108 108),Z2325,Z2325⟩,⟨(R u121 Z2945 121),(R (R Z7098 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3196,Z7229,(R u1 Z37 1)⟩,⟨(R u91 Z964 91),Z4128,Z7674,(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5190,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6739 u68 68),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨Z455,Z3306,(R (R Z7370 u104 104) u108 108),Z455⟩,⟨Z1201,Z4404,(R (R Z7798 u104 104) u108 108),Z1201⟩,⟨(R u101 Z1898 101),(R Z5504 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2663,(R (R (R Z6807 u21 21) u68 68) u85 85),Z2663,Z2663⟩⟩,⟨⟨Z650,Z3589,Z7478,Z650⟩,⟨(R u91 Z1390 91),Z4656,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2169 u98 98) u108 108),Z5796,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2845,Z7038,Z2845,Z2845⟩⟩,⟨⟨Z777,Z3799,(R (R Z7584 u21 21) u85 85),Z777⟩,⟨Z1538,Z5082,Z1538,Z1538⟩,⟨Z2365,(R Z6362 u98 98),Z2365,Z2365⟩,⟨(R u121 Z2977 121),Z7116,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3219,(R (R Z7265 u104 104) u108 108),(R u65 Z127 65)⟩,⟨Z1011,Z4192,Z7728,Z1011⟩,⟨Z1799,Z5282,Z1799,Z1799⟩,⟨Z2560,(R (R Z6757 u68 68) u108 108),Z2560,Z2560⟩⟩,⟨⟨Z506,Z3382,(R Z7403 u104 104),Z506⟩,⟨Z1223,Z4468,(R Z7815 u104 104),Z1223⟩,⟨(R u37 Z1960 37),Z5670,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2694 u120 120),(R Z6825 u68 68),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z690,Z3635,(R (R Z7500 u21 21) u85 85),Z690⟩,⟨(R u91 Z1422 91),(R Z4717 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2226,Z5854,Z2226,Z2226⟩,⟨Z2869,Z7062,Z2869,Z2869⟩⟩,⟨⟨Z809,Z3833,(R (R Z7602 u21 21) u85 85),Z809⟩,⟨(R u27 Z1559 27),Z5117,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2401,(R (R Z6448 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3073,Z7142,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z296 u69 69) 70) u72 72),Z3262,Z7296,(R (R u70 (R Z296 u69 69) 70) u72 72)⟩,⟨Z1095,Z4264,(R (R Z7750 u98 98) u108 108),Z1095⟩,⟨Z1828,Z5356,Z1828,Z1828⟩,⟨(R Z2593 u98 98),(R Z6774 u68 68),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z560,Z3446,(R (R Z7422 u21 21) u85 85),Z560⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4532,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u8 Z2020 8),(R Z5734 u120 120),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2758,(R (R Z6848 u68 68) u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u70 Z715 70),Z3691,(R (R Z7539 u104 104) u108 108),(R u70 Z715 70)⟩,⟨(R Z1495 u85 85),Z5021,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2243,(R Z5988 u68 68),Z2243,Z2243⟩,⟨(R u57 Z2916 57),Z7079,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z878 u85 85),Z3875,(R (R Z7624 u21 21) u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1598 91),Z5150,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2431,(R (R Z6542 u98 98) u108 108),Z2431,Z2431⟩,⟨(R u57 Z3116 57),Z7168,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3179,Z7213,(R u65 Z19 65)⟩,⟨Z927,Z4080,Z7658,Z927⟩,⟨Z1648,Z5177,Z1648,Z1648⟩,⟨Z2452,(R Z6630 u108 108),Z2452,Z2452⟩⟩,⟨⟨(R u8 Z371 8),Z3282,(R Z7335 u104 104),(R u8 Z371 8)⟩,⟨Z1181,(R Z4356 u120 120),(R Z7778 u108 108),Z1181⟩,⟨(R u37 Z1877 37),(R Z5413 u120 120),(R u37 Z1877 37),(R u37 Z1877 37)⟩,⟨Z2651,(R Z6794 u68 68),Z2651,Z2651⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3563,(R Z7462 u104 104),(R (R Z615 u68 68) u108 108)⟩,⟨(R u27 Z1377 27),Z4604,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2132,Z5771,Z2132,Z2132⟩,⟨Z2807,(R Z6869 u68 68),Z2807,Z2807⟩⟩,⟨⟨Z760,Z3760,(R (R Z7572 u21 21) u85 85),Z760⟩,⟨Z1516,Z5067,Z1516,Z1516⟩,⟨Z2340,(R Z6256 u98 98),Z2340,Z2340⟩,⟨(R u57 Z2949 57),(R (R Z7102 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3200,Z7233,(R u1 Z44 1)⟩,⟨(R u91 Z973 91),Z4148,Z7683,(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5199,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6743 u68 68),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨Z475,Z3313,(R Z7374 u104 104),Z475⟩,⟨(R u8 Z1207 8),Z4420,(R (R Z7802 u104 104) u108 108),(R u8 Z1207 8)⟩,⟨Z1905,Z5569,Z1905,Z1905⟩,⟨Z2667,(R (R (R (R Z6811 u21 21) u68 68) u85 85) u108 108),Z2667,Z2667⟩⟩,⟨⟨(R Z669 u69 69),Z3603,Z7483,(R Z669 u69 69)⟩,⟨Z1394,Z4672,Z1394,Z1394⟩,⟨Z2193,(R Z5812 u120 120),Z2193,Z2193⟩,⟨(R Z2855 u120 120),(R Z7045 u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z783,Z3814,(R (R (R Z7588 u21 21) u85 85) u98 98),Z783⟩,⟨Z1542,Z5086,Z1542,Z1542⟩,⟨Z2371,(R (R (R Z6410 u21 21) u85 85) u98 98),Z2371,Z2371⟩,⟨(R u121 Z2981 121),Z7122,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3236,(R Z7269 u104 104),(R u8 Z147 8)⟩,⟨Z1015,Z4212,(R Z7737 u98 98),Z1015⟩,⟨Z1814,(R Z5307 u120 120),Z1814,Z1814⟩,⟨Z2567,(R Z6761 u68 68),Z2567,Z2567⟩⟩,⟨⟨Z510,Z3413,Z7410,Z510⟩,⟨Z1238,Z4484,(R Z7824 u108 108),Z1238⟩,⟨(R u37 Z1970 37),(R Z5676 u120 120),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2698 u120 120),(R Z6830 u68 68),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z700,Z3642,(R Z7505 u108 108),Z700⟩,⟨(R u91 Z1426 91),Z4732,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2230,(R Z5870 u120 120),Z2230,Z2230⟩,⟨Z2873,Z7066,Z2873,Z2873⟩⟩,⟨⟨Z816,Z3854,(R (R (R Z7608 u21 21) u85 85) u104 104),Z816⟩,⟨(R u27 Z1566 27),Z5125,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2407,Z6470,Z2407,Z2407⟩,⟨Z3077,(R Z7148 u104 104),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3266,Z7306,(R u8 Z308 8)⟩,⟨Z1113,Z4280,(R Z7755 u98 98),Z1113⟩,⟨Z1832,Z5376,Z1832,Z1832⟩,⟨Z2616,(R Z6778 u68 68),Z2616,Z2616⟩⟩,⟨⟨Z576,Z3463,Z7428,Z576⟩,⟨Z1330,Z4548,Z1330,Z1330⟩,⟨(R u8 Z2030 8),(R Z5747 u120 120),(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2768,(R Z6853 u68 68),Z2768,Z2768⟩⟩,⟨⟨Z724,Z3708,(R Z7544 u104 104),Z724⟩,⟨Z1500,Z5026,Z1500,Z1500⟩,⟨(R u37 Z2285 37),(R Z5996 u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2932 121),Z7083,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z887,Z3881,(R (R Z7631 u21 21) u85 85),Z887⟩,⟨Z1621,Z5155,Z1621,Z1621⟩,⟨Z2435,(R Z6564 u98 98),Z2435,Z2435⟩,⟨(R u121 Z3137 121),(R (R Z7175 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3184,(R (R (R Z7219 u21 21) u85 85) u104 104),(R u65 Z25 65)⟩,⟨Z932,Z4096,(R Z7662 u104 104),Z932⟩,⟨Z1652,Z5182,Z1652,Z1652⟩,⟨Z2456,(R Z6731 u68 68),Z2456,Z2456⟩⟩,⟨⟨Z406,Z3291,Z7340,Z406⟩,⟨Z1193,Z4372,Z7785,Z1193⟩,⟨(R u37 Z1888 37),Z5433,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2655,(R (R Z6798 u68 68) u104 104),Z2655,Z2655⟩⟩,⟨⟨Z621,Z3569,(R Z7466 u104 104),Z621⟩,⟨(R u91 Z1381 91),Z4620,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2140,Z5777,Z2140,Z2140⟩,⟨Z2813,(R Z6873 u68 68),Z2813,Z2813⟩⟩,⟨⟨Z768,Z3775,(R (R Z7576 u21 21) u85 85),Z768⟩,⟨Z1526,Z5072,Z1526,Z1526⟩,⟨Z2348,(R (R Z6298 u21 21) u85 85),Z2348,Z2348⟩,⟨(R u57 Z2953 57),(R Z7108 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3204,Z7244,(R u65 Z69 65)⟩,⟨(R u91 Z982 91),Z4164,(R Z7696 u98 98),(R u91 Z982 91)⟩,⟨Z1735,Z5206,Z1735,Z1735⟩,⟨(R u121 Z2529 121),(R Z6749 u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z484,Z3317,(R Z7378 u108 108),Z484⟩,⟨(R u8 Z1211 8),Z4436,(R Z7806 u104 104),(R u8 Z1211 8)⟩,⟨(R u37 Z1910 37),Z5608,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2677,(R (R (R Z6815 u21 21) u68 68) u85 85),Z2677,Z2677⟩⟩,⟨⟨Z674,Z3615,(R (R Z7489 u21 21) u85 85),Z674⟩,⟨(R u27 Z1398 27),Z4688,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2214,Z5841,Z2214,Z2214⟩,⟨Z2860,Z7050,Z2860,Z2860⟩⟩,⟨⟨Z789,Z3822,(R (R (R Z7592 u21 21) u85 85) u98 98),Z789⟩,⟨Z1546,Z5103,Z1546,Z1546⟩,⟨Z2378,(R (R (R Z6420 u21 21) u85 85) u104 104),Z2378,Z2378⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7129 u98 98) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨Z161,Z3245,(R Z7275 u108 108),Z161⟩,⟨Z1028,Z4232,(R (R (R Z7741 u98 98) u104 104) u108 108),Z1028⟩,⟨Z1820,Z5315,Z1820,Z1820⟩,⟨Z2578,(R (R (R Z6766 u21 21) u68 68) u85 85),Z2578,Z2578⟩⟩,⟨⟨(R u27 Z522 27),Z3420,(R (R Z7414 u21 21) u85 85),(R u27 Z522 27)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z4500 u120 120),Z7835,(R (R Z1252 u72 72) u120 120)⟩,⟨(R u37 Z1974 37),(R Z5689 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 Z2729 101),(R (R (R Z6840 u68 68) u98 98) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u70 Z706 70),Z3661,Z7510,(R u70 Z706 70)⟩,⟨(R u91 Z1430 91),Z4984,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2234,(R Z5962 u68 68),Z2234,Z2234⟩,⟨Z2877,Z7070,Z2877,Z2877⟩⟩,⟨⟨(R Z827 u72 72),Z3861,(R (R (R Z7612 u21 21) u85 85) u108 108),(R Z827 u72 72)⟩,⟨(R u91 Z1584 91),Z5132,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2416,Z6486,Z2416,Z2416⟩,⟨Z3100,(R Z7152 u108 108),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3270,Z7319,(R (R Z347 u69 69) u72 72)⟩,⟨(R u70 Z1135 70),Z4296,(R Z7763 u98 98),(R u70 Z1135 70)⟩,⟨Z1836,Z5380,Z1836,Z1836⟩,⟨Z2627,(R Z6782 u68 68),Z2627,Z2627⟩⟩,⟨⟨Z583,Z3495,(R Z7434 u98 98),Z583⟩,⟨Z1351,Z4560,Z1351,Z1351⟩,⟨(R u57 Z2080 57),Z5751,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2776,(R (R Z6857 u68 68) u104 104),Z2776,Z2776⟩⟩,⟨⟨Z733,Z3722,(R Z7550 u108 108),Z733⟩,⟨Z1504,(R Z5038 u120 120),Z1504,Z1504⟩,⟨(R u101 Z2307 101),(R Z6020 u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2936 121),(R Z7088 u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z898,Z3886,(R Z7643 u98 98),Z898⟩,⟨Z1628,Z5162,Z1628,Z1628⟩,⟨Z2439,Z6590,Z2439,Z2439⟩,⟨(R u121 Z3144 121),(R (R Z7189 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3160,Z7198,(R u1 Z6 1)⟩,⟨Z909,Z4052,(R Z7648 u98 98),Z909⟩,⟨Z1640,Z5169,Z1640,Z1640⟩,⟨Z2445,(R Z6614 u104 104),Z2445,Z2445⟩⟩,⟨⟨(R u8 Z358 8),Z3275,(R (R Z7326 u21 21) u85 85),(R u8 Z358 8)⟩,⟨(R u70 Z1141 70),Z4316,(R (R Z7769 u104 104) u108 108),(R u70 Z1141 70)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z5402,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2642,(R Z6787 u68 68),Z2642,Z2642⟩⟩,⟨⟨Z590,Z3515,(R Z7448 u98 98),Z590⟩,⟨Z1357,Z4580,Z1357,Z1357⟩,⟨(R u121 Z2106 121),Z5760,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2800 u120 120),(R (R Z6862 u68 68) u104 104),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z751,Z3745,Z7564,Z751⟩,⟨Z1509,(R Z5053 u120 120),Z1509,Z1509⟩,⟨(R u101 Z2317 101),Z6148,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2942 121),(R (R Z7095 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3193,(R (R Z7224 u21 21) u85 85),(R u65 Z33 65)⟩,⟨(R u27 Z941 27),Z4116,(R Z7668 u108 108),(R u27 Z941 27)⟩,⟨Z1657,(R Z5187 u120 120),Z1657,Z1657⟩,⟨Z2465,(R Z6736 u68 68),Z2465,Z2465⟩⟩,⟨⟨(R u65 Z443 65),Z3300,(R Z7356 u98 98),(R u65 Z443 65)⟩,⟨(R Z1198 u85 85),Z4392,Z7794,(R Z1198 u85 85)⟩,⟨(R u101 Z1894 101),Z5491,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2660,(R Z6804 u68 68),Z2660,Z2660⟩⟩,⟨⟨Z643,Z3577,Z7475,Z643⟩,⟨(R u91 Z1387 91),Z4644,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2166 u108 108),(R Z5785 u120 120),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2829,(R Z6881 u68 68),Z2829,Z2829⟩⟩,⟨⟨Z774,Z3786,(R (R (R Z7581 u21 21) u85 85) u108 108),Z774⟩,⟨Z1535,Z5078,Z1535,Z1535⟩,⟨Z2354,(R Z6320 u104 104),Z2354,Z2354⟩,⟨(R u121 Z2974 121),Z7113,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3209,(R Z7254 u98 98),(R u1 Z103 1)⟩,⟨Z1003,Z4181,Z7703,Z1003⟩,⟨Z1786,Z5268,Z1786,Z1786⟩,⟨Z2553,(R (R Z6754 u68 68) u98 98),Z2553,Z2553⟩⟩,⟨⟨Z499,Z3341,Z7399,Z499⟩,⟨Z1219,(R Z4456 u120 120),(R Z7811 u104 104),Z1219⟩,⟨(R u101 (R u70 Z1941 70) 101),Z5663,(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨Z2688,(R (R Z6821 u68 68) u104 104),Z2688,Z2688⟩⟩,⟨⟨Z683,Z3620,(R (R Z7495 u21 21) u85 85),Z683⟩,⟨(R u27 Z1403 27),Z4708,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2222,Z5850,Z2222,Z2222⟩,⟨Z2865,Z7057,Z2865,Z2865⟩⟩,⟨⟨Z800,Z3829,(R (R (R Z7597 u21 21) u85 85) u104 104),Z800⟩,⟨Z1553,Z5112,Z1553,Z1553⟩,⟨Z2388,(R (R Z6440 u21 21) u85 85),Z2388,Z2388⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7137 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3258,Z7290,(R u70 Z293 70)⟩,⟨(R Z1039 u68 68),Z4252,(R (R Z7746 u98 98) u104 104),(R Z1039 u68 68)⟩,⟨Z1825,Z5342,Z1825,Z1825⟩,⟨(R Z2590 u98 98),(R (R Z6771 u68 68) u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u91 Z554 91),Z3439,(R (R Z7419 u21 21) u85 85),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4520,Z7850,(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1999 101),Z5708,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2748 u85 85),(R (R Z6845 u68 68) u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u70 Z712 70),Z3670,(R Z7528 u98 98),(R u70 Z712 70)⟩,⟨Z1470,Z5014,Z1470,Z1470⟩,⟨Z2240,(R (R (R Z5979 u21 21) u68 68) u85 85),Z2240,Z2240⟩,⟨Z2884,Z7076,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z859 65),Z3868,(R (R Z7621 u21 21) u85 85),(R u65 Z859 65)⟩,⟨(R u91 Z1592 91),Z5137,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2427,(R Z6536 u98 98),Z2427,Z2427⟩,⟨(R u57 Z3106 57),Z7161,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3175,(R Z7207 u104 104),(R u1 Z15 1)⟩,⟨Z920,Z4068,(R Z7652 u104 104),Z920⟩,⟨Z1644,(R Z5174 u120 120),Z1644,Z1644⟩,⟨Z2449,(R Z6622 u104 104),Z2449,Z2449⟩⟩,⟨⟨(R u8 Z362 8),Z3279,(R (R Z7330 u21 21) u85 85),(R u8 Z362 8)⟩,⟨(R Z1170 u21 21),Z4340,(R Z7773 u104 104),(R Z1170 u21 21)⟩,⟨(R u37 Z1873 37),(R Z5408 u120 120),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2648,(R Z6791 u68 68),Z2648,Z2648⟩⟩,⟨⟨(R Z612 u68 68),Z3540,Z7455,(R Z612 u68 68)⟩,⟨(R u27 Z1365 27),Z4593,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2128,(R Z5764 u120 120),Z2128,Z2128⟩,⟨Z2804,(R (R Z6866 u68 68) u108 108),Z2804,Z2804⟩⟩,⟨⟨Z755,Z3754,(R (R Z7569 u21 21) u85 85),Z755⟩,⟨Z1513,Z5064,Z1513,Z1513⟩,⟨Z2329,Z6210,Z2329,Z2329⟩,⟨Z2946,(R (R (R Z7099 u21 21) u85 85) u104 104),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3197,(R Z7230 u104 104),(R u1 Z38 1)⟩,⟨(R u91 Z967 91),Z4136,Z7676,(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5191,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6740 u68 68) u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨Z459,Z3309,(R Z7371 u104 104),Z459⟩,⟨Z1202,(R Z4408 u120 120),(R (R Z7799 u104 104) u108 108),Z1202⟩,⟨(R u101 Z1899 101),(R Z5505 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2664,(R (R (R (R Z6808 u21 21) u68 68) u85 85) u98 98),Z2664,Z2664⟩⟩,⟨⟨(R Z665 u69 69),Z3591,Z7480,(R Z665 u69 69)⟩,⟨(R u91 Z1391 91),(R Z4660 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2170,Z5799,Z2170,Z2170⟩,⟨Z2850,(R (R Z7040 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨(R u8 Z779 8),Z3810,(R (R Z7585 u21 21) u85 85),(R u8 Z779 8)⟩,⟨Z1539,Z5083,Z1539,Z1539⟩,⟨Z2367,(R Z6370 u104 104),Z2367,Z2367⟩,⟨(R u121 Z2978 121),(R Z7118 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3220,(R Z7266 u104 104),(R u65 Z129 65)⟩,⟨Z1012,Z4200,(R (R Z7733 u98 98) u104 104),Z1012⟩,⟨Z1801,Z5283,Z1801,Z1801⟩,⟨Z2562,(R Z6758 u68 68),Z2562,Z2562⟩⟩,⟨⟨Z507,Z3385,(R Z7404 u108 108),Z507⟩,⟨Z1228,Z4472,(R Z7816 u104 104),Z1228⟩,⟨(R u37 Z1961 37),Z5673,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2695 u120 120),(R Z6826 u68 68),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z697 u6 6),Z3637,(R Z7502 u98 98),(R Z697 u6 6)⟩,⟨(R u91 Z1423 91),(R Z4720 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2227,(R Z5857 u120 120),Z2227,Z2227⟩,⟨Z2870,Z7063,Z2870,Z2870⟩⟩,⟨⟨Z810,Z3835,(R (R (R (R Z7605 u21 21) u85 85) u104 104) u108 108),Z810⟩,⟨(R u27 Z1560 27),Z5121,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2403,(R Z6454 u98 98),Z2403,Z2403⟩,⟨Z3074,(R (R Z7145 u104 104) u108 108),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u72 72),Z3263,(R Z7297 u98 98),(R (R u70 (R Z297 u69 69) 70) u72 72)⟩,⟨Z1106,Z4268,(R (R Z7751 u98 98) u108 108),Z1106⟩,⟨Z1829,(R Z5359 u120 120),Z1829,Z1829⟩,⟨Z2594,(R Z6775 u68 68),Z2594,Z2594⟩⟩,⟨⟨Z565,Z3449,(R Z7424 u98 98),Z565⟩,⟨Z1307,Z4536,Z1307,Z1307⟩,⟨(R u8 Z2021 8),Z5735,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2764,(R (R Z6849 u68 68) u108 108),Z2764,Z2764⟩⟩,⟨⟨Z716,Z3692,(R Z7540 u104 104),Z716⟩,⟨Z1496,Z5022,Z1496,Z1496⟩,⟨Z2245,(R (R Z5989 u68 68) u98 98),Z2245,Z2245⟩,⟨(R u57 Z2929 57),Z7080,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z883,Z3876,(R (R Z7625 u21 21) u85 85),Z883⟩,⟨Z1603,Z5151,Z1603,Z1603⟩,⟨Z2432,(R Z6548 u98 98),Z2432,Z2432⟩,⟨(R u57 Z3118 57),Z7169,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3180,(R (R Z7215 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z929,Z4084,Z7659,Z929⟩,⟨Z1649,Z5178,Z1649,Z1649⟩,⟨Z2453,(R Z6648 u108 108),Z2453,Z2453⟩⟩,⟨⟨(R u8 Z372 8),Z3283,(R Z7336 u108 108),(R u8 Z372 8)⟩,⟨Z1182,Z4360,(R Z7781 u108 108),Z1182⟩,⟨(R u37 Z1879 37),(R Z5414 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2652,(R Z6795 u68 68),Z2652,Z2652⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3564,(R Z7463 u104 104),(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1378 91),(R Z4608 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2135,Z5774,Z2135,Z2135⟩,⟨Z2808,(R Z6870 u68 68),Z2808,Z2808⟩⟩,⟨⟨Z761,Z3762,(R (R Z7573 u21 21) u85 85),Z761⟩,⟨Z1518,(R Z5069 u120 120),Z1518,Z1518⟩,⟨Z2341,(R Z6262 u104 104),Z2341,Z2341⟩,⟨(R u57 Z2950 57),(R (R Z7103 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3201,Z7236,(R u1 Z45 1)⟩,⟨(R u91 Z977 91),Z4152,Z7685,(R u91 Z977 91)⟩,⟨Z1726,Z5201,Z1726,Z1726⟩,⟨(R u57 Z2490 57),(R Z6745 u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z478,(R Z3314 u120 120),(R Z7375 u104 104),Z478⟩,⟨Z1208,Z4424,(R Z7803 u104 104),Z1208⟩,⟨(R u37 Z1906 37),Z5570,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2670,(R (R (R Z6812 u21 21) u68 68) u85 85),Z2670,Z2670⟩⟩,⟨⟨(R Z670 u69 69),Z3604,Z7486,(R Z670 u69 69)⟩,⟨(R u27 Z1395 27),Z4676,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2194,Z5814,Z2194,Z2194⟩,⟨(R Z2856 u120 120),(R Z7046 u108 108),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z784,Z3816,(R (R (R (R Z7589 u21 21) u85 85) u98 98) u104 104),Z784⟩,⟨Z1543,Z5093,Z1543,Z1543⟩,⟨Z2374,(R (R (R Z6412 u21 21) u85 85) u98 98),Z2374,Z2374⟩,⟨(R u121 Z2982 121),Z7124,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3239,(R Z7270 u104 104),(R u8 Z158 8)⟩,⟨Z1016,Z4216,(R Z7738 u98 98),Z1016⟩,⟨Z1817,(R Z5308 u120 120),Z1817,Z1817⟩,⟨Z2568,(R Z6762 u68 68),Z2568,Z2568⟩⟩,⟨⟨Z511,Z3415,(R (R Z7411 u21 21) u85 85),Z511⟩,⟨(R Z1248 u72 72),Z4488,(R Z7826 u108 108),(R Z1248 u72 72)⟩,⟨(R u37 Z1971 37),Z5677,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2699 u120 120),(R Z6833 u68 68),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z701,Z3644,Z7506,Z701⟩,⟨(R u91 Z1427 91),Z4911,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2231,(R Z5871 u120 120),Z2231,Z2231⟩,⟨Z2874,Z7067,Z2874,Z2874⟩⟩,⟨⟨Z819,Z3858,(R (R (R Z7609 u21 21) u85 85) u104 104),Z819⟩,⟨(R u27 Z1571 27),Z5128,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2411,Z6472,Z2411,Z2411⟩,⟨Z3089,(R Z7149 u104 104),Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z326,Z3267,Z7308,Z326⟩,⟨Z1132,Z4284,(R Z7756 u98 98),Z1132⟩,⟨Z1833,Z5377,Z1833,Z1833⟩,⟨Z2618,(R Z6779 u68 68),Z2618,Z2618⟩⟩,⟨⟨Z577,Z3465,Z7430,Z577⟩,⟨Z1331,Z4552,Z1331,Z1331⟩,⟨(R u8 Z2031 8),(R Z5748 u120 120),(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2771,(R Z6854 u68 68),Z2771,Z2771⟩⟩,⟨⟨Z725,Z3713,(R Z7546 u108 108),Z725⟩,⟨Z1501,Z5028,Z1501,Z1501⟩,⟨(R u37 Z2291 37),(R (R Z5998 u68 68) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2933 121),(R Z7085 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z894,Z3882,(R (R Z7632 u21 21) u85 85),Z894⟩,⟨Z1622,Z5158,Z1622,Z1622⟩,⟨Z2436,(R Z6572 u104 104),Z2436,Z2436⟩,⟨(R u121 Z3138 121),Z7176,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3186,(R (R (R Z7220 u21 21) u85 85) u108 108),(R u65 Z26 65)⟩,⟨Z933,Z4100,(R Z7663 u104 104),Z933⟩,⟨Z1653,(R Z5183 u120 120),Z1653,Z1653⟩,⟨Z2458,(R Z6732 u68 68),Z2458,Z2458⟩⟩,⟨⟨(R u1 Z411 1),Z3293,Z7341,(R u1 Z411 1)⟩,⟨Z1194,Z4376,Z7786,Z1194⟩,⟨(R u101 Z1889 101),(R Z5460 u120 120),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2656,(R (R Z6799 u68 68) u108 108),Z2656,Z2656⟩⟩,⟨⟨Z622,Z3570,(R Z7467 u104 104),Z622⟩,⟨(R u91 Z1382 91),Z4624,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2150,(R Z5779 u120 120),Z2150,Z2150⟩,⟨Z2815,(R Z6874 u68 68),Z2815,Z2815⟩⟩,⟨⟨Z770,Z3776,(R (R Z7577 u21 21) u85 85),Z770⟩,⟨Z1530,Z5073,Z1530,Z1530⟩,⟨Z2350,(R (R Z6300 u21 21) u85 85),Z2350,Z2350⟩,⟨(R u57 Z2954 57),Z7109,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨Z88,Z3205,(R (R Z7249 u98 98) u104 104),Z88⟩,⟨Z989,Z4168,(R Z7697 u104 104),Z989⟩,⟨Z1736,(R Z5231 u120 120),Z1736,Z1736⟩,⟨(R u121 Z2532 121),(R Z6750 u68 68),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z485,Z3323,Z7390,Z485⟩,⟨(R u8 Z1213 8),Z4440,(R Z7807 u104 104),(R u8 Z1213 8)⟩,⟨(R u37 Z1911 37),Z5611,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2681,(R (R (R Z6816 u21 21) u68 68) u85 85),Z2681,Z2681⟩⟩,⟨⟨Z675,Z3616,(R (R Z7490 u21 21) u85 85),Z675⟩,⟨(R u27 Z1399 27),Z4692,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2217 u108 108),Z5845,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2861,Z7051,Z2861,Z2861⟩⟩,⟨⟨(R u8 Z791 8),Z3823,(R (R (R Z7593 u21 21) u85 85) u98 98),(R u8 Z791 8)⟩,⟨Z1547,Z5106,Z1547,Z1547⟩,⟨Z2379,(R (R Z6426 u21 21) u85 85),Z2379,Z2379⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7132 u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨Z165,Z3246,Z7279,Z165⟩,⟨Z1033,Z4236,(R (R Z7742 u98 98) u104 104),Z1033⟩,⟨Z1821,Z5316,Z1821,Z1821⟩,⟨Z2580,(R Z6767 u68 68),Z2580,Z2580⟩⟩,⟨⟨(R u27 Z531 27),Z3432,(R (R (R Z7415 u21 21) u85 85) u104 104),(R u27 Z531 27)⟩,⟨(R (R Z1253 u72 72) u120 120),Z4504,Z7836,(R (R Z1253 u72 72) u120 120)⟩,⟨(R u101 Z1995 101),Z5691,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u101 Z2732 101),(R (R (R Z6841 u68 68) u98 98) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z707,Z3663,(R Z7512 u98 98),Z707⟩,⟨Z1446,Z4988,Z1446,Z1446⟩,⟨Z2235,(R Z5968 u68 68),Z2235,Z2235⟩,⟨Z2878,Z7071,Z2878,Z2878⟩⟩,⟨⟨(R Z828 u72 72),Z3862,(R (R (R Z7615 u21 21) u85 85) u108 108),(R Z828 u72 72)⟩,⟨(R u91 Z1585 91),Z5133,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2417,Z6488,Z2417,Z2417⟩,⟨(R Z3101 u108 108),(R Z7153 u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3271,(R (R Z7320 u21 21) u85 85),(R (R Z348 u69 69) u72 72)⟩,⟨Z1136,(R Z4300 u120 120),(R Z7764 u98 98),Z1136⟩,⟨Z1837,Z5383,Z1837,Z1837⟩,⟨Z2630,(R (R Z6783 u68 68) u98 98),Z2630,Z2630⟩⟩,⟨⟨Z585,Z3508,Z7435,Z585⟩,⟨Z1353,Z4564,Z1353,Z1353⟩,⟨(R u121 Z2093 121),Z5752,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2777,(R (R Z6858 u68 68) u104 104),Z2777,Z2777⟩⟩,⟨⟨Z737,Z3726,Z7552,Z737⟩,⟨Z1505,Z5039,Z1505,Z1505⟩,⟨(R u101 Z2310 101),(R (R Z6118 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2937 121),Z7089,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z901,Z3888,(R (R Z7644 u98 98) u104 104),Z901⟩,⟨Z1629,Z5163,Z1629,Z1629⟩,⟨Z2440,Z6592,Z2440,Z2440⟩,⟨(R u121 Z3149 121),Z7190,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3172,Z7199,(R u1 Z9 1)⟩,⟨Z911,Z4056,(R Z7649 u98 98),Z911⟩,⟨Z1641,Z5171,Z1641,Z1641⟩,⟨Z2446,(R Z6616 u104 104),Z2446,Z2446⟩⟩,⟨⟨(R u8 Z359 8),Z3276,(R (R Z7327 u21 21) u85 85),(R u8 Z359 8)⟩,⟨(R Z1143 u85 85),Z4320,(R Z7770 u104 104),(R Z1143 u85 85)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),Z5403,(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2644,(R Z6788 u68 68),Z2644,Z2644⟩⟩,⟨⟨Z591,Z3536,(R Z7449 u98 98),Z591⟩,⟨Z1358,Z4584,Z1358,Z1358⟩,⟨Z2112,Z5761,Z2112,Z2112⟩,⟨(R Z2801 u120 120),(R (R Z6863 u68 68) u108 108),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z752,Z3746,Z7565,Z752⟩,⟨Z1510,Z5057,Z1510,Z1510⟩,⟨(R u101 Z2320 101),(R (R Z6182 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2943 121),(R (R Z7096 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3194,(R (R Z7225 u21 21) u85 85),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z945 27),Z4120,(R Z7671 u108 108),(R u27 Z945 27)⟩,⟨Z1658,(R Z5188 u120 120),Z1658,Z1658⟩,⟨Z2471,(R Z6737 u68 68),Z2471,Z2471⟩⟩,⟨⟨(R u65 Z447 65),Z3302,(R Z7359 u98 98),(R u65 Z447 65)⟩,⟨Z1199,Z4396,Z7795,Z1199⟩,⟨(R u101 Z1895 101),Z5493,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2661,(R Z6805 u68 68),Z2661,Z2661⟩⟩,⟨⟨Z647,Z3578,Z7476,Z647⟩,⟨(R u91 Z1388 91),Z4648,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5789,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2830,(R Z6882 u68 68),Z2830,Z2830⟩⟩,⟨⟨Z775,Z3787,(R (R Z7582 u21 21) u85 85),Z775⟩,⟨Z1536,Z5079,Z1536,Z1536⟩,⟨Z2355,Z6340,Z2355,Z2355⟩,⟨(R u121 Z2975 121),Z7114,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3210,(R Z7257 u104 104),(R u65 Z125 65)⟩,⟨Z1005,Z4184,Z7704,Z1005⟩,⟨Z1787,(R Z5273 u120 120),Z1787,Z1787⟩,⟨Z2554,(R Z6755 u68 68),Z2554,Z2554⟩⟩,⟨⟨Z501,Z3352,Z7400,Z501⟩,⟨(R u8 Z1220 8),Z4460,(R Z7812 u104 104),(R u8 Z1220 8)⟩,⟨Z1958,Z5666,Z1958,Z1958⟩,⟨Z2689,(R (R Z6822 u68 68) u108 108),Z2689,Z2689⟩⟩,⟨⟨Z684,Z3632,(R (R Z7497 u21 21) u85 85),Z684⟩,⟨(R u27 Z1404 27),(R Z4712 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2224,Z5851,Z2224,Z2224⟩,⟨Z2867,(R Z7060 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z806,Z3830,(R (R Z7599 u21 21) u85 85),Z806⟩,⟨(R u27 Z1554 27),Z5113,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2389,(R (R Z6442 u21 21) u85 85),Z2389,Z2389⟩,⟨Z3052,Z7139,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),Z3259,Z7293,(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨(R Z1040 u68 68),Z4256,(R (R Z7747 u98 98) u104 104),(R Z1040 u68 68)⟩,⟨Z1826,Z5353,Z1826,Z1826⟩,⟨(R Z2591 u98 98),(R (R Z6772 u68 68) u108 108),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u91 Z555 91),Z3441,(R (R Z7420 u21 21) u85 85),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4524,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2000 101),Z5711,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2753,(R (R Z6846 u68 68) u98 98),Z2753,Z2753⟩⟩,⟨⟨Z713,Z3689,(R Z7531 u104 104),Z713⟩,⟨Z1476,Z5015,Z1476,Z1476⟩,⟨Z2241,(R (R (R Z5980 u21 21) u68 68) u85 85),Z2241,Z2241⟩,⟨Z2885,Z7077,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z866 65),Z3873,(R (R Z7622 u21 21) u85 85),(R u65 Z866 65)⟩,⟨(R u91 Z1596 91),(R Z5144 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2429,(R (R Z6538 u98 98) u104 104),Z2429,Z2429⟩,⟨(R u57 Z3111 57),Z7162,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3176,(R Z7208 u108 108),(R u1 Z16 1)⟩,⟨Z922,Z4072,(R Z7653 u108 108),Z922⟩,⟨Z1646,Z5175,Z1646,Z1646⟩,⟨Z2450,(R Z6624 u104 104),Z2450,Z2450⟩⟩,⟨⟨(R u8 Z363 8),Z3280,(R Z7333 u98 98),(R u8 Z363 8)⟩,⟨Z1173,Z4344,(R Z7774 u104 104),Z1173⟩,⟨(R u37 Z1875 37),Z5409,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2649,(R Z6792 u68 68),Z2649,Z2649⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3543,Z7458,(R (R Z613 u68 68) u108 108)⟩,⟨(R u27 Z1371 27),Z4596,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2129,Z5765,Z2129,Z2129⟩,⟨(R Z2805 u120 120),(R (R Z6867 u68 68) u108 108),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z758,Z3756,(R (R (R Z7570 u21 21) u85 85) u104 104),Z758⟩,⟨Z1514,Z5065,Z1514,Z1514⟩,⟨Z2330,(R (R Z6242 u21 21) u85 85),Z2330,Z2330⟩,⟨(R u57 Z2947 57),(R (R (R Z7100 u21 21) u85 85) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3198,(R Z7231 u108 108),(R u1 Z39 1)⟩,⟨(R u91 Z970 91),Z4140,Z7680,(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5192,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2485 u104 104),(R (R Z6741 u68 68) u108 108),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z471,(R Z3311 u120 120),(R Z7372 u104 104),Z471⟩,⟨(R u8 Z1204 8),Z4412,(R (R Z7800 u104 104) u108 108),(R u8 Z1204 8)⟩,⟨(R u101 Z1901 101),Z5507,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2665,(R (R (R Z6809 u21 21) u68 68) u85 85),Z2665,Z2665⟩⟩,⟨⟨(R Z666 u69 69),Z3593,Z7481,(R Z666 u69 69)⟩,⟨(R u91 Z1392 91),Z4664,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2175,Z5800,Z2175,Z2175⟩,⟨(R Z2853 u120 120),Z7041,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z780,Z3811,(R (R Z7586 u21 21) u85 85),Z780⟩,⟨Z1540,(R Z5084 u120 120),Z1540,Z1540⟩,⟨Z2368,(R (R Z6402 u21 21) u85 85),Z2368,Z2368⟩,⟨(R u121 Z2979 121),Z7119,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3233,(R Z7267 u104 104),(R u65 Z130 65)⟩,⟨Z1013,Z4204,(R (R Z7734 u98 98) u108 108),Z1013⟩,⟨Z1812,Z5292,Z1812,Z1812⟩,⟨Z2563,(R Z6759 u68 68),Z2563,Z2563⟩⟩,⟨⟨Z508,Z3397,Z7405,Z508⟩,⟨Z1229,Z4476,(R Z7820 u108 108),Z1229⟩,⟨(R u37 Z1962 37),Z5674,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2696 u120 120),(R Z6827 u68 68),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z698,Z3639,Z7503,Z698⟩,⟨(R u91 Z1424 91),Z4724,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2228,(R Z5863 u120 120),Z2228,Z2228⟩,⟨Z2871,Z7064,Z2871,Z2871⟩⟩,⟨⟨Z813,Z3840,(R (R (R Z7606 u21 21) u85 85) u104 104),Z813⟩,⟨(R u27 Z1564 27),(R Z5123 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2404,(R Z6456 u98 98),Z2404,Z2404⟩,⟨Z3075,(R Z7146 u104 104),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u69 69) 70),Z3264,(R Z7299 u104 104),(R u70 (R Z298 u69 69) 70)⟩,⟨Z1108,Z4272,(R (R Z7753 u98 98) u108 108),Z1108⟩,⟨Z1830,Z5360,Z1830,Z1830⟩,⟨Z2600,(R Z6776 u68 68),Z2600,Z2600⟩⟩,⟨⟨Z566,Z3458,(R Z7426 u104 104),Z566⟩,⟨Z1324,(R Z4540 u120 120),Z1324,Z1324⟩,⟨(R u8 Z2027 8),Z5736,(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2766,(R Z6850 u68 68),Z2766,Z2766⟩⟩,⟨⟨(R u70 Z717 70),Z3694,(R Z7541 u104 104),(R u70 Z717 70)⟩,⟨(R Z1498 u85 85),Z5024,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2276,(R (R Z5991 u68 68) u98 98),Z2276,Z2276⟩,⟨(R u121 Z2930 121),Z7081,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z884,Z3879,(R (R Z7627 u21 21) u85 85),Z884⟩,⟨Z1606,Z5152,Z1606,Z1606⟩,⟨Z2433,(R Z6556 u98 98),Z2433,Z2433⟩,⟨(R u121 Z3132 121),Z7170,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3181,(R (R (R Z7217 u21 21) u85 85) u98 98),(R u65 Z22 65)⟩,⟨Z930,Z4088,(R (R Z7660 u104 104) u108 108),Z930⟩,⟨Z1650,Z5180,Z1650,Z1650⟩,⟨Z2454,Z6668,Z2454,Z2454⟩⟩,⟨⟨(R u8 Z373 8),Z3284,Z7337,(R u8 Z373 8)⟩,⟨Z1183,Z4364,Z7782,Z1183⟩,⟨(R u37 Z1880 37),Z5415,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2653,(R (R Z6796 u68 68) u98 98),Z2653,Z2653⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3566,(R Z7464 u104 104),(R (R Z617 u68 68) u108 108)⟩,⟨(R u91 Z1379 91),Z4612,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2137,(R Z5775 u120 120),Z2137,Z2137⟩,⟨Z2811,(R Z6871 u68 68),Z2811,Z2811⟩⟩,⟨⟨Z764,Z3763,(R (R Z7574 u21 21) u85 85),Z764⟩,⟨Z1519,Z5070,Z1519,Z1519⟩,⟨Z2342,(R Z6264 u104 104),Z2342,Z2342⟩,⟨(R u57 Z2951 57),(R (R Z7104 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3202,Z7237,(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z979 91),Z4156,Z7687,(R u91 Z979 91)⟩,⟨Z1733,(R Z5204 u120 120),Z1733,Z1733⟩,⟨(R u121 Z2516 121),(R Z6746 u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z480,(R Z3315 u120 120),(R Z7376 u104 104),Z480⟩,⟨(R u8 Z1209 8),Z4428,(R Z7804 u104 104),(R u8 Z1209 8)⟩,⟨(R u37 Z1907 37),(R Z5583 u120 120),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2675,(R (R (R Z6813 u21 21) u68 68) u85 85),Z2675,Z2675⟩⟩,⟨⟨Z671,Z3613,Z7487,Z671⟩,⟨(R u27 Z1396 27),(R Z4680 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2207,Z5820,Z2207,Z2207⟩,⟨(R Z2857 u120 120),Z7047,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u8 Z785 8),Z3818,(R (R (R (R Z7590 u21 21) u85 85) u98 98) u108 108),(R u8 Z785 8)⟩,⟨Z1544,Z5095,Z1544,Z1544⟩,⟨Z2376,(R (R (R Z6418 u21 21) u85 85) u104 104),Z2376,Z2376⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7126,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3240,(R Z7271 u104 104),(R u8 Z159 8)⟩,⟨Z1022,Z4220,(R Z7739 u98 98),Z1022⟩,⟨Z1818,Z5310,Z1818,Z1818⟩,⟨Z2571,(R Z6763 u68 68),Z2571,Z2571⟩⟩,⟨⟨Z512,Z3417,(R (R Z7412 u21 21) u85 85),Z512⟩,⟨(R (R Z1250 u72 72) u120 120),Z4492,(R Z7827 u108 108),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u37 Z1972 37),Z5678,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2700,(R Z6835 u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u70 Z702 70),Z3645,Z7507,(R u70 Z702 70)⟩,⟨(R u91 Z1428 91),Z4957,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2232,Z5872,Z2232,Z2232⟩,⟨Z2875,Z7068,Z2875,Z2875⟩⟩,⟨⟨Z822,Z3859,(R (R (R Z7610 u21 21) u85 85) u104 104),Z822⟩,⟨(R u27 Z1572 27),Z5129,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2414,Z6474,Z2414,Z2414⟩,⟨Z3096,(R Z7150 u104 104),Z3096,Z3096⟩⟩⟩,⟨⟨⟨Z345,Z3268,(R Z7312 u104 104),Z345⟩,⟨(R u70 Z1133 70),Z4288,(R Z7760 u98 98),(R u70 Z1133 70)⟩,⟨Z1834,(R Z5378 u120 120),Z1834,Z1834⟩,⟨Z2621,(R (R (R Z6780 u21 21) u68 68) u85 85),Z2621,Z2621⟩⟩,⟨⟨Z578,Z3467,Z7431,Z578⟩,⟨Z1345,Z4553,Z1345,Z1345⟩,⟨Z2032,(R Z5749 u120 120),Z2032,Z2032⟩,⟨Z2774,(R Z6855 u68 68),Z2774,Z2774⟩⟩,⟨⟨Z726,Z3715,(R Z7547 u108 108),Z726⟩,⟨Z1502,Z5029,Z1502,Z1502⟩,⟨Z2299,(R (R Z6000 u68 68) u104 104),Z2299,Z2299⟩,⟨(R u121 Z2934 121),Z7086,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z896,Z3883,(R Z7633 u98 98),Z896⟩,⟨Z1626,Z5159,Z1626,Z1626⟩,⟨Z2437,Z6578,Z2437,Z2437⟩,⟨(R u121 Z3142 121),(R Z7180 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3187,(R (R Z7221 u21 21) u85 85),(R u65 Z27 65)⟩,⟨Z934,Z4104,(R Z7664 u104 104),Z934⟩,⟨Z1654,Z5184,Z1654,Z1654⟩,⟨Z2460,(R Z6733 u68 68),Z2460,Z2460⟩⟩,⟨⟨(R u1 Z415 1),Z3294,Z7342,(R u1 Z415 1)⟩,⟨(R Z1195 u85 85),Z4380,Z7788,(R Z1195 u85 85)⟩,⟨(R u101 Z1890 101),Z5474,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2657,(R Z6800 u68 68),Z2657,Z2657⟩⟩,⟨⟨Z631,Z3572,(R Z7469 u108 108),Z631⟩,⟨(R u91 Z1383 91),Z4628,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2162,Z5780,Z2162,Z2162⟩,⟨Z2817,(R Z6875 u68 68),Z2817,Z2817⟩⟩,⟨⟨Z771,Z3780,(R (R (R Z7578 u21 21) u85 85) u98 98),Z771⟩,⟨Z1531,Z5074,Z1531,Z1531⟩,⟨Z2351,(R Z6317 u104 104),Z2351,Z2351⟩,⟨(R u57 Z2955 57),(R Z7110 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3206,(R (R Z7250 u98 98) u108 108),(R u1 Z89 1)⟩,⟨Z992,Z4172,Z7699,Z992⟩,⟨Z1737,Z5251,Z1737,Z1737⟩,⟨Z2537,(R (R (R Z6751 u21 21) u68 68) u85 85),Z2537,Z2537⟩⟩,⟨⟨Z488,Z3326,Z7395,Z488⟩,⟨(R u8 Z1215 8),Z4444,(R Z7808 u104 104),(R u8 Z1215 8)⟩,⟨(R u37 Z1913 37),Z5615,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2682,(R (R (R Z6817 u21 21) u68 68) u85 85),Z2682,Z2682⟩⟩,⟨⟨Z677,Z3617,(R (R (R Z7491 u21 21) u85 85) u98 98),Z677⟩,⟨(R u27 Z1400 27),(R Z4696 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2219 u108 108),(R Z5847 u120 120),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2862,Z7052,Z2862,Z2862⟩⟩,⟨⟨(R u8 Z794 8),Z3824,(R (R (R Z7594 u21 21) u85 85) u98 98),(R u8 Z794 8)⟩,⟨Z1548,Z5108,Z1548,Z1548⟩,⟨Z2380,(R (R Z6432 u21 21) u85 85),Z2380,Z2380⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7133 u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3247,Z7280,(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1036 u68 68),(R Z4240 u120 120),(R (R Z7743 u98 98) u104 104),(R Z1036 u68 68)⟩,⟨Z1822,Z5325,Z1822,Z1822⟩,⟨Z2582,(R Z6768 u68 68),Z2582,Z2582⟩⟩,⟨⟨(R u91 Z544 91),Z3433,(R (R (R Z7416 u21 21) u85 85) u108 108),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4508,Z7846,(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1996 101),(R Z5702 u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 Z2734 101),(R (R Z6842 u68 68) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u70 Z708 70),Z3665,(R (R Z7523 u98 98) u104 104),(R u70 Z708 70)⟩,⟨Z1450,Z5005,Z1450,Z1450⟩,⟨Z2236,(R Z5976 u68 68),Z2236,Z2236⟩,⟨Z2879,(R Z7072 u98 98),Z2879,Z2879⟩⟩,⟨⟨(R Z829 u72 72),Z3863,(R (R Z7618 u21 21) u85 85),(R Z829 u72 72)⟩,⟨(R u91 Z1586 91),(R Z5134 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2418,(R Z6496 u98 98),Z2418,Z2418⟩,⟨(R Z3102 u108 108),(R Z7157 u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3272,(R (R (R Z7322 u21 21) u85 85) u98 98),(R (R Z349 u69 69) u72 72)⟩,⟨(R u70 Z1137 70),Z4304,(R Z7765 u98 98),(R u70 Z1137 70)⟩,⟨Z1838,Z5388,Z1838,Z1838⟩,⟨Z2632,(R Z6784 u68 68),Z2632,Z2632⟩⟩,⟨⟨Z587,Z3509,Z7442,Z587⟩,⟨Z1354,Z4568,Z1354,Z1354⟩,⟨(R u121 Z2096 121),Z5754,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2778,(R (R Z6859 u68 68) u104 104),Z2778,Z2778⟩⟩,⟨⟨Z739,Z3739,Z7555,Z739⟩,⟨Z1506,Z5040,Z1506,Z1506⟩,⟨(R u101 Z2311 101),Z6122,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2939 121),Z7091,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z905,Z3891,(R (R Z7645 u98 98) u108 108),Z905⟩,⟨Z1630,Z5164,Z1630,Z1630⟩,⟨Z2441,(R (R Z6602 u104 104) u108 108),Z2441,Z2441⟩,⟨(R u121 Z3150 121),Z7191,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35169 ok35169)
